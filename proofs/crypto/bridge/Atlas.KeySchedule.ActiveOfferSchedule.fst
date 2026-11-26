module Atlas.KeySchedule.ActiveOfferSchedule

module R = Atlas.KeySchedule.ActiveOfferRefresh
module A = Atlas.KeySchedule.ActiveSharedOffer
module F = Atlas.KeySchedule.ActiveClassicalFlight
module N = Atlas.KeySchedule.ActiveHandshake
module H = Atlas.KeySchedule.ActivePairHelloGame
module Schedule = Atlas.KeySchedule.ActiveSharedFlight
module Step = Atlas.KeySchedule.ActiveFocusedDH
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module B = TLS13.Bytes
module X = Atlas.KeySchedule.X25519
module DB = TLS.Components
module E = SSProve.Stopped
module D = SSProve.Distribution
module Ho = SSProve.Hoare
module Ag = Atlas.KeySchedule.ActiveAgreement
module Init = Atlas.KeySchedule.ActiveClientStart
module Start = Atlas.KeySchedule.ActiveFocusedStartup
module Shared = Atlas.KeySchedule.ActiveSharedSchedule
module Root = Atlas.KeySchedule.ActiveSharedDH
module S = Atlas.KeySchedule.ActiveSharedRefresh
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
open FStar.Real

let before (x:X.functions) (db:DB.state) (_:unit{not TLS13.KEX.client_offers_hybrid}) (a:A.path) =
  let _,seed,_ = Init.unpack (fst a) in Start.state x db seed
let preplayed x db (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:R.path) =
  match snd path with | R.Skipped -> false | R.Attempt _ draw -> S.hit x (before x db () (fst path)) draw

let charge client_id blank d f x db (_:unit{not TLS13.KEX.client_offers_hybrid}) (a:A.path) =
  match R.select client_id d f (snd (A.report client_id blank (snd a))) with
  | None -> 0.0R | Some _ -> S.risk x (before x db () a)

let preplay_bound client_id blank d f (x:X.functions) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:DB.state) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (prior:D.dist A.path) :
  Lemma (D.probability (R.joint client_id blank d f policy prior) (preplayed x db ()) <=.
    D.expect prior (charge client_id blank d f x db ())) =
  let visit = R.branch client_id blank d f policy in let cost = charge client_id blank d f x db () in
  let test = D.indicator #R.path (preplayed x db ()) in let row a = D.expect (visit a) test in
  let one (a:A.path) : Lemma (row a <=. cost a) =
    let pre = before x db () a in let sel = R.select client_id d f (snd (A.report client_id blank (snd a))) in
    let score (v:R.sampled) = test (R.tagged a v) in
    D.expect_map_as #R.sampled #R.path (R.draws sel policy) (R.tagged a) test score;
    match sel with | None -> () | Some p ->
      let hist = Init.representative p.hist in let rng = Atlas.KeySchedule.RandomTrace.ideal_source policy in
      S.attempted pr parse x pre rng policy hist;
      D.expect_map_as #S.draw #R.sampled (rng hist 128) (R.Attempt p) score (D.indicator #S.draw (S.hit x pre));
      assert (R.draws (Some p) policy == D.map #S.draw #R.sampled (R.Attempt p)
        (Atlas.KeySchedule.RandomTrace.ideal_source policy (Init.representative p.hist) 128))
        by (FStar.Tactics.norm [delta_only [`%R.draws];iota;zeta]; FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro one; D.supported_all prior (fun a -> row a <=. cost a);
  D.expect_mono prior row cost; D.expect_bind #A.path #R.path prior visit test

type suffix = R.output -> Step.code (option B.bytes)
let checkpoint (hello:B.bytes) (fin:option B.bytes) : Step.code (option Schedule.checkpoints) =
  O.Ret (match fin with | None -> None | Some raw -> Some (Enc.from_bytes hello,Enc.from_bytes raw))
let absent (_:option B.bytes) : Step.code (option Schedule.checkpoints) = O.Ret None

let continue_at (peer:option nat) (out:R.output) (between:suffix) =
  match peer,snd out with
  | Some x,Some {H.issued=Some (y,raw)} -> Schedule.delayed x y (O.bind (between out) (checkpoint raw))
  | _ -> O.bind (between out) absent

let peer client d f (out:R.output) =
  match R.select client d f (snd (fst out)) with | Some p -> Some (DH.encode p.peer) | None -> None

module Keys = Atlas.KeySchedule.ActivePairHandshakeKeys
module Ad = Atlas.KeySchedule.Adaptive
module Ex = Atlas.KeySchedule.DHExecution
module Sch = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module Plan = Atlas.KeySchedule.Plan
module Prior = Atlas.KeySchedule.ActiveSharedPreplay

// The caller can run the protected handshake using the two answers. Neither
// the DH exponent nor the application traffic secrets are given to it.
let handoff client d f (next:A.output -> Keys.resume) (miss:R.output -> Ad.code) (out:R.output) =
  match peer client d f out,snd out with
  | Some u,Some receipt -> Keys.route u receipt (next (fst out)) (miss out)
  | _ -> miss out

let handoff_bound client d f (prefix:Step.code R.output) (next:A.output -> Keys.resume) (miss:R.output -> Ad.code)
  (q:nat{forall a o left right. Q.bounded (next a o left right) q})
  (n:nat{Q.bounded prefix n /\ (forall out. Q.bounded (miss out) q)}) :
  Lemma (Q.bounded (O.bind prefix (handoff client d f next miss)) (n+10+q)) =
  let each (out:R.output) : Lemma (Q.bounded (handoff client d f next miss out) (q+10)) =
    match peer client d f out,snd out with
    | Some u,Some o -> Keys.route_budget u o (next (fst out)) (miss out) q
    | _ -> Q.monotone (miss out) q (q+10) in
  FStar.Classical.forall_intro each; Q.bind prefix (handoff client d f next miss) n (q+10)

module Bind = Atlas.KeySchedule.ActiveAppPlanBind
let marginal (#a:Type0) (l r:D.dist a) (score:a -> Tot real) :
  Lemma (requires D.equivalent #a l r) (ensures D.expect l score == D.expect r score) =
  eliminate forall (t:a -> Tot real). D.expect l t == D.expect r t with score

let handoff_law client blank d f (pr:TLS.Crypto.primitives) x parse db (_:unit{not TLS13.KEX.client_offers_hybrid})
  (prefix:Step.code R.output) (paths:D.dist R.path) (next:A.output -> Keys.resume) (miss:R.output -> Ad.code)
  (test:E.result (bool & DB.state) -> Tot real) :
  Lemma (requires D.equivalent #R.ending (D.map #R.path #R.ending (R.projection client blank x db ()) paths)
    (E.run prefix (Step.step pr x parse) db))
    (ensures (let k = handoff client d f next miss in let step = Step.step pr x parse in
      D.expect (E.run (O.bind prefix k) step db) test ==
      D.expect paths (fun path -> Bind.scored k step test (R.projection client blank x db () path)))) =
  Bind.bound_run prefix (handoff client d f next miss) (Step.step pr x parse) db test;
  marginal #R.ending (D.map #R.path #R.ending (R.projection client blank x db ()) paths)
    (E.run prefix (Step.step pr x parse) db) (Bind.scored (handoff client d f next miss) (Step.step pr x parse) test);
  D.expect_map_as #R.path #R.ending paths (R.projection client blank x db ())
    (Bind.scored (handoff client d f next miss) (Step.step pr x parse) test)
    (fun path -> Bind.scored (handoff client d f next miss) (Step.step pr x parse) test (R.projection client blank x db () path))

let initial_fresh x (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:R.path) :
  Lemma (not (preplayed x DB.initial () path)) =
  assert (Prior.prior DB.initial == []) by (FStar.Tactics.norm
    [delta_only [`%Prior.prior;`%Prior.shares;`%DB.initial;`%DB.initial_store;`%DB.seed;
      `%TLS.Store.empty;`%TLS.Log.empty];iota;zeta]; FStar.Tactics.smt ());
  let a,v = path in let _,seed,_ = Init.unpack (fst a) in
  (match seed with | None | Some _ -> assert ((before x DB.initial () a).stores == DB.initial.stores));
  match v with | R.Skipped | R.Attempt _ None | R.Attempt _ (Some _) -> ()

module PC = Atlas.KeySchedule.ActivePairCheckpoint
module Hello = Atlas.KeySchedule.ActivePairHello
module J = Atlas.KeySchedule.ActivePairOfferJournal
module Reach = TLS13.Spec.StateMachine.Reachability
module Max = TLS13.Impl.ConnectionState.Bounds
module Wire = TLS13.Wire.Generated.ServerHello_body
module Local = Atlas.KeySchedule.ActiveBufferedEndpoint

let authorized client blank d f (x:X.functions{X.realizes x})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees Max.max_transcript_len parse})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (a:A.path) (plan:R.plan) (v:B.bytes_of_len 128)
  (sk:TLS13.Crypto.Spec.x25519_private{plan.peer == x.public sk}) :
  Lemma (requires R.select client d f (snd (A.report client blank (snd a))) == Some plan)
    (ensures (let y = DH.encode (x.public (H.exponent v)) in
      let receipt = H.finish plan.build (H.probe x plan.peer) plan.room plan.cap plan.ticks (FStar.Seq.slice v 0 32) y in
      match receipt.issued,snd (snd a) with
      | Some (_,raw),J.Guess st (Some (N.Drive i _ _)) _ ->
        (match st.world.at i with | Some c -> Reach.connection_state_consistent c.local.Local.conn ==>
          B.length raw <= Max.max_transcript_len /\
          Sch.compatible parse (DH.encode plan.peer) y (Enc.from_bytes raw) (Enc.from_bytes raw)
         | None -> False)
      | None,_ -> True | _ -> False)) =
  let z = snd (snd a) in R.visible_plan client blank d f z;
  let J.Guess st (Some (N.Drive i o cap)) rem = z in
  R.selected_cell client d f st.world i o cap rem plan;
  R.selected_flight client d f st.world i o cap rem plan;
  H.sizes v;
  let Some c = st.world.at i in let r:TLS13.Crypto.Spec.secret = FStar.Seq.slice v 0 32 in let pk = x.public (H.exponent v) in
  DH.roundtrip pk;
  if plan.room && r <> Wire.serverHello_body_cst && Reach.connection_state_consistent c.local.conn then (
    assert (Hello.classical c.local.conn sk);
    assert (plan.build r pk == Hello.produce (Hello.header_of c.local.conn) r pk);
    PC.authorizes c.local.conn sk r pk parse)

let keys_at client blank d f (pr:TLS.Crypto.primitives) (x:X.functions{X.realizes x}) (parse:TLS.Check.transcript)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (a:A.path) (plan:R.plan) (v:B.bytes_of_len 128)
  (next:A.output -> Keys.resume) (miss:R.output -> Ad.code) (test:E.result (bool & DB.state) -> Tot real) :
  Lemma (let out = A.report client blank (snd a) in let _,seed,_ = Init.unpack (fst a) in
    let path:R.path = a,R.Attempt plan (Some v) in let sk' = H.exponent v in
    match seed,R.projection client blank x DB.initial () path with
    | Some sk,E.Normal (obs,store) ->
      R.select client d f (snd out) == Some plan /\ plan.peer == x.public sk ==>
      (match snd obs with | Some receipt -> (match receipt.H.issued with | Some (y,raw) ->
        let u = DH.encode plan.peer in let tr = Enc.from_bytes raw in let r = Sch.make_nodes u y tr tr in
        let material = Mat.no_psk pr (DH.shared x (DH.encode sk) y) tr tr in let kc,ks = Keys.answers r material in
        Sch.compatible parse u y tr tr ==>
        D.expect (E.run (handoff client d f next miss obs) (Step.step pr x parse) store) test ==
        D.expect (E.run (next out receipt kc ks) (Step.step pr x parse)
          (Plan.finish pr (Ex.combined x sk sk') (Sch.handshake_witnesses r material))) test
        | None -> True) | None -> False)
    | _ -> True) =
  let out = A.report client blank (snd a) in let _,seed,_ = Init.unpack (fst a) in
  match seed with | None -> () | Some sk ->
    let r = FStar.Seq.slice v 0 32 in let sk' = H.exponent v in let y = DH.encode (x.public sk') in
    let receipt = H.finish plan.build (H.probe x plan.peer) plan.room plan.cap plan.ticks r y in
    let obs:R.output = out,Some receipt in let step = Step.step pr x parse in
    let store = Ex.written x sk' (Ex.written x sk DB.initial) in
    assert (R.projection client blank x DB.initial () (a,R.Attempt plan (Some v)) == E.Normal (obs,store));
    match receipt.issued with | None -> () | Some (server,raw) ->
      assert (server == y);
      let u = DH.encode (x.public sk) in let tr = Enc.from_bytes raw in
      if plan.peer = x.public sk && Sch.compatible parse u y tr tr then (
        Keys.route_real pr x parse sk sk' receipt (next out) (miss obs) test;
        assert (R.select client d f (snd out) == Some plan ==>
          handoff client d f next miss obs == Keys.route u receipt (next out) (miss obs)))
let follow client d f between (out:R.output) = continue_at (peer client d f out) out between
let program client d f (prefix:Step.code R.output) (between:suffix) = O.bind prefix (follow client d f between)

let budget client d f (prefix:Step.code R.output) (between:suffix)
  (q:nat{forall out. Q.bounded (between out) q}) (n:nat{Q.bounded prefix n}) :
  Lemma (Q.bounded (program client d f prefix between) (n+q+10)) =
  let one (out:R.output) : Lemma (Q.bounded (follow client d f between out) (q+10)) =
    match peer client d f out,snd out with
    | Some x,Some {H.issued=Some (y,raw)} ->
      Q.bind (between out) (checkpoint raw) q 0;
      Schedule.delayed_budget x y (O.bind (between out) (checkpoint raw)) q
    | _ -> Q.bind (between out) absent q 0; Q.monotone (O.bind (between out) absent) q (q+10) in
  FStar.Classical.forall_intro one; Q.bind prefix (follow client d f between) n (q+10)

let matching (point:N.point) (client:Ag.local{Ag.client client})
  (server:Ag.local{Ag.server server /\ Ag.same_hellos client.messages server.messages})
  (tag:TLS13.Wire.Generated.Finished.finished) (limit:nat{B.length (Ag.hellos server.messages) <= limit /\
    B.length (Ag.finished server.messages tag) <= limit})
  (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit pr})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees limit parse}) (x:X.functions{X.realizes x})
  (db:DB.state{Shared.valid pr db /\ Root.roots db}) (client_id:N.sid) (blank:Atlas.KeySchedule.ActiveBufferedEndpoint.local)
  (d:N.directory) (f:F.functions) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (path:R.path) (between:suffix) :
  Lemma (let a,sample = path in let r,seed,aux = Init.unpack (fst a) in let pre = Start.state x db seed in
    let out = A.report client_id blank (snd a) in
    match seed,sample with | Some sk,R.Attempt plan draw ->
      R.select client_id d f (snd out) == Some plan /\
      plan.peer == x.public sk /\ plan.peer == server.messages.client_public /\ not (S.hit x pre draw) ==>
      (match R.projection client_id blank x db () path with | E.Win -> False | E.Normal (endpt,store) ->
        match snd endpt with | Some {H.issued=Some (y,raw)} ->
          y == DH.encode server.messages.server_public ==>
          D.supported (E.run (follow client_id d f between endpt) (Step.step pr x parse) store)
            (Ho.outcome (Schedule.matches_rows point server tag))
        | _ -> True)
    | _ -> True) =
  let a,sample = path in let r,seed,aux = Init.unpack (fst a) in let pre = Start.state x db seed in
  let out = A.report client_id blank (snd a) in
  match seed,sample with | Some sk,R.Attempt plan draw ->
    if plan.peer = x.public sk && plan.peer = server.messages.client_public && not (S.hit x pre draw) then (
      TLS.CoreProvenance.same_stores pr 0 db pre;
      DH.roundtrip (x.public sk);
      introduce exists (w:TLS13.Crypto.Spec.x25519_private).
        pre.exponents (DH.encode plan.peer) == Some (DH.encode w) /\ Slot.key x w == DH.encode plan.peer with sk and ();
      let E.Normal (receipt,store) = S.endpoint x pre plan.build (H.probe x plan.peer) plan.room plan.cap plan.ticks draw in
      let endpt:R.output = out,Some receipt in
      assert (A.core client_id blank x db () a == E.Normal (out,pre));
      assert (R.projection client_id blank x db () path == E.Normal (endpt,store));
      match receipt.issued with | None -> () | Some (y,raw) ->
        Atlas.KeySchedule.ActiveClassicalRefreshCut.issued_schedule point client server tag limit pr parse x pre
          plan.build (H.probe x plan.peer) plan.room plan.cap plan.ticks draw
          (O.bind (between endpt) (checkpoint raw));
        assert (R.select client_id d f (snd out) == Some plan ==>
          follow client_id d f between endpt == Schedule.delayed (DH.encode server.messages.client_public) y
            (O.bind (between endpt) (checkpoint raw))))
  | _ -> ()
