module Atlas.KeySchedule.ActiveOfferRefresh

module A = Atlas.KeySchedule.ActiveSharedOffer
module N = Atlas.KeySchedule.ActiveHandshake
module V = Atlas.KeySchedule.ActivePairRefreshWait
module L = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module F = Atlas.KeySchedule.ActiveClassicalFlight
module H = Atlas.KeySchedule.ActivePairHello
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module Refresh = Atlas.KeySchedule.ActiveSharedRefresh
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module B = TLS13.Bytes
module X = Atlas.KeySchedule.X25519
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module Step = Atlas.KeySchedule.ActiveFocusedDH
module RNG = Atlas.KeySchedule.RandomTrace
module Init = Atlas.KeySchedule.ActiveClientStart
module DB = TLS.Components
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
open FStar.Real

let builder (f:F.functions) (st:CS.connection_state) : g:Flight.builder{
  forall r pk. g r pk == H.produce (H.header_of st) r pk} =
  let suite = CM.server_selected_suite st in let sid = CM.stored_client_hello_session_id st in
  let g (r pk:C.secret) : H.result =
    let _,body,wire = f.hello C.KexX25519 suite r pk sid in
    {transcript=B.append st.cs_model.model_handshake.hs_transcript body;wire} in
  introduce forall r pk. g r pk == H.produce (H.header_of st) r pk with
    (assert (f.hello C.KexX25519 suite r pk sid == F.encoded C.KexX25519 suite r pk sid));
  g

noeq type plan = {
  build:Flight.builder; peer:C.x25519_public; room:bool; cap:nat; ticks:pos; hist:N.rng_history
}

let select (client:N.sid) (d:N.directory) (f:F.functions) (z:V.boundary L.local) : option plan =
  match z with
  | V.Guessed w (Some (N.Drive server _ cap)) _ ->
    if server = client || cap > w.output_left || w.work_left = 0 then None else
    (match w.at server with | Some c ->
      if not c.live || c.side <> N.Server || not (F.selected d c.local) then None else
      let L.Server (K.Tick ticks) = c.local.pc in let st = c.local.conn in
      let Some ch = st.cs_model.model_handshake.hs_client_hello in
      if CM.client_hello_kex_group_for ch <> C.KexX25519 then None else
      (match CS.client_hello_kex ch C.KexX25519 with | Some peer ->
        Some {build=builder f st;peer;room=SH.send_room st;cap;ticks;hist=w.rng}
       | None -> None)
     | None -> None)
  | _ -> None

module J = Atlas.KeySchedule.ActivePairOfferJournal
let selected_cell client d f w i o cap rem (p:plan{select client d f (V.Guessed w (Some (N.Drive i o cap)) rem) == Some p}) :
  Lemma (i <> client /\ w.work_left > 0 /\ cap <= w.output_left /\ p.hist == w.rng /\
    (match w.at i with | Some c -> c.live /\ c.side == N.Server /\ F.selected d c.local | None -> False)) =
  if i = client || cap > w.output_left || w.work_left = 0 then false_elim () else
  match w.at i with | None -> false_elim () | Some c ->
    if not c.live || c.side <> N.Server || not (F.selected d c.local) then false_elim ()

let selected_flight client d f w i o cap rem (p:plan{select client d f (V.Guessed w (Some (N.Drive i o cap)) rem) == Some p}) :
  Lemma (match w.at i with | None -> False | Some c ->
    H.peer_selected c.local.conn p.peer /\ p.room == SH.send_room c.local.conn /\
    p.build == builder f c.local.conn /\ p.cap == cap /\ c.local.pc == L.Server (K.Tick p.ticks)) =
  selected_cell client d f w i o cap rem p;
  let Some c = w.at i in let L.Server (K.Tick ticks) = c.local.pc in
  let Some ch = c.local.conn.cs_model.model_handshake.hs_client_hello in
  match CS.client_hello_kex ch C.KexX25519 with | None -> false_elim () | Some _ -> ()

module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
let visible_plan client blank d f (z:J.boundary L.local) :
  Lemma (select client d f (V.visible client blank (J.project z)) == select client d f (J.project z)) =
  match z with | J.Ended _ | J.Drive _ _ _ _ _ -> ()
  | J.Guess st ch n -> match ch with | Some (N.Drive server o cap) ->
    let w = Mask.table client client blank (Mon.erase st.world) in
    if server <> client then assert (w.at server == st.world.at server)
  | _ -> ()

type output = A.output & option Flight.receipt
type ending = E.result (output & DB.state)
let result (out:A.output) (r:Flight.receipt) : Step.code output = O.Ret (out,Some r)
let proceed (sel:option plan) (x:X.functions) (policy:RNG.failure_policy) (out:A.output) : Step.code output =
  match sel with | None -> O.Ret (out,None)
  | Some v -> O.bind (Flight.turn (policy v.hist 128) v.build (Flight.probe x v.peer) v.room v.cap v.ticks) (result out)
let follow client d f x policy (out:A.output) = proceed (select client d f (snd out)) x policy out
let program client d f x policy (prefix:Step.code A.output) = O.bind prefix (follow client d f x policy)

let budget client d f x policy (prefix:Step.code A.output) (n:nat{Q.bounded prefix n}) :
  Lemma (Q.bounded (program client d f x policy prefix) (n+1)) =
  let one (out:A.output) : Lemma (Q.bounded (follow client d f x policy out) 1) =
    match select client d f (snd out) with | None -> Q.ret #TLS.Core.request #output #TLS.Core.response (out,None) 1
    | Some v ->
      let ready = Flight.probe x v.peer in let w = policy v.hist 128 in
      introduce forall r pk aux. Q.bounded (Flight.sent v.build ready v.room v.cap v.ticks r pk aux) 0
        with (Q.ret #TLS.Core.request #Flight.receipt #TLS.Core.response (Flight.finish v.build ready v.room v.cap v.ticks r pk) 0);
      Q.ret #TLS.Core.request #Flight.receipt #TLS.Core.response Flight.failed 0;
      Atlas.KeySchedule.ActiveFocusedRefresh.budget w (O.Ret Flight.failed) (Flight.sent v.build ready v.room v.cap v.ticks) 0;
      FStar.Classical.forall_intro (fun r -> Q.ret #TLS.Core.request #output #TLS.Core.response (out,Some r) 0);
      Q.bind (Flight.turn w v.build ready v.room v.cap v.ticks) (result out) 1 0 in
  FStar.Classical.forall_intro one; Q.bind prefix (follow client d f x policy) n 1

noeq type sampled = | Skipped | Attempt : plan -> Refresh.draw -> sampled
let draws (sel:option plan) (policy:RNG.failure_policy) : D.dist sampled =
  match sel with | None -> D.Return Skipped
  | Some v -> D.map #Refresh.draw #sampled (Attempt v) (RNG.ideal_source policy (Init.representative v.hist) 128)

let wrap (out:A.output) (s:Refresh.end_of_turn) : ending = match s with
  | E.Win -> E.Win | E.Normal (r,db) -> E.Normal ((out,Some r),db)
let replay (x:X.functions) (out:A.output) (db:DB.state) (v:sampled) : ending = match v with
  | Skipped -> E.Normal ((out,None),db)
  | Attempt p draw -> wrap out (Refresh.endpoint x db p.build (Flight.probe x p.peer) p.room p.cap p.ticks draw)

private let score_turn pr parse x db (policy:RNG.failure_policy) (h:N.rng_history) build ready room cap ticks (obs:Refresh.end_of_turn -> Tot real) :
  Lemma (D.expect #Refresh.draw (RNG.ideal_source policy (Init.representative h) 128)
    (fun v -> obs (Refresh.endpoint x db build ready room cap ticks v)) ==
    D.expect #Refresh.end_of_turn (E.run (Flight.turn (policy h 128) build ready room cap ticks) (Step.step pr x parse) db) obs) =
  let hist = Init.representative h in
  Refresh.marginal pr parse x db (RNG.ideal_source policy) policy hist build ready room cap ticks;
  eliminate forall (t:Refresh.end_of_turn -> Tot real).
    D.expect (D.map #Refresh.draw #Refresh.end_of_turn (Refresh.endpoint x db build ready room cap ticks)
      (RNG.ideal_source policy hist 128)) t == D.expect (E.run (Flight.turn (policy (TLS13.Crypto.RandomTrace.public_history hist) 128)
        build ready room cap ticks) (Step.step pr x parse) db) t with obs;
  D.expect_map_as #Refresh.draw #Refresh.end_of_turn (RNG.ideal_source policy hist 128) (Refresh.endpoint x db build ready room cap ticks) obs
    (fun v -> obs (Refresh.endpoint x db build ready room cap ticks v))

let turn_law (sel:option plan) x policy (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript)
  (out:A.output) (db:DB.state) (test:ending -> Tot real) :
  Lemma (D.expect (draws sel policy) (fun v -> test (replay x out db v)) ==
    D.expect (E.run (proceed sel x policy out) (Step.step pr x parse) db) test) =
  match sel with | None -> () | Some p ->
    let hist = Init.representative p.hist in let ready = Flight.probe x p.peer in
    let dist = RNG.ideal_source policy hist 128 in let term = Refresh.endpoint x db p.build ready p.room p.cap p.ticks in
    let turn = Flight.turn (policy p.hist 128) p.build ready p.room p.cap p.ticks in let step = Step.step pr x parse in
    let obs (e:Refresh.end_of_turn) = test (wrap out e) in
    score_turn pr parse x db policy p.hist p.build ready p.room p.cap p.ticks obs;
    D.expect_map_as #Refresh.draw #sampled dist (Attempt p) (fun v -> test (replay x out db v)) (fun v -> obs (term v));
    let each (z:Refresh.end_of_turn) : Lemma (Bind.scored (result out) step test z == obs z) =
      match z with | E.Win | E.Normal (_,_) -> () in
    FStar.Classical.forall_intro each;
    D.expect_ext (E.run turn step db) (Bind.scored (result out) step test) obs;
    Bind.bound_run turn (result out) step db test;
    assert (draws (Some p) policy == D.map #Refresh.draw #sampled (Attempt p) (RNG.ideal_source policy (Init.representative p.hist) 128))
      by (FStar.Tactics.norm [delta_only [`%draws];iota;zeta]; FStar.Tactics.trefl ());
    assert (proceed (Some p) x policy out == O.bind turn (result out));
    D.expect_ext #Refresh.draw dist (fun v -> obs (term v)) (fun v -> obs (Refresh.endpoint x db p.build ready p.room p.cap p.ticks v))

type path = A.path & sampled
let tagged (z:A.path) (draw:sampled) : path = z,draw
let branch (client:N.sid) (blank:L.local) (d:N.directory) (f:F.functions) (policy:RNG.failure_policy) (z:A.path) =
  D.map #sampled #path (tagged z) (draws (select client d f (snd (A.report client blank (snd z)))) policy)
let joint (client:N.sid) (blank:L.local) (d:N.directory) (f:F.functions) (policy:RNG.failure_policy) (prior:D.dist A.path) =
  D.bind prior (branch client blank d f policy)

let selected_on client blank d f (path:path) =
  let z,v = path in let sel = select client d f (snd (A.report client blank (snd z))) in
  match v with | Skipped -> sel == None | Attempt p _ -> sel == Some p

let selection client blank d f policy (prior:D.dist A.path) :
  Lemma (D.supported (joint client blank d f policy prior) (selected_on client blank d f)) =
  let ok = selected_on client blank d f in let visit = branch client blank d f policy in
  let one (z:A.path) : Lemma (D.supported (visit z) ok) =
    let sel = select client d f (snd (A.report client blank (snd z))) in
    let post (v:sampled) = ok (tagged z v) in
    (match sel with | None -> assert (D.supported (draws sel policy) post) | Some p ->
      let base = RNG.ideal_source policy (Init.representative p.hist) 128 in
      D.supported_all #Refresh.draw base (fun draw -> post (Attempt p draw));
      D.supported_map #Refresh.draw #sampled base (Attempt p) post;
      assert (draws (Some p) policy == D.map #Refresh.draw #sampled (Attempt p)
        (RNG.ideal_source policy (Init.representative p.hist) 128))
        by (FStar.Tactics.norm [delta_only [`%draws];iota;zeta]; FStar.Tactics.trefl ());
      assert (D.supported (draws sel policy) post));
    D.supported_map #sampled #path (draws sel policy) (tagged z) ok in
  FStar.Classical.forall_intro one;
  D.supported_all prior (fun z -> D.supported (visit z) ok); D.supported_bind prior visit ok
let projection (client:N.sid) (blank:L.local) (x:X.functions) (db:DB.state) (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:path) : ending =
  match A.core client blank x db () (fst path) with | E.Win -> E.Win | E.Normal (out,s) -> replay x out s (snd path)

let composed (client:N.sid) (blank:L.local) (d:N.directory) (f:F.functions) (x:X.functions) (policy:RNG.failure_policy)
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:DB.state) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (prefix:Step.code A.output) (prior:D.dist A.path) :
  Lemma (requires D.equivalent #A.ending (D.map #A.path #A.ending (A.core client blank x db ()) prior)
    (E.run prefix (Step.step pr x parse) db))
    (ensures D.equivalent #ending (D.map #path #ending (projection client blank x db ()) (joint client blank d f policy prior))
      (E.run (program client d f x policy prefix) (Step.step pr x parse) db)) =
  let step = Step.step pr x parse in let k = follow client d f x policy in
  let before = A.core client blank x db () in let proj = projection client blank x db () in
  let branch = branch client blank d f policy in
  let one (test:ending -> Tot real) : Lemma (
    D.expect (D.map #path #ending (projection client blank x db ()) (joint client blank d f policy prior)) test ==
    D.expect (E.run (program client d f x policy prefix) (Step.step pr x parse) db) test) =
    let after = Bind.scored k step test in let eval z = test (proj z) in let score z = after (before z) in
    let each (z:A.path) : Lemma (D.expect (branch z) eval == score z) =
      let E.Normal (out,s) = before z in let sel = select client d f (snd out) in
      turn_law sel x policy pr parse out s test;
      D.expect_map_as #sampled #path (draws sel policy) (tagged z) eval (fun v -> test (replay x out s v));
      assert (out == A.report client blank (snd z)) in
    FStar.Classical.forall_intro each;
    D.expect_ext prior (fun z -> D.expect (branch z) eval) score;
    D.expect_bind #A.path #path prior branch eval;
    D.expect_map_as #path #ending (joint client blank d f policy prior) (projection client blank x db ()) test eval;
    D.expect_map_as #A.path #A.ending prior (A.core client blank x db ()) after score;
    eliminate forall (t:A.ending -> Tot real). D.expect (D.map #A.path #A.ending (A.core client blank x db ()) prior) t ==
      D.expect (E.run prefix (Step.step pr x parse) db) t with after;
    Bind.bound_run prefix k step db test in
  FStar.Classical.forall_intro one
