module Atlas.KeySchedule.ActivePairRefreshMaterial

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module X = Atlas.KeySchedule.X25519
module B = TLS13.Bytes
module P = Atlas.KeySchedule.ActiveTraceProjection
module Server = Atlas.KeySchedule.ActiveServerProvisioning
module Src = Atlas.KeySchedule.ActiveSigningSource
module Pos = Atlas.KeySchedule.ActivePairPositions
module Gate = Atlas.KeySchedule.ActivePairGate
module Pair = Atlas.KeySchedule.ActivePairCut
module H = Atlas.KeySchedule.ActiveCollisionReport
module Pre = Atlas.KeySchedule.ActivePreplay
module W = Atlas.KeySchedule.ActivePairRefreshWait
module O = Atlas.KeySchedule.ActivePairOfferWait
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module J = Atlas.KeySchedule.ActivePairOfferJournal
module Residual = Atlas.KeySchedule.ActivePairOfferResidual
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Names = Atlas.KeySchedule.ActiveSessionNames
module Flight = Atlas.KeySchedule.ServerFlight
module Select = Atlas.KeySchedule.ActivePairRefreshSelect
module Tools = Atlas.KeySchedule.ActivePairFlightTools
module Provision = Atlas.KeySchedule.ActiveRefreshChain
module Domain = Atlas.KeySchedule.ActivePairServerDomain
module Mass = Atlas.KeySchedule.ActivePairRefreshMass
module Protected = Atlas.KeySchedule.ActivePairRefreshClient

let selected (client:N.sid) (i j:nat{i < j}) (b:N.limits) (k:N.kernel E.local{Pre.covers b k})
  (v:N.kernel CS.connection_state{P.setup E.project k v /\ Server.initializes v /\ Src.initializes v /\
    Domain.admissible k v})
  (a:N.strategy) (h:H.hash) (p:U.profile) (prefix:O.local) (limit:nat{limit <= b.actions})
  (st:T.state E.local) (server offered cap remaining:nat) (blank:E.local)
  (f:X.functions{X.realizes f}) (x:C.x25519_private) :
  Lemma (requires (let ch = Some (N.Drive server offered cap) in
    Residual.good client i j limit k p prefix (J.Guess st ch remaining) /\
    Pos.ticket i (P.trace E.project st.past) == Some (f.public x) /\
    0.0R <. Pair.charged b k a h i j (Pair.Pending st ch remaining)))
    (ensures (let ch = Some (N.Drive server offered cap) in
      let visible = W.visible client blank (W.Guessed st.world ch remaining) in
      match Select.select client blank (Some (f.public x)) Select.fresh visible with | None -> False | Some plan ->
        client <> server /\ plan.server == server /\ plan.ready /\ plan.room /\
        (match Tools.resolve client k plan with | None -> False | Some m ->
          plan.certificate == Some m.chain /\
          (match Names.name N.Client client st.world.public_log,Names.name N.Server server st.world.public_log with
           | Some cn,Some sn -> N.lookup cn k.credentials == Some m.client /\ N.lookup sn k.credentials == Some m.server
           | _,_ -> False)))) =
  let ch = Some (N.Drive server offered cap) in
  assert (Gate.eligible (i,j) st ch);
  let Some sc = st.world.at server in
  assert (sc.side == N.Server /\ sc.live);
  let Some (N.Client,pt,ep,live) = Chain.last client st.past in
  Protected.protected_client client i j b k a h st ep pt live server offered cap remaining sc;
  let Some cc = st.world.at client in
  let n = min offered (B.length sc.pending) in
  assert (Pre.dispatch k sc.local st.world.rng (B.take n sc.pending) cap (min b.per_drive st.world.work_left));
  Mass.selected b k a remaining h i j client server offered cap st sc f x blank Select.fresh;
  Domain.history k v st; Provision.projected k v st server sc;
  Provision.configured sc.local.conn (Some?.v sc.intended);
  let visible = W.visible client blank (W.Guessed st.world ch remaining) in
  let Some plan = Select.select client blank (Some (f.public x)) Select.fresh visible in
  eliminate exists (chain:Flight.chain). Select.certificate sc.local.conn == Some chain with (
    Tools.resolved client k plan st.world offered cap remaining cc sc chain)

module Cursor = Atlas.KeySchedule.ActivePairOfferCursor
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Early = Atlas.KeySchedule.ActivePairEarlyPeer
module Refresh = Atlas.KeySchedule.ActivePairRefresh
module Score = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Hello = Atlas.KeySchedule.ActivePairHelloGame

let live_prefix (client:N.sid) (i j:nat{i < j}) (b:N.limits) (p:U.profile) (k:Residual.kernel p)
  (a:N.strategy) (h:H.hash) (prefix:O.local) (limit:nat) (st:T.state E.local) (server offered cap remaining:nat) :
  Lemma (requires (let ch = Some (N.Drive server offered cap) in
    Residual.good client i j limit k p prefix (J.Guess st ch remaining) /\
    0.0R <. Pair.charged b k a h i j (Pair.Pending st ch remaining)))
    (ensures (match prefix.progress with | O.Prefix (Cursor.Live _ _ _) -> True | _ -> False) /\
      (forall (out:Hello.receipt). Some? out.issued ==> Setup.initial out prefix == Setup.Offer prefix)) =
  let ch = Some (N.Drive server offered cap) in let z = J.Guess st ch remaining in
  assert (Gate.eligible (i,j) st ch); P.logs E.project st.past;
  let Some sc = st.world.at server in
  assert (sc.side == N.Server /\ sc.live);
  assert (Pair.charged b k a h i j (Pair.Pending st ch remaining) ==
    Score.probability (T.follow b k st (T.run b k a remaining) ch) (Hit.hit h (i,j)));
  match prefix.progress with
  | O.Received _ _ _ _ -> Atlas.KeySchedule.ActivePairClientDomain.historical k; Early.received client h i j b k a p prefix z
  | O.Prefix (Cursor.Live _ _ _) ->
    introduce forall (out:Hello.receipt). Some? out.issued ==> Setup.initial out prefix == Setup.Offer prefix
      with (match out.issued with | Some (_,_) | None -> ())
  | O.Prefix Cursor.Closed ->
    let Some (N.Client,pt,ep,live) = Chain.last client st.past in
    Protected.protected_client client i j b k a h st ep pt live server offered cap remaining sc;
    P.last E.project client st.past;
    let n = min offered (B.length sc.pending) in let work = min b.per_drive st.world.work_left in
    let d = k.drive N.Server sc.local st.world.rng (B.take n sc.pending) cap work in
    let score = Refresh.after b k a remaining h i j server offered cap st sc in
    let one (q:N.quantum E.local N.Server n cap) : Lemma (score q <=. 0.0R) =
      Peer.closed_at_refresh client server i j h b k a remaining offered cap st sc q in
    FStar.Classical.forall_intro one; D.supported_all d (fun q -> score q <=. 0.0R);
    Score.upper d score 0.0R; Refresh.score b k a remaining h i j server offered cap st sc

module Entry = Atlas.KeySchedule.ActivePairRefreshEntry
module I = Atlas.KeySchedule.ActivePairInterleaving
module RNG = Atlas.KeySchedule.RandomTrace

let prepared (client:N.sid) (i j:nat{i < j}) (b:N.limits) (p:U.profile) (k:Residual.kernel p{Pre.covers b k})
  (v:N.kernel CS.connection_state{P.setup E.project k v /\ Server.initializes v /\ Src.initializes v /\
    Domain.admissible k v})
  (a:N.strategy) (h:H.hash) (prefix:O.local) (limit:nat{limit <= b.actions})
  (st:T.state E.local) (server offered cap remaining:nat) (blank:E.local)
  (f:X.functions{X.realizes f}) (x:C.x25519_private) (cfg:CS.connection_config) (capacity:nat) (policy:RNG.failure_policy) :
  Lemma (requires (let ch = Some (N.Drive server offered cap) in
    Residual.good client i j limit k p prefix (J.Guess st ch remaining) /\
    Pos.ticket i (P.trace E.project st.past) == Some (f.public x) /\
    0.0R <. Pair.charged b k a h i j (Pair.Pending st ch remaining)))
    (ensures (let ch = Some (N.Drive server offered cap) in
      let z = W.visible client blank (W.Guessed st.world ch remaining) in
      match Select.select client blank (Some (f.public x)) Select.fresh z with | None -> False | Some plan ->
        plan.cut == I.DriveAt (Entry.shadow client server blank st.world) server offered cap remaining /\
        client <> server /\ plan.server == server /\ plan.ready /\ plan.room /\
        (match Tools.resolve client k plan with | None -> False | Some m ->
          Tools.selected client k plan cfg capacity b.actions policy ==
          Some (Tools.provision (CS.aead_alg_of_cipher_suite plan.header.suite) cfg capacity b.actions m policy)) /\
        (forall (out:Hello.receipt). Some? out.issued ==> Setup.initial out prefix == Setup.Offer prefix))) =
  selected client i j b k v a h p prefix limit st server offered cap remaining blank f x;
  live_prefix client i j b p k a h prefix limit st server offered cap remaining;
  Entry.selected client server blank st.world offered cap remaining (Some (f.public x)) Select.fresh

module A = Atlas.KeySchedule.ActiveAuthBranches
module M = Atlas.KeySchedule.ActiveMixedRefresh
module Draw = Atlas.KeySchedule.ActiveRefreshProgram
module RT = TLS13.Crypto.RandomTrace
module SP = Atlas.KeySchedule.ActivePairHello
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Stop = Atlas.KeySchedule.ActiveServerRefreshStop
module Selection = Atlas.KeySchedule.ActiveServerSelection
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module Sign = Atlas.KeySchedule.Signing

private let rebind (src dst:A.source) (ticks:pos) (ep:M.endpoint src ticks)
  (ep':M.endpoint dst ticks{ep' == ep /\ not (BH.uses_hybrid_flight ep.conn)}) (n cap:nat) (d:Draw.draw) :
  Lemma (M.issue src ticks ep n cap d == M.issue dst ticks ep' n cap d) =
  match Stop.reason ep.conn d with
  | Some _ -> ()
  | None ->
    let a = Selection.issue src ep.conn d ticks n cap in
    let b = Selection.issue dst ep'.conn d ticks n cap in
    assert (SH.refresh ep.conn d ticks n cap == Some a /\ SH.refresh ep.conn d ticks n cap == Some b);
    assert (a == b);
    assert (M.issue src ticks ep n cap d == E.retain_server ep a);
    assert (M.issue dst ticks ep' n cap d == E.retain_server ep' b)

let credential_source (cred:N.credential) (cfg:CS.connection_config) :
  GTot (src:A.source{src.cred == cred /\ src.cfg == cfg /\ src.signer == Sign.concrete cred.identity cred.scalar}) =
  C.lemma_credential_signature_scheme_def cred.identity;
  {cred;cfg;signer=Sign.concrete cred.identity cred.scalar}

let draw_at (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (h:H.hash) (i j server offered cap remaining:nat)
  (st:T.state E.local{cap <= st.world.output_left}) (sc:Refresh.cell st server) (plan:Select.plan) (x:C.x25519_private) =
  let n = min offered (B.length sc.pending) in
  exists (src:A.source) (ep:M.endpoint src plan.ticks) (run:Draw.draw -> Tot (N.quantum E.local N.Server n cap))
    (rng:RNG.source) (pol:RNG.failure_policy{RNG.per_call rng pol}) (hist:RT.trace).
    ep == sc.local /\ SP.classical ep.conn x /\ not (BH.uses_hybrid_flight ep.conn) /\
    (forall d. run d == M.issue src plan.ticks ep n cap d) /\ RT.public_history hist == st.world.rng /\
    Pair.charged b k a h i j (Pair.Pending st (Some (N.Drive server offered cap)) remaining) ==
      Refresh.draw_score run rng hist (Refresh.after b k a remaining h i j server offered cap st sc)

let bound_source (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (h:H.hash) (i j server offered cap remaining:nat)
  (st:T.state E.local{cap <= st.world.output_left}) (sc:Refresh.cell st server) (plan:Select.plan) (x:C.x25519_private)
  (cred:N.credential) :
  Lemma (requires draw_at b k a h i j server offered cap remaining st sc plan x /\
    (match sc.local.conn.cs_model.model_config.config_server with
     | Some cfg -> cfg.server_credential_identity == cred.identity | None -> False))
    (ensures (let src = credential_source cred sc.local.conn.cs_model.model_config in
      let n = min offered (B.length sc.pending) in
      exists (ep:M.endpoint src plan.ticks) (run:Draw.draw -> Tot (N.quantum E.local N.Server n cap))
        (rng:RNG.source) (pol:RNG.failure_policy{RNG.per_call rng pol}) (hist:RT.trace).
        ep == sc.local /\ SP.classical ep.conn x /\ not (BH.uses_hybrid_flight ep.conn) /\
        (forall d. run d == M.issue src plan.ticks ep n cap d) /\ RT.public_history hist == st.world.rng /\
        Pair.charged b k a h i j (Pair.Pending st (Some (N.Drive server offered cap)) remaining) ==
          Refresh.draw_score run rng hist (Refresh.after b k a remaining h i j server offered cap st sc))) =
  let dst = credential_source cred sc.local.conn.cs_model.model_config in
  eliminate exists (src:A.source) (ep:M.endpoint src plan.ticks) (run:Draw.draw -> Tot (N.quantum E.local N.Server (min offered (B.length sc.pending)) cap))
    (rng:RNG.source) (pol:RNG.failure_policy{RNG.per_call rng pol}) (hist:RT.trace).
    ep == sc.local /\ SP.classical ep.conn x /\ not (BH.uses_hybrid_flight ep.conn) /\
    (forall d. run d == M.issue src plan.ticks ep (min offered (B.length sc.pending)) cap d) /\ RT.public_history hist == st.world.rng /\
    Pair.charged b k a h i j (Pair.Pending st (Some (N.Drive server offered cap)) remaining) ==
      Refresh.draw_score run rng hist (Refresh.after b k a remaining h i j server offered cap st sc)
  with (
    let ep':M.endpoint dst plan.ticks = ep in
    let one d : Lemma (run d == M.issue dst plan.ticks ep' (min offered (B.length sc.pending)) cap d) =
      rebind src dst plan.ticks ep ep' (min offered (B.length sc.pending)) cap d in
    FStar.Classical.forall_intro one;
    introduce exists (e:M.endpoint dst plan.ticks) (g:Draw.draw -> Tot (N.quantum E.local N.Server (min offered (B.length sc.pending)) cap))
      (r:RNG.source) (q:RNG.failure_policy{RNG.per_call r q}) (t:RT.trace).
      e == sc.local /\ SP.classical e.conn x /\ not (BH.uses_hybrid_flight e.conn) /\
      (forall d. g d == M.issue dst plan.ticks e (min offered (B.length sc.pending)) cap d) /\ RT.public_history t == st.world.rng /\
      Pair.charged b k a h i j (Pair.Pending st (Some (N.Drive server offered cap)) remaining) ==
        Refresh.draw_score g r t (Refresh.after b k a remaining h i j server offered cap st sc)
    with ep' run rng pol hist and ())

// Keep the source and private history witnessing this very scheduler action.
// Neither is reconstructed from the public failure/success log.
private let shape (client server:N.sid{client <> server}) (blank:E.local) (w:N.world E.local)
  (sc:N.cell E.local{w.at server == Some sc}) (pub:option B.bytes) (o c r:nat) :
  Lemma (match Select.select client blank pub Select.fresh (W.visible client blank (W.Guessed w (Some (N.Drive server o c)) r)) with
    | None -> True | Some plan -> plan.build == SP.builder plan.header /\ plan.weight == Select.fresh [] 128 /\
      plan.ready == SH.ready sc.local.conn /\ plan.room == SH.send_room sc.local.conn) =
  let shadow = Atlas.KeySchedule.ActivePairFlightSuffix.table client client blank (Atlas.KeySchedule.ActivePairMonitorErase.erase w) in
  assert (shadow.at server == Some sc);
  match sc.local.pc with | E.Server (Atlas.KeySchedule.ActiveServerClock.Tick _) -> () | _ -> ()

let at_guess (client:N.sid) (i j:nat{i < j}) (b:N.limits) (p:U.profile) (k:Residual.kernel p{Pre.covers b k})
  (v:N.kernel CS.connection_state{P.setup E.project k v /\ Server.initializes v /\ Src.initializes v /\
    Domain.admissible k v})
  (a:N.strategy) (h:H.hash) (prefix:O.local) (limit:nat{limit <= b.actions})
  (st:T.state E.local) (server offered cap remaining:nat) (blank:E.local)
  (f:X.functions{X.realizes f}) (x:C.x25519_private) (capacity:nat) (policy:RNG.failure_policy) :
  Lemma (requires (let ch = Some (N.Drive server offered cap) in
    Residual.good client i j limit k p prefix (J.Guess st ch remaining) /\
    Pos.ticket i (P.trace E.project st.past) == Some (f.public x) /\
    0.0R <. Pair.charged b k a h i j (Pair.Pending st ch remaining)))
    (ensures (let ch = Some (N.Drive server offered cap) in
      match st.world.at server with | None -> False | Some sc ->
      match Select.select client blank (Some (f.public x)) Select.fresh (W.visible client blank (W.Guessed st.world ch remaining)) with
      | None -> False | Some plan -> sc.live /\ sc.side == N.Server /\ cap <= st.world.output_left /\ st.world.work_left > 0 /\
        client <> server /\ plan.server == server /\ plan.cut == I.DriveAt (Entry.shadow client server blank st.world) server offered cap remaining /\
        plan.header == SP.header_of sc.local.conn /\ plan.ready /\ plan.room /\
        plan.build == SP.builder plan.header /\ plan.weight == Select.fresh [] 128 /\
        plan.ready == SH.ready sc.local.conn /\ plan.room == SH.send_room sc.local.conn /\
        plan.ingress.physical == sc.local.physical /\ plan.ingress.ahead == sc.local.ahead /\
        (match prefix.progress with | O.Prefix (Cursor.Live _ _ _) -> True | _ -> False) /\
        (match Tools.resolve client k plan with | None -> False | Some m ->
          Select.certificate sc.local.conn == Some m.chain /\
          Tools.selected client k plan p.cfg capacity b.actions policy ==
            Some (Tools.provision (CS.aead_alg_of_cipher_suite plan.header.suite) p.cfg capacity b.actions m policy)) /\
        draw_at b k a h i j server offered cap remaining st sc plan x)) =
  let ch = Some (N.Drive server offered cap) in
  prepared client i j b p k v a h prefix limit st server offered cap remaining blank f x p.cfg capacity policy;
  selected client i j b k v a h p prefix limit st server offered cap remaining blank f x;
  live_prefix client i j b p k a h prefix limit st server offered cap remaining;
  assert (Gate.eligible (i,j) st ch);
  let Some sc = st.world.at server in
  let Some plan = Select.select client blank (Some (f.public x)) Select.fresh (W.visible client blank (W.Guessed st.world ch remaining)) in
  shape client server blank st.world sc (Some (f.public x)) offered cap remaining;
  Mass.selected b k a remaining h i j client server offered cap st sc f x blank Select.fresh;
  Pos.selected sc.local.conn x;
  let value = Pair.charged b k a h i j (Pair.Pending st ch remaining) in
  assert (value == Score.probability (T.follow b k st (T.run b k a remaining) ch) (Hit.hit h (i,j)));
  Refresh.positive b k a remaining h i j server offered cap st sc;
  eliminate exists (src:A.source) (ticks:pos) (ep:M.endpoint src ticks) (run:Draw.draw -> Tot (N.quantum E.local N.Server (min offered (B.length sc.pending)) cap))
    (rng:RNG.source) (pol:RNG.failure_policy{RNG.per_call rng pol}) (hist:RT.trace).
    sc.local == ep /\ (forall d. run d == M.issue src ticks ep (min offered (B.length sc.pending)) cap d) /\ RT.public_history hist == st.world.rng /\
    Score.probability (T.follow b k st (T.run b k a remaining) (Some (N.Drive server offered cap))) (Hit.hit h (i,j)) ==
      Refresh.draw_score run rng hist (Refresh.after b k a remaining h i j server offered cap st sc)
  with (
    assert (sc.local.pc == E.Server (Atlas.KeySchedule.ActiveServerClock.Tick plan.ticks));
    assert (ticks == plan.ticks);
    introduce exists (s:A.source) (e:M.endpoint s plan.ticks) (g:Draw.draw -> Tot (N.quantum E.local N.Server (min offered (B.length sc.pending)) cap))
      (r:RNG.source) (q:RNG.failure_policy{RNG.per_call r q}) (t:RT.trace).
      e == sc.local /\ SP.classical e.conn x /\ not (BH.uses_hybrid_flight e.conn) /\
      (forall d. g d == M.issue s plan.ticks e (min offered (B.length sc.pending)) cap d) /\ RT.public_history t == st.world.rng /\
      Pair.charged b k a h i j (Pair.Pending st (Some (N.Drive server offered cap)) remaining) ==
        Refresh.draw_score g r t (Refresh.after b k a remaining h i j server offered cap st sc)
    with src ep run rng pol hist and ();
    assert (draw_at b k a h i j server offered cap remaining st sc plan x) by
      (FStar.Tactics.norm [delta_only [`%draw_at]; iota; zeta]; FStar.Tactics.smt ()))
