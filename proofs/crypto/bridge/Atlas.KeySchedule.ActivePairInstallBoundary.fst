module Atlas.KeySchedule.ActivePairInstallBoundary

module J = Atlas.KeySchedule.ActivePairJournalCut
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module F = Atlas.KeySchedule.ActivePairFlightSuffix
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module M = Atlas.KeySchedule.ActiveMixedRefresh
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module K = Atlas.KeySchedule.ActiveServerClock
module Chain = Atlas.KeySchedule.ActiveSessionChain
module SI = Atlas.KeySchedule.ActivePairServerInstall
module KP = Atlas.KeySchedule.ServerKeyInstallation
module H = Atlas.KeySchedule.ActivePairHello
module G = Atlas.KeySchedule.ActivePairHelloGame
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module Keys = Atlas.KeySchedule.ActivePairHandshakeKeys
module A = Atlas.KeySchedule.Adaptive
module D = SSProve.Distribution

let writer_ready (server:N.sid) (ticks:nat) (kc ks:A.answer) (z:J.boundary E.local) =
  match z with | J.Ended _ -> True | J.DriveAt st i _ _ _ ->
    if i <> server then True else
    match st.world.at i with | None -> False | Some c ->
      c.side == N.Server /\ c.live /\ ticks > 0 /\ c.local.pc == E.Server (K.Tick ticks) /\
      E.synchronized c.local /\ TLS13.Impl.Server.Types.server_end_to_end_invariant c.local.conn /\
      KP.pending c.local.conn /\ B.length (SI.decode kc) == 32 /\ B.length (SI.decode ks) == 32 /\
      SI.expected c.local.conn CS.TrafficRead (SI.decode kc) /\ SI.expected c.local.conn CS.TrafficWrite (SI.decode ks)

#push-options "--z3rlimit 60"
let writer_boundary (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (remaining:nat) (st:T.state E.local) (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel)
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server /\ c.local == ep})
  (v:B.bytes_of_len 128) (f:X.functions{X.realizes f}) (x:C.x25519_private) :
  Lemma (requires H.classical ep.conn x /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn))
    (ensures (let n = min offered (B.length c.pending) in let out = G.native src fuel ep n cap (Some v) in
      match out.issued with | None -> True | Some (pk,raw) ->
        let ss = f.shared x (f.public (G.exponent v)) in Some? ss /\
        (let t = Enc.from_bytes raw in let nodes = Schedule.make_nodes (DH.encode (f.public x)) pk t t in
         let kc,ks = Keys.answers nodes (Mat.atlas (Some?.v ss) raw raw) in
         let q = M.issue src fuel ep n cap (Some v) in
         let u = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
         D.supported (J.until (F.pair client server) b k a remaining u) (writer_ready server (fuel-1) kc ks)))) =
  let n = min offered (B.length c.pending) in
  SI.issued src fuel ep n cap v f x;
  match (G.native src fuel ep n cap (Some v)).issued with | None -> () | Some (pk,raw) ->
  let t = Enc.from_bytes raw in let nodes = Schedule.make_nodes (DH.encode (f.public x)) pk t t in
  let kc,ks = Keys.answers nodes (Mat.atlas (Some?.v (f.shared x (f.public (G.exponent v)))) raw raw) in
  let q = M.issue src fuel ep n cap (Some v) in
  let u = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
  assert (J.last server u == Some (N.Server,c.intended,q.local',q.outcome = N.Running));
  let mask = F.pair client server in J.frame mask server b k a remaining u;
  let one (z:J.boundary E.local) : Lemma (J.holds server u z ==> writer_ready server (fuel-1) kc ks z) =
    match z with | J.Ended _ -> () | J.DriveAt after i _ _ _ ->
      if i = server then (assert (Chain.slot after.world after.past server);
        match after.world.at server with | None | Some _ -> ()) in
  FStar.Classical.forall_intro one;
  D.supported_mono (J.until mask b k a remaining u) (J.holds server u) (writer_ready server (fuel-1) kc ks)
#pop-options

let installed (writer:bool) (alg:C.aead_alg) (client server:C.secret) (ticks:nat) (x:E.local) =
  ticks > 0 /\ x.pc == E.Server (K.Tick ticks) /\ E.synchronized x /\
  TLS13.Impl.Server.Types.server_end_to_end_invariant x.conn /\
  (if writer then SI.reader x.conn alg client server else
   Atlas.KeySchedule.ServerFlightReplay.at_phase 0 x.conn /\
   x.conn.cs_model.model_record.record_read == SI.record alg client /\
   x.conn.cs_model.model_record.record_write == SI.record alg server)

let after_install (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (remaining:nat) (st:T.state E.local) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server})
  (ticks:pos) (writer:bool) (alg:C.aead_alg) (kc ks:C.secret) :
  Lemma (requires E.synchronized c.local /\ TLS13.Impl.Server.Types.server_end_to_end_invariant c.local.conn /\
    c.local.pc == E.Server (K.Tick ticks) /\
    (if writer then KP.pending c.local.conn /\ alg == CS.negotiated_aead_alg c.local.conn.cs_model.model_handshake /\
      SI.expected c.local.conn CS.TrafficWrite ks /\ SI.expected c.local.conn CS.TrafficRead kc
     else SI.reader c.local.conn alg kc ks))
    (ensures (Atlas.KeySchedule.ActiveServerInstallStep.enabled c.local.conn /\
      (let n = min offered (B.length c.pending) in let q = E.server_install c.local n cap in
       let u = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
       D.supported (J.until (F.pair client server) b k a remaining u)
         (J.at_drive server (installed writer alg kc ks (ticks-1)))))) =
  let n = min offered (B.length c.pending) in
  (if writer then SI.writer c.local ticks n cap kc ks else SI.read c.local ticks n cap alg kc ks);
  let q = E.server_install c.local n cap in let ok = installed writer alg kc ks (ticks-1) in
  let u = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
  assert (J.last server u == Some (N.Server,c.intended,q.local',q.outcome = N.Running));
  (if ticks = 1 then assert (q.outcome == N.Failure) else assert (ok q.local'));
  J.retained (F.pair client server) server b k a remaining u ok
