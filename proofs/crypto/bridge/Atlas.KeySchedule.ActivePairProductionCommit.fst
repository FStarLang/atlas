module Atlas.KeySchedule.ActivePairProductionCommit

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActivePairInterleaving
module S = Atlas.KeySchedule.ActivePairFlightSuffix
module Commit = Atlas.KeySchedule.ActivePairInstallCommit
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module SF = Atlas.KeySchedule.ActiveServerFinishedWrite
module Src = Atlas.KeySchedule.ActiveAuthBranches
module K = Atlas.KeySchedule.ActiveServerClock
module B = TLS13.Bytes
module L = FStar.List.Tot
module Flow = TLS13.Impl.Server.Driver.BufferedWorkflow
module CS = TLS13.Spec.StateMachine

#set-options "--z3rlimit 10"

let public_reply (ticks:pos) (cap:nat) (prefix:B.bytes) =
  N.Output prefix (if cap < 58 || ticks = 1 then N.Failure else N.Running)

let shadow (#s:Type0) (b:N.limits) (server:N.sid) (blank:s) (u:N.world s) (cell:N.cell s)
  (offered:nat) (cap:nat{cap <= u.output_left}) (ticks:pos) (prefix:B.bytes) =
  Commit.output u server cell offered cap (min b.per_drive u.work_left) (public_reply ticks cap prefix) blank

let frame (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (st:C.state E.local)
  (u:N.world E.local{I.agrees (S.pair client server) (Mon.erase st.world) u}) (blank:E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server})
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Server (min offered (B.length c.pending)) cap) :
  Lemma (requires q.consumed == 0 /\ q.attempts == [] /\ q.draws == [])
    (ensures (Some? (u.at server) /\ (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
      let real = (C.driven k st server c n cap work (N.Drive server offered cap) q).world in
      I.agrees (S.pair client server) (Mon.erase real) (Commit.output u server (Some?.v (u.at server)) offered cap work
        (N.Output q.emitted q.outcome) blank)))) =
  let mask = S.pair client server in let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
  let real = (C.driven k st server c n cap work (N.Drive server offered cap) q).world in
  let no_events = {q with N.milestones=[]} in
  Mon.ignore_events st.world server c n cap work q;
  FStar.List.Tot.Properties.append_l_nil st.world.rng;
  FStar.List.Tot.Properties.append_l_nil st.world.signatures;
  let z = N.finish_drive st.world server c n cap work no_events in
  assert (Mon.erase (N.finish_drive st.world server c n cap work q) == Mon.erase z);
  assert (I.slot true (Some c) (u.at server));
  let v = Commit.output u server (Some?.v (u.at server)) offered cap work (N.Output q.emitted q.outcome) blank in
  (match c.intended with | None | Some _ -> assert (real.signatures == v.signatures));
  let each (i:N.sid) : Lemma (I.slot (mask i) ((Mon.erase real).at i) (v.at i)) =
    if i <> server then assert (I.slot (mask i) (st.world.at i) (u.at i)) in
  FStar.Classical.forall_intro each

private let clock (ticks:pos) (cap:nat) (after:CS.connection_state{after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent}) :
  Lemma (K.public_status (if cap >= 58 then K.boundary (ticks-1) after else K.Stop Flow.HandshakeTransportFailed) ==
    (if cap < 58 || ticks = 1 then N.Failure else N.Running)) =
  if cap < 58 then () else if ticks = 1 then () else ()

let production (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (st:C.state E.local)
  (u:N.world E.local{I.agrees (S.pair client server) (Mon.erase st.world) u}) (blank:E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (ticks:pos) (src:Src.source) :
  Lemma (requires c.local.pc == E.Server (K.Tick ticks) /\ E.synchronized c.local /\ SF.enabled c.local.conn /\
      c.local.conn.cs_model.model_config == src.cfg)
    (ensures (Some? (u.at server) /\ (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
      let q = E.server_finished_write src c.local n cap in
      let real = C.driven k st server c n cap work (N.Drive server offered cap) q in
      let prefix = B.take (min cap 58) (SF.wire c.local.conn) in
      N.Output q.emitted q.outcome == public_reply ticks cap prefix /\
      I.agrees (S.pair client server) (Mon.erase real.world)
        (Commit.output u server (Some?.v (u.at server)) offered cap work (public_reply ticks cap prefix) blank) /\
      q.milestones == Atlas.KeySchedule.ActiveFinishedLedger.events [SF.entry src.cred.verification_point c.local.conn]))) =
  let x = c.local in let n = min offered (B.length c.pending) in let q = E.server_finished_write src x n cap in
  SF.generates x.conn cap src.cred.identity src.cred.scalar;
  clock ticks cap q.local'.conn;
  frame client server b k st u blank c offered cap q
