module Atlas.KeySchedule.ActivePairStartupCommit

module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module T = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Cmt = Atlas.KeySchedule.ActivePairInstallCommit
module Start = Atlas.KeySchedule.ActivePairStartupGame
module Native = Atlas.KeySchedule.ActiveClientStart
module F = Atlas.KeySchedule.ActiveFocusedStartup
module X = Atlas.KeySchedule.X25519
module P = Atlas.KeySchedule.ClientHelloSampling
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module K = Atlas.KeySchedule.ActiveClientClock
module L = FStar.List.Tot

#set-options "--z3rlimit 10"

let mask (client i:N.sid) = i = client

let commit (#s:Type0) (b:N.limits) (client:N.sid) (blank:s) (w:N.world s) (c:N.cell s)
  (offered:nat) (cap:nat{cap <= w.output_left}) (o:Start.receipt{N.Output? o.reply}) =
  let u = {w with rng=L.append w.rng o.draws} in
  Cmt.output u client c offered cap (min b.per_drive w.work_left) o.reply blank

let frame (b:N.limits) (k:N.kernel E.local) (st:T.state E.local) (client:N.sid)
  (u:N.world E.local{I.agrees (mask client) (Mon.erase st.world) u}) (blank:E.local)
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Client (min offered (B.length c.pending)) cap{q.consumed == 0 /\ q.milestones == []}) :
  Lemma (Some? (u.at client) /\
    (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
     let real = T.driven k st client c n cap work (N.Drive client offered cap) q in
     I.agrees (mask client) (Mon.erase real.world)
       (commit b client blank u (Some?.v (u.at client)) offered cap (Start.project q)))) =
  assert (I.slot true (Some c) (u.at client));
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let real = (T.driven k st client c n cap work (N.Drive client offered cap) q).world in
  let shadow = commit b client blank u (Some?.v (u.at client)) offered cap (Start.project q) in
  let each (i:N.sid) : Lemma (I.slot (mask client i) ((Mon.erase real).at i) (shadow.at i)) =
    if i <> client then assert (I.slot false (st.world.at i) (u.at i)) in
  FStar.Classical.forall_intro each

let issued (b:N.limits) (k:N.kernel E.local) (st:T.state E.local) (client:N.sid)
  (u:N.world E.local{I.agrees (mask client) (Mon.erase st.world) u}) (blank:E.local)
  (ticks:pos) (ep:Start.endpoint ticks)
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client /\ c.local == ep})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (f:X.functions) (p:P.p256_public_function)
  (random seed aux:F.draw) :
  Lemma (let o = Start.issued p ep.conn.cs_model.model_config random (F.pk f seed) aux in
    N.Output? o.reply /\ Some? (u.at client) /\
    (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
     let q = E.retain ep (Native.issue f p ep.conn ticks n cap random seed aux) in
     let real = T.driven k st client c n cap work (N.Drive client offered cap) q in
     I.agrees (mask client) (Mon.erase real.world) (commit b client blank u (Some?.v (u.at client)) offered cap o) /\
     (match o.offer with | None -> q.outcome == N.Failure | Some offer ->
       q.local'.pc == E.Client (K.Drain ticks) /\ offer.start_client_key_share_private == None /\
       (match q.local'.conn.cs_model.model_handshake.hs_start with | Some s ->
         offer == Start.erase s /\ TLS13.Impl.ConnectionState.Model.client_hello_of_start offer ==
           TLS13.Impl.ConnectionState.Model.client_hello_of_start s | None -> False)))) =
  let n = min offered (B.length c.pending) in let out = Native.issue f p ep.conn ticks n cap random seed aux in
  let q = E.retain ep out in
  Start.agrees ticks ep f p n cap random seed aux;
  frame b k st client u blank c offered cap q;
  match random,seed,aux with
  | Some r,Some x,Some y -> Start.public_hello (Native.start f p ep.conn.cs_model.model_config r x y)
  | _,_,_ -> ()
