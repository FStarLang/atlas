module Atlas.KeySchedule.ActivePairClientCommit

module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module C = Atlas.KeySchedule.ActiveChronology
module B = TLS13.Bytes

#set-options "--z3rlimit 10"

let commit (#s:Type0) (b:N.limits) (client:N.sid) (blank:s) (w:N.world s) (c:N.cell s)
  (offered:nat) (cap:nat{cap <= w.output_left}) (used:nat{used <= min offered (B.length c.pending)})
  (outcome:N.status) =
  let work = min b.per_drive w.work_left in
  let observation = N.Output B.empty outcome in
  N.put {w with output_left=w.output_left-cap; work_left=w.work_left-work;
    public_log=(N.Drive client offered cap,observation)::w.public_log} client
    {c with local=blank;pending=B.drop used c.pending;live=outcome = N.Running}

let selected_frame (client server:N.sid) (id:N.sid{id == client \/ id == server})
  (b:N.limits) (k:N.kernel E.local) (st:C.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u}) (blank:E.local)
  (c:N.cell E.local{st.world.at id == Some c /\ c.live})
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local c.side (min offered (B.length c.pending)) cap) :
  Lemma (requires q.emitted == B.empty /\ q.draws == [] /\ (c.side == N.Server ==> q.attempts == []))
    (ensures (Some? (u.at id) /\ (Some?.v (u.at id)).pending == c.pending /\
      (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
       let native = C.driven k st id c n cap work (N.Drive id offered cap) q in
       I.agrees (Pair.pair client server) (Mon.erase native.world)
         (commit b id blank u (Some?.v (u.at id)) offered cap q.consumed q.outcome)))) =
  let mask = Pair.pair client server in let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
  let native = C.driven k st id c n cap work (N.Drive id offered cap) q in
  Mon.ignore_events st.world id c n cap work q;
  FStar.List.Tot.Properties.append_l_nil st.world.rng;
  FStar.List.Tot.Properties.append_l_nil st.world.signatures;
  assert (I.slot true (Some c) (u.at id));
  let shadow = commit b id blank u (Some?.v (u.at id)) offered cap q.consumed q.outcome in
  let one (i:N.sid) : Lemma (I.slot (mask i) ((Mon.erase native.world).at i) (shadow.at i)) =
    if i <> id then assert (I.slot (mask i) (st.world.at i) (u.at i)) in
  FStar.Classical.forall_intro one;
  match c.side,c.intended with | N.Server,Some _ -> () | _ -> ()

let frame (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (st:C.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u}) (blank:E.local)
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Client (min offered (B.length c.pending)) cap) :
  Lemma (requires q.emitted == B.empty /\ q.draws == [])
    (ensures (Some? (u.at client) /\ (Some?.v (u.at client)).pending == c.pending /\
      (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
       let native = C.driven k st client c n cap work (N.Drive client offered cap) q in
       I.agrees (Pair.pair client server) (Mon.erase native.world)
         (commit b client blank u (Some?.v (u.at client)) offered cap q.consumed q.outcome)))) =
  selected_frame client server client b k st u blank c offered cap q

let verified (#s:Type0) (b:N.limits) (client:N.sid) (blank:s) (w:N.world s) (c:N.cell s)
  (offered:nat) (cap:nat{cap <= w.output_left}) (ok:bool) =
  commit b client blank w c offered cap 0 (if ok then N.Running else N.Failure)

let drained (#s:Type0) (b:N.limits) (client:N.sid) (blank:s) (w:N.world s) (c:N.cell s)
  (offered:nat) (cap:nat{cap <= w.output_left}) (pc:Atlas.KeySchedule.ActiveClientClock.cursor) =
  commit b client blank w c offered cap 0 (Atlas.KeySchedule.ActiveClientClock.public_status pc)
