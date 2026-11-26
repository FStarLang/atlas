module Atlas.KeySchedule.ActivePairStartScore

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module Cmt = Atlas.KeySchedule.ActivePairFlightCommit
module Reader = Atlas.KeySchedule.ActivePairReaderState
module G = Atlas.KeySchedule.ActivePairHelloGame
module Ghost = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module Src = Atlas.KeySchedule.ActiveAuthBranches
module M = Atlas.KeySchedule.ActiveMixedRefresh
module B = TLS13.Bytes
module Draw = Atlas.KeySchedule.ActiveRefreshProgram

#set-options "--z3rlimit 10"

let frame (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local)
  (shadow:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) shadow})
  (src:Src.source) (ticks:pos) (ep:M.endpoint src ticks) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (cell:N.cell E.local{st.world.at server == Some cell /\ cell.live /\ cell.side == N.Server /\ cell.local == ep})
  (blank:E.local) (d:Draw.draw) :
  Lemma (requires not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\
    Some? (G.native src ticks ep (min offered (B.length cell.pending)) cap d).issued)
    (ensures (Some? d /\ Some? (shadow.at server) /\
      (let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
       let q = M.issue src ticks ep n cap d in let out = G.native src ticks ep n cap d in
       let native = T.driven k st server cell n cap work (N.Drive server offered cap) q in
       I.agrees (Pair.pair client server) (Mon.erase native.world)
         (Cmt.commit shadow server (Some?.v (shadow.at server)) offered cap work blank true out.reply)))) =
  Pair.issued client server b k st src ticks ep offered cap cell blank d;
  let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
  let q = M.issue src ticks ep n cap d in let out = G.native src ticks ep n cap d in
  let native = (T.driven k st server cell n cap work (N.Drive server offered cap) q).world in
  assert (I.slot true (Some cell) (shadow.at server));
  let u = Cmt.commit shadow server (Some?.v (shadow.at server)) offered cap work blank true out.reply in
  FStar.List.Tot.Properties.append_l_nil st.world.signatures;
  (match cell.intended with | None | Some _ -> assert (native.signatures == u.signatures));
  let mask = Pair.pair client server in
  let each (i:N.sid) : Lemma (I.slot (mask i) ((Mon.erase native).at i) (u.at i)) =
    if i <> server then assert (I.slot (mask i) (st.world.at i) (shadow.at i)) in
  FStar.Classical.forall_intro each

let score (#l:Type0) (client server:N.sid) (blank:l) (prior:Reader.result) (ticks:pos)
  (out:G.receipt) (test:J.boundary l -> Tot real) (z:I.boundary l) =
  test (J.initial_boundary client server blank prior ticks out z)

let exact (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (st:T.state E.local) (shadow:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) shadow})
  (src:Src.source) (ticks:pos) (ep:M.endpoint src ticks) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (cell:N.cell E.local{st.world.at server == Some cell /\ cell.live /\ cell.side == N.Server /\ cell.local == ep})
  (prior:Reader.result) (remaining:nat) (d:Draw.draw) (test:J.boundary E.local -> Tot real) :
  Lemma (requires not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\
    Some? (G.native src ticks ep (min offered (B.length cell.pending)) cap d).issued)
    (ensures (Some? (shadow.at server) /\ (let n = min offered (B.length cell.pending) in
      let out = G.native src ticks ep n cap d in let q = M.issue src ticks ep n cap d in
      let native = T.driven k st server cell n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
      D.expect (J.start client server blank b k a prior ticks remaining shadow (Some?.v (shadow.at server)) offered cap out) test ==
      Ghost.expect (I.until (Pair.pair client server) b k a remaining native.world)
        (score client server blank prior ticks out test)))) =
  frame client server b k st shadow src ticks ep offered cap cell blank d;
  let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
  let out = G.native src ticks ep n cap d in let q = M.issue src ticks ep n cap d in
  let native = (T.driven k st server cell n cap work (N.Drive server offered cap) q).world in
  let mask = Pair.pair client server in let c = Some?.v (shadow.at server) in
  let u = Cmt.commit shadow server c offered cap work blank true out.reply in
  let value = score client server blank prior ticks out test in let law = I.until mask b k a remaining u in
  let same (z t:I.boundary E.local) : Lemma (Mon.boundary z == Mon.boundary t ==> value z == value t) =
    if Mon.boundary z == Mon.boundary t then Mon.redacted client server blank z t in
  let aligned (z t:I.boundary E.local) : Lemma (I.aligned mask z t ==> value z == value t) =
    if I.aligned mask z t then Pair.same client server blank z t in
  FStar.Classical.forall_intro_2 same; FStar.Classical.forall_intro_2 aligned;
  Mon.until mask b k a remaining native (Mon.erase native) value value;
  I.masked mask b k a remaining (Mon.erase native) u value value;
  D.supported_all law (fun z -> value z == value z); Ghost.agrees law value value;
  J.start_expect client server blank b k a prior ticks remaining shadow c offered cap out test value
