module Atlas.KeySchedule.ActivePairRefreshEntry

module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module W = Atlas.KeySchedule.ActivePairRefreshWait
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Select = Atlas.KeySchedule.ActivePairRefreshSelect
module R = Atlas.KeySchedule.RandomTrace
module B = TLS13.Bytes

let shadow (#l:Type0) (client server:N.sid) (blank:l) (w:N.world l) =
  Mon.erase (Mask.table client server blank (Mon.erase w))

private let hides (#l:Type0) (client server other:N.sid{other == client \/ other == server}) (blank:l) (w:N.world l) :
  Lemma (I.agrees (Mask.pair client server) (Mon.erase w)
    (Mask.table client other blank (Mon.erase w))) =
  let mask = Mask.pair client server in let z = Mask.table client other blank (Mon.erase w) in
  let each (i:N.sid) : Lemma (I.slot (mask i) (w.at i) (z.at i)) =
    match w.at i with | None -> () | Some c ->
      if not (mask i) then assert (Mask.hide (Mask.pair client other) blank i c.local == c.local) in
  FStar.Classical.forall_intro each

let aligned (#l:Type0) (client server:N.sid) (blank:l) (w:N.world l) :
  Lemma (I.agrees (Mask.pair client server) (Mon.erase w) (shadow client server blank w)) =
  hides client server server blank w

let selected (client server:N.sid) (blank:E.local) (w:N.world E.local) (offered cap remaining:nat)
  (pub:option B.bytes) (policy:R.failure_policy) :
  Lemma (let ch = Some (N.Drive server offered cap) in
    match Select.select client blank pub policy (W.visible client blank (W.Guessed w ch remaining)) with
    | None -> True | Some plan -> plan.cut == I.DriveAt (shadow client server blank w) server offered cap remaining) =
  let ch = Some (N.Drive server offered cap) in
  let z = Mask.table client client blank (Mon.erase w) in
  hides client server client blank w;
  Mask.table_equal client server blank (Mon.erase w) z;
  match z.at server with | None -> () | Some c ->
    match c.local.pc with | E.Server (Atlas.KeySchedule.ActiveServerClock.Tick _) | _ -> ()

let prepared (#l:Type0) (client server:N.sid) (blank:l) (w:N.world l)
  (offered:nat) (cap:nat{cap <= w.output_left}) (remaining:nat)
  (sc:N.cell l{w.at server == Some sc /\ sc.live /\ sc.side == N.Server}) :
  Lemma (let u = shadow client server blank w in Some? (u.at server) /\
    (Some?.v (u.at server)).live /\ (Some?.v (u.at server)).side == N.Server /\
    (let cut = I.DriveAt u server offered cap remaining in Mon.boundary (Mask.redact client server blank cut) == cut)) =
  let u = shadow client server blank w in
  aligned client server blank w;
  assert (I.slot true (Some sc) (u.at server));
  Mask.table_equal client server blank (Mon.erase w) u

let issue (#l #s:Type0) (client server:N.sid) (blank:l) (w:N.world l{w.work_left > 0})
  (offered:nat) (cap:nat{cap <= w.output_left}) (remaining:nat)
  (sc:N.cell l{w.at server == Some sc /\ sc.side == N.Server /\ sc.live})
  (go:(u:N.world l -> N.cell l -> nat -> cap:nat{cap <= u.output_left} -> nat -> s)) :
  Lemma (let u = shadow client server blank w in Some? (u.at server) /\
    J.issue client server blank (I.DriveAt u server offered cap remaining) go ==
    Some (go u (Some?.v (u.at server)) offered cap remaining)) =
  prepared client server blank w offered cap remaining sc

module T = Atlas.KeySchedule.ActiveChronology
module Src = Atlas.KeySchedule.ActiveAuthBranches
module M = Atlas.KeySchedule.ActiveMixedRefresh
module G = Atlas.KeySchedule.ActivePairHelloGame
module Start = Atlas.KeySchedule.ActivePairStartScore
module Reader = Atlas.KeySchedule.ActivePairReaderState
module D = SSProve.Distribution
module Ghost = Atlas.KeySchedule.ActiveGhostScore

let start (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (st:T.state E.local) (src:Src.source) (ticks:pos) (ep:M.endpoint src ticks)
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat)
  (sc:N.cell E.local{st.world.at server == Some sc /\ sc.live /\ sc.side == N.Server /\ sc.local == ep})
  (prior:Reader.result) (draw:Atlas.KeySchedule.ActiveRefreshProgram.draw)
  (test:J.boundary E.local -> Tot FStar.Real.real) :
  Lemma (requires not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\
    Some? (G.native src ticks ep (min offered (B.length sc.pending)) cap draw).issued)
    (ensures (let u = shadow client server blank st.world in Some? (u.at server) /\
      (let n = min offered (B.length sc.pending) in let out = G.native src ticks ep n cap draw in
       let q = M.issue src ticks ep n cap draw in let work = min b.per_drive st.world.work_left in
       let native = T.driven k st server sc n cap work (N.Drive server offered cap) q in
       D.expect (J.start client server blank b k a prior ticks remaining u (Some?.v (u.at server)) offered cap out) test ==
       Ghost.expect (I.until (Mask.pair client server) b k a remaining native.world)
         (Start.score client server blank prior ticks out test)))) =
  aligned client server blank st.world;
  Start.exact client server blank b k a st (shadow client server blank st.world) src ticks ep offered cap sc
    prior remaining draw test
