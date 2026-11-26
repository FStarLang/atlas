module Atlas.KeySchedule.ActivePairServerTailSchedule

open FStar.Real
module T = Atlas.KeySchedule.ActivePairServerTail
module V = Atlas.KeySchedule.ActivePairWriterState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module Chron = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Cmt = Atlas.KeySchedule.ActivePairClientCommit
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module B = TLS13.Bytes
module Rd = Atlas.KeySchedule.RecordRead
module F = Atlas.KeySchedule.Finished

#set-options "--z3rlimit 10"

let visible (client server:N.sid) (blank:E.local) (z:I.boundary E.local) =
  Mon.boundary (Pair.redact client server blank z)

let score (client server:N.sid) (blank:E.local) (test:I.boundary E.local -> Tot real) (z:I.boundary E.local) =
  test (visible client server blank z)

private let select (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (u:N.world E.local{u.work_left > 0}) (c:N.cell E.local{u.at server == Some c /\ c.side == N.Server /\ c.live})
  (offered:nat) (cap:nat{cap <= u.output_left}) (remaining:nat) (width:nat -> nat) (fuel:pos)
  (saved:T.ingress) (state:V.progress) (v:T.cursor{V.tail_cursor saved state == Some v})
  (rd:Rd.message_decoder) (fin:F.builder) (kc:TLS.Secrets.secret) :
  Lemma (let r = T.drive rd fin kc width fuel v (B.take (min offered (B.length c.pending)) c.pending) in
    let next = match r.next with | None -> V.Closed | Some pc -> V.AwaitClient pc in
    let shadow = Cmt.commit b server blank u c offered cap r.used r.status in
    V.tail_schedule client server blank b k a width fuel saved rd fin kc state (I.DriveAt u server offered cap remaining)
    == Some (next,D.map (visible client server blank) (I.until (Pair.pair client server) b k a remaining shadow))) =
  let r = T.drive rd fin kc width fuel v (B.take (min offered (B.length c.pending)) c.pending) in
  let next = match r.next with | None -> V.Closed | Some pc -> V.AwaitClient pc in
  let shadow = Cmt.commit b server blank u c offered cap r.used r.status in
  assert (V.tail_schedule client server blank b k a width fuel saved rd fin kc state
    (I.DriveAt u server offered cap remaining) ==
    Some (next,D.map (visible client server blank) (I.until (Pair.pair client server) b k a remaining shadow)))
    by (FStar.Tactics.norm [delta_only [`%V.tail_schedule;`%visible];iota;zeta]; FStar.Tactics.smt ())

let wait (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (remaining:nat) (w u:N.world E.local) (test:I.boundary E.local -> Tot real) :
  Lemma (requires I.agrees (Pair.pair client server) (Mon.erase w) u)
    (ensures (let mask = Pair.pair client server in let f = visible client server blank in
      D.expect (D.map f (I.until mask b k a remaining u)) test ==
      G.expect (I.until mask b k a remaining w) (score client server blank test))) =
  let mask = Pair.pair client server in let f = visible client server blank in
  let obs = score client server blank test in let d = I.until mask b k a remaining u in
  let aligned (x y:I.boundary E.local) : Lemma (I.aligned mask x y ==> obs x == obs y) =
    if I.aligned mask x y then Pair.same client server blank x y in
  let erased (x y:I.boundary E.local) : Lemma (Mon.boundary x == Mon.boundary y ==> obs x == obs y) =
    if Mon.boundary x == Mon.boundary y then Mon.redacted client server blank x y in
  FStar.Classical.forall_intro_2 aligned; FStar.Classical.forall_intro_2 erased;
  calc (==) {
    D.expect (D.map (visible client server blank) (I.until (Pair.pair client server) b k a remaining u)) test;
    == {D.expect_map_as (I.until (Pair.pair client server) b k a remaining u) (visible client server blank) test obs} D.expect d obs;
    == {D.supported_all d (fun z -> obs z == obs z); G.agrees d obs obs} G.expect d obs;
    == {I.masked mask b k a remaining (Mon.erase w) u obs obs}
    G.expect (I.until mask b k a remaining (Mon.erase w)) obs;
    == {Mon.until mask b k a remaining w (Mon.erase w) obs obs}
    G.expect (I.until mask b k a remaining w) obs;
  }

let scheduled (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (remaining:nat) (st:Chron.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u /\ u.work_left > 0})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (width:nat -> nat) (fuel:pos)
  (saved:T.ingress) (state:V.progress) (v:T.cursor{V.tail_cursor saved state == Some v})
  (rd:Rd.message_decoder) (fin:F.builder) (kc:TLS.Secrets.secret)
  (q:N.quantum E.local N.Server (min offered (B.length c.pending)) cap)
  (test:V.progress -> I.boundary E.local -> Tot real) :
  Lemma (requires (let r = T.drive rd fin kc width fuel v (B.take (min offered (B.length c.pending)) c.pending) in
    q.outcome == r.status /\ q.consumed == r.used /\ q.emitted == B.empty /\ q.draws == [] /\ q.attempts == []))
    (ensures (let d = V.tail_schedule client server blank b k a width fuel saved rd fin kc state
      (I.DriveAt u server offered cap remaining) in
      let n = min offered (B.length c.pending) in
      let native = Chron.driven k st server c n cap (min b.per_drive u.work_left) (N.Drive server offered cap) q in
      let r = T.drive rd fin kc width fuel v (B.take n c.pending) in
      let next = match r.next with | None -> V.Closed | Some pc -> V.AwaitClient pc in
      match d with | None -> False | Some (post,cuts) ->
        post == next /\ D.expect cuts (test post) ==
          G.expect (I.until (Pair.pair client server) b k a remaining native.world)
            (score client server blank (test next)))) =
  Cmt.selected_frame client server server b k st u blank c offered cap q;
  let n = min offered (B.length c.pending) in
  let native = Chron.driven k st server c n cap (min b.per_drive u.work_left) (N.Drive server offered cap) q in
  let shadow = Cmt.commit b server blank u (Some?.v (u.at server)) offered cap q.consumed q.outcome in
  let r = T.drive rd fin kc width fuel v (B.take n c.pending) in
  let next = match r.next with | None -> V.Closed | Some pc -> V.AwaitClient pc in
  let d = I.until (Pair.pair client server) b k a remaining shadow in
  let cuts = D.map (visible client server blank) d in
  assert (Some? (u.at server) /\ (Some?.v (u.at server)).side == N.Server /\ (Some?.v (u.at server)).live);
  select client server blank b k a u (Some?.v (u.at server)) offered cap remaining width fuel saved state v rd fin kc;
  assert (V.tail_schedule client server blank b k a width fuel saved rd fin kc state
    (I.DriveAt u server offered cap remaining) == Some (next,cuts));
  wait client server blank b k a remaining native.world shadow (test next)

module Steps = Atlas.KeySchedule.ActivePairServerTailSteps
module C = TLS13.Crypto.Spec
module SZ = FStar.SizeT
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module Enc = Atlas.KeySchedule.Encoding
module A = Atlas.KeySchedule.ActiveServerInput

let native (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (remaining:nat) (st:Chron.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u /\ u.work_left > 0})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0})
  (saved:T.ingress) (state:V.progress) (alg:C.aead_alg) (traffic:C.secret)
  (v:T.cursor{V.tail_cursor saved state == Some v /\ Steps.aligned alg traffic v c.local})
  (rd:Rd.message_decoder{Rd.message_realizes A.capacity alg 0 rd}) (fin:F.builder{F.realizes Bounds.limit fin})
  (history:TLS13.Crypto.RandomTrace.trace) (net app:B.bytes) (test:V.progress -> I.boundary E.local -> Tot real) :
  Lemma (let n = min offered (B.length c.pending) in let input = B.take n c.pending in
    let q = Steps.native alg traffic v c.local history input cap width fuel net app in
    let after = Chron.driven k st server c n cap (min b.per_drive u.work_left) (N.Drive server offered cap) q in
    match V.tail_schedule client server blank b k a width (SZ.v fuel) saved rd fin (Enc.encode traffic) state
      (I.DriveAt u server offered cap remaining) with
    | None -> False
    | Some (post,cuts) ->
      (match post with | V.Closed -> q.outcome <> N.Running
       | V.AwaitClient next -> q.outcome == N.Running /\ Steps.aligned alg traffic next q.local' | _ -> False) /\
      D.expect cuts (test post) == G.expect (I.until (Pair.pair client server) b k a remaining after.world)
        (score client server blank (test post))) =
  let input = B.take (min offered (B.length c.pending)) c.pending in
  let q = Steps.native alg traffic v c.local history input cap width fuel net app in
  Steps.exact alg traffic v c.local rd fin history input cap width fuel net app;
  scheduled client server blank b k a remaining st u c offered cap width (SZ.v fuel) saved state v rd fin (Enc.encode traffic) q test;
  match (T.drive rd fin (Enc.encode traffic) width (SZ.v fuel) v input).next with | None | Some _ -> ()

let sampled_native (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (remaining:nat) (st:Chron.state E.local)
  (u:N.world E.local{I.agrees (Pair.pair client server) (Mon.erase st.world) u /\ u.work_left > 0})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0})
  (saved:T.ingress) (state:V.progress) (alg:C.aead_alg) (traffic:C.secret)
  (v:T.cursor{V.tail_cursor saved state == Some v /\ Steps.aligned alg traffic v c.local})
  (rd:Rd.message_decoder{Rd.message_realizes A.capacity alg 0 rd}) (fin:F.builder{F.realizes Bounds.limit fin})
  (history:TLS13.Crypto.RandomTrace.trace) (net app:B.bytes) (test:V.progress -> I.boundary E.local -> Tot real) :
  GTot (p:(V.progress & D.dist (I.boundary E.local)){
    V.tail_schedule client server blank b k a width (SZ.v fuel) saved rd fin (Enc.encode traffic) state
      (I.DriveAt u server offered cap remaining) == Some p /\
    (let n = min offered (B.length c.pending) in
     let q = Steps.native alg traffic v c.local history (B.take n c.pending) cap width fuel net app in
     let post = Chron.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
     (match fst p with | V.Closed -> q.outcome <> N.Running | V.AwaitClient v' -> q.outcome == N.Running /\ Steps.aligned alg traffic v' q.local' | _ -> False) /\
     D.expect (snd p) (test (fst p)) == G.expect (I.until (Pair.pair client server) b k a remaining post.world)
       (score client server blank (test (fst p))))}) =
  native client server blank b k a remaining st u c offered cap width fuel saved state alg traffic v rd fin history net app test;
  let Some p = V.tail_schedule client server blank b k a width (SZ.v fuel) saved rd fin (Enc.encode traffic) state
    (I.DriveAt u server offered cap remaining) in p
