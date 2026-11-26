module Atlas.KeySchedule.ActivePairWriterOutputRound

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module V = Atlas.KeySchedule.ActivePairWriterState
module Out = Atlas.KeySchedule.ActivePairEncryptedFlight
module Tail = Atlas.KeySchedule.ActivePairServerTailSchedule
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module B = TLS13.Bytes
module W = Atlas.KeySchedule.ActivePairWriterSteps
module Src = Atlas.KeySchedule.ActiveAuthBranches
module Flight = Atlas.KeySchedule.ServerFlight
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Cr = TLS13.Crypto.Spec
module PC = Atlas.KeySchedule.ActivePairProductionCommit

// The public reply contains only the emitted prefix, even when the native
// quantum records a logical production before a short write.
let wait (#s:Type0) (client server:N.sid) (blank:E.local)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (world:N.world E.local)
  (v:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase world) v})
  (resume:I.boundary E.local -> s) (test:s -> Tot real) :
  Lemma (D.expect (V.scheduled client server blank b k a remaining resume v) test ==
    G.expect (I.until (Mask.pair client server) b k a remaining world)
      (Tail.score client server blank (fun cut -> test (resume cut)))) =
  let mask = Mask.pair client server in
  let law = I.until mask b k a remaining v in let obs cut = test (resume cut) in
  calc (==) {
    D.expect (V.scheduled client server blank b k a remaining resume v) test;
    == { assert (V.scheduled client server blank b k a remaining resume v ==
          D.map (fun cut -> resume (Tail.visible client server blank cut))
            (I.until (Mask.pair client server) b k a remaining v)) by (FStar.Tactics.trefl ()) }
      D.expect (D.map (fun cut -> resume (Tail.visible client server blank cut))
        (I.until (Mask.pair client server) b k a remaining v)) test;
    == {D.expect_map_as law (fun cut -> resume (Tail.visible client server blank cut)) test
          (Tail.score client server blank obs)} D.expect law (Tail.score client server blank obs);
    == {D.expect_map_as law (Tail.visible client server blank) obs (Tail.score client server blank obs)}
      D.expect (D.map (Tail.visible client server blank) (I.until (Mask.pair client server) b k a remaining v)) obs;
    == {Tail.wait client server blank b k a remaining world v obs}
      G.expect (I.until (Mask.pair client server) b k a remaining world) (Tail.score client server blank obs);
  }

let scheduled (#s:Type0) (client server:N.sid{client <> server}) (blank:E.local)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (st:T.state E.local)
  (u:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat)
  (q:N.quantum E.local N.Server (min offered (B.length c.pending)) cap)
  (out:Out.result{out.reply == N.Output q.emitted q.outcome})
  (resume:I.boundary E.local -> s) (test:s -> Tot real) :
  Lemma (requires q.consumed == 0 /\ q.draws == [] /\ q.attempts == [])
    (ensures (Some? (u.at server) /\
      (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
       let post = T.driven k st server c n cap work (N.Drive server offered cap) q in
       let v = Out.committed b server blank u (Some?.v (u.at server)) offered cap out in
       I.agrees (Mask.pair client server) (Mon.erase post.world) v /\
       D.expect (V.scheduled client server blank b k a remaining resume v) test ==
         G.expect (I.until (Mask.pair client server) b k a remaining post.world)
           (Tail.score client server blank (fun cut -> test (resume cut)))))) =
  PC.frame client server b k st u blank c offered cap q;
  let post = T.driven k st server c (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left)
    (N.Drive server offered cap) q in
  wait client server blank b k a remaining post.world
    (Out.committed b server blank u (Some?.v (u.at server)) offered cap out) resume test

type writing = w:V.writer{V.ready w /\
  (V.Extensions? w.phase \/ V.Certificate? w.phase \/ V.CertificateVerify? w.phase)}

let format (w:writing) (alg:Cr.aead_alg) (chain:Flight.chain) : GTot (Out.format alg) =
  match w.phase with | V.Extensions -> Out.formatter 0 alg chain | V.Certificate -> Out.formatter 1 alg chain
  | V.CertificateVerify bytes -> Out.cv_format alg bytes

let selected_format (#alg:Cr.aead_alg) (tools:V.tools alg) (w:writing) =
  match w.phase with | V.Extensions -> tools.unsigned 0 | V.Certificate -> tools.unsigned 1
  | V.CertificateVerify bytes -> tools.signed bytes

let next_phase (w:writing) =
  match w.phase with | V.Extensions -> V.Certificate | V.Certificate -> V.Sign | V.CertificateVerify _ -> V.Finished

let successor (w:writing) (out:Out.result) =
  let next = next_phase w in
  let N.Output _ status = out.reply in V.advance w next out.transcript status

let native (src:Src.source) (alg:Cr.aead_alg) (kc ks:Cr.secret) (chain:Flight.chain)
  (w:writing) (x:E.local{W.aligned src alg kc ks w x /\
    (match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False)})
  (n cap:nat) : GTot (q:N.quantum E.local N.Server n cap{
    let out = Out.write (format w alg chain) w.transcript w.ticks cap (Tr.native alg ks Tr.RecordKey) (Tr.native alg ks Tr.RecordIV) in
    out.reply == N.Output q.emitted q.outcome /\ W.continues src alg kc ks q (successor w out) /\
    q.draws == [] /\ q.attempts == [] /\ q.consumed == 0 /\ q.milestones == [] /\
    Atlas.KeySchedule.ActiveServerFlightStep.enabled (W.stage w.phase) x.conn /\
    q == E.server_flight_write src (W.stage w.phase) x n cap}) =
  match w.phase with
  | V.Extensions -> W.unsigned src alg kc ks w x chain n cap; E.server_flight_write src 0 x n cap
  | V.Certificate -> W.unsigned src alg kc ks w x chain n cap; E.server_flight_write src 1 x n cap
  | V.CertificateVerify bytes -> W.signed src alg kc ks w x bytes chain n cap; E.server_flight_write src 3 x n cap

module Await = Atlas.KeySchedule.ActivePairAwaitReport
module J = Atlas.KeySchedule.ActivePairJournalCut
module H = Atlas.KeySchedule.ActiveCollisionReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication

let compare (#s:Type0) (client server:N.sid{client <> server}) (blank:E.local)
  (i j:nat{i < j}) (hash:H.hash) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (st:T.state E.local{Await.waiting client i j st})
  (u:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat)
  (q:N.quantum E.local N.Server (min offered (B.length c.pending)) cap{q.consumed == 0 /\ q.draws == [] /\ q.attempts == []})
  (out:Out.result{out.reply == N.Output q.emitted q.outcome})
  (resume:I.boundary E.local -> s) (test:s -> Tot real) :
  Lemma (requires (let n = min offered (B.length c.pending) in
    let post = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
    (forall x. 0.0R <=. test x) /\ D.supported (J.until (Mask.pair client server) b k a remaining post)
      (Await.drive client i j b k a hash (Tail.score client server blank (fun z -> test (resume z))))))
    (ensures (Some? (u.at server) /\
      (let n = min offered (B.length c.pending) in
       let post = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
       let shadow = Out.committed b server blank u (Some?.v (u.at server)) offered cap out in
       G.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) <=.
         D.expect (V.scheduled client server blank b k a remaining resume shadow) test))) =
  scheduled client server blank b k a st u c offered cap remaining q out resume test;
  let obs = Tail.score client server blank (fun z -> test (resume z)) in
  let positive (v:N.world E.local) : Lemma (0.0R <=. obs (I.Ended v)) =
    assert (0.0R <=. test (resume (Tail.visible client server blank (I.Ended v)))) in
  FStar.Classical.forall_intro positive;
  Await.server_drives client server i j hash b k a remaining st c offered cap q obs
