module Atlas.KeySchedule.ActivePairJournalScore

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module J = Atlas.KeySchedule.ActivePairJournalCut
module I = Atlas.KeySchedule.ActivePairInterleaving
module Ghost = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module F = Atlas.KeySchedule.ActivePairFlightSuffix
module U = Atlas.KeySchedule.ActivePairRefresh
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module H = Atlas.KeySchedule.ActiveCollisionReport
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module M = Atlas.KeySchedule.ActiveMixedRefresh
module G = Atlas.KeySchedule.ActivePairHelloGame
module R = Atlas.KeySchedule.ActiveRefreshProgram
module P = Atlas.KeySchedule.ActiveTraceProjection
module A = Atlas.KeySchedule.Adaptive
module S = SSProve.Stopped
module B = TLS13.Bytes

let continued (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (win:T.state s -> GTot bool) (cut:J.boundary s) = Ghost.probability (J.resume b k a cut) win

private let rec split (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (win:T.state s -> GTot bool)
  (d:D.dist (J.boundary s)) : Lemma (Ghost.probability (D.bind d (J.resume b k a)) win ==
    Ghost.expect d (continued b k a win)) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> split b k a win l; split b k a win r | _ -> ()

private let rec mapped (#s:Type0) (d:D.dist (J.boundary s)) (score:I.boundary s -> GTot real) :
  Lemma (Ghost.expect (D.map J.erase d) score == Ghost.expect d (fun z -> score (J.erase z))) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> mapped l score; mapped r score | _ -> ()

// The left score may inspect the full native past; the reduction's
// score is only a function of the erased boundary.
let dominates (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat)
  (st:T.state s) (win:T.state s -> GTot bool) (score:I.boundary s -> GTot real) (eps:real) =
  D.supported (J.until mask b k a fuel st) (fun z -> continued b k a win z <=. score (J.erase z) +. eps)

let compare (#s:Type0) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:nat) (st:T.state s) (win:T.state s -> GTot bool) (score:I.boundary s -> GTot real)
  (eps:real{0.0R <=. eps}) :
  Lemma (requires dominates mask b k a fuel st win score eps)
    (ensures Ghost.probability (T.run b k a fuel st) win <=.
      Ghost.expect (I.until mask b k a fuel st.world) score +. eps) =
  let d = J.until mask b k a fuel st in
  J.exact mask b k a fuel st; J.projection mask b k a fuel st;
  calc (<=.) {
    Ghost.probability (T.run b k a fuel st) win;
    == {} Ghost.probability (D.bind d (J.resume b k a)) win;
    == {split b k a win d} Ghost.expect d (continued b k a win);
    <=. {Ghost.plus d (continued b k a win) (fun z -> score (J.erase z)) eps}
      Ghost.expect d (fun z -> score (J.erase z)) +. eps;
    == {mapped d score} Ghost.expect (D.map J.erase d) score +. eps;
    == {} Ghost.expect (I.until mask b k a fuel st.world) score +. eps;
  }

let after_issue (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat)
  (st:T.state E.local) (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel)
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server /\ c.local == ep})
  (blank:E.local) (d:R.draw) (kc ks:A.answer) (miss:A.code)
  (go:G.receipt -> A.answer -> A.answer -> I.boundary E.local -> A.code)
  (step:S.handler TLS.Core.request TLS.Core.response TLS.Components.state) (state:TLS.Components.state)
  (test:S.result (bool & TLS.Components.state) -> Tot real) (h:H.hash) (i j:nat) (eps:real{0.0R <=. eps}) :
  Lemma (requires not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\
    (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
     let out = G.native src fuel ep n cap d in Some? out.issued /\
     (let q = M.issue src fuel ep n cap d in let u = T.driven k st server c n cap work (N.Drive server offered cap) q in
      let value = F.score (F.next client server blank (go out kc ks)) step state test in
      dominates (F.pair client server) b k a remaining u (Hit.hit h (i,j)) value eps)))
    (ensures (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
      let q = M.issue src fuel ep n cap d in let out = G.native src fuel ep n cap d in
      let p = F.hide (F.pair client server) blank in let w = F.shadow client server blank st.world in
      let cont = F.at_receipt client server b k a remaining w (P.cell (p server) c) offered cap work blank miss go in
      U.after b k a remaining h i j server offered cap st c q <=. D.expect (S.run (cont out kc ks) step state) test +. eps)) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let q = M.issue src fuel ep n cap d in let out = G.native src fuel ep n cap d in
  let u = T.driven k st server c n cap work (N.Drive server offered cap) q in
  F.after_issue client server b k a remaining st src fuel ep offered cap c blank d kc ks miss go step state test;
  compare (F.pair client server) b k a remaining u (Hit.hit h (i,j))
    (F.score (F.next client server blank (go out kc ks)) step state test) eps
