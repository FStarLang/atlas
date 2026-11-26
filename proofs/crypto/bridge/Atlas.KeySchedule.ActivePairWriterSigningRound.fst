module Atlas.KeySchedule.ActivePairWriterSigningRound

open FStar.Real
module S = Atlas.KeySchedule.ActivePairWriterSign
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module V = Atlas.KeySchedule.ActivePairWriterState
module W = Atlas.KeySchedule.ActivePairWriterSteps
module Src = Atlas.KeySchedule.ActiveAuthBranches
module I = Atlas.KeySchedule.ActivePairInterleaving
module J = Atlas.KeySchedule.ActivePairJournalCut
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Tail = Atlas.KeySchedule.ActivePairServerTailSchedule
module Out = Atlas.KeySchedule.ActivePairWriterOutputRound
module Sign = Atlas.KeySchedule.ActiveBufferedSigner
module SQ = Atlas.KeySchedule.ActiveServerSignQuantum
module P = Atlas.KeySchedule.ActivePrefix
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes

let committed (b:N.limits) (k:N.kernel E.local) (st:T.state E.local) (server:N.sid)
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server}) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:Sign.result (min offered (B.length c.pending)) cap) =
  T.driven k st server c (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q

let score (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (st:T.state E.local) (server:N.sid)
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server}) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (hash:Hash.hash) (i j:nat) (q:Sign.result (min offered (B.length c.pending)) cap) =
  G.probability (T.run b k a remaining (committed b k st server c offered cap q)) (Hit.hit hash (i,j))

let schedule (#s:Type0) (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local)
  (a:N.strategy) (remaining:nat) (resume:V.progress -> I.boundary E.local -> s) (pc:V.progress) =
  V.scheduled client server blank b k a remaining (resume pc)

private let rec ext (#a:Type0) (d:D.dist a) (f g:a -> GTot real) :
  Lemma (requires forall x. f x == g x) (ensures G.expect d f == G.expect d g) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> ext l f g; ext r f g

let resume (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat)
  (st:T.state E.local{st.world.work_left > 0}) (server:N.sid)
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server}) (offered:nat)
  (cap:nat{cap <= st.world.output_left}) (hash:Hash.hash) (i j:nat)
  (d:N.law (Sign.result (min offered (B.length c.pending)) cap)) :
  Lemma (requires k.drive N.Server c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap
    (min b.per_drive st.world.work_left) == d)
    (ensures G.probability (J.resume b k a (J.DriveAt st server offered cap remaining)) (Hit.hit hash (i,j)) ==
      G.expect d (score b k a remaining st server c offered cap hash i j)) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let act = N.Drive server offered cap in let next = T.drive_result k st server c n cap work act in
  let cont = T.run b k a remaining in let run q = cont (committed b k st server c offered cap q) in
  T.driven_step b k st server offered cap c;
  assert (T.step b k st act == D.bind d next);
  D.bind_assoc d next cont;
  D.bind_ext d (fun q -> D.bind (next q) cont) run;
  assert (J.resume b k a (J.DriveAt st server offered cap remaining) == D.bind d run);
  G.bind d run (G.indicator (Hit.hit hash (i,j)));
  let lhs q = G.expect (run q) (G.indicator (Hit.hit hash (i,j))) in
  let rhs = score b k a remaining st server c offered cap hash i j in
  let one (q:Sign.result n cap) : Lemma (lhs q == rhs q) = () in
  FStar.Classical.forall_intro one;
  ext d lhs rhs;
  assert (G.probability (D.bind d run) (Hit.hit hash (i,j)) == G.expect d lhs)

let compare (#s:Type0) (client server:N.sid{client <> server}) (blank:E.local)
  (i j:nat{i < j}) (hash:Hash.hash) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (st:T.state E.local{Await.waiting client i j st})
  (u:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server /\ E.Server? c.local.pc})
  (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret)
  (w:V.writer{w.phase == V.Sign /\ V.ready w /\ W.aligned src alg kc ks w c.local /\ S.credential src.cred.identity c.local.conn})
  (chain:Atlas.KeySchedule.ServerFlight.chain{match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False})
  (f:V.tools alg{f.signer == src.signer /\ (forall t. f.input t == P.input_spec t)})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat) (resume:V.progress -> I.boundary E.local -> s)
  (test:s -> Tot real) :
  Lemma (requires (forall x. 0.0R <=. test x) /\
    (forall (q:Sign.result (min offered (B.length c.pending)) cap) pc. S.generated src w c.local q pc /\ W.continues src alg kc ks q pc ==>
      D.supported (J.until (Mask.pair client server) b k a remaining (committed b k st server c offered cap q))
        (Await.drive client i j b k a hash (Tail.score client server blank (fun cut -> test (resume pc cut)))) ))
    (ensures (Some? (u.at server) /\ Sign.ready c.local w.ticks src chain /\
      (let n = min offered (B.length c.pending) in let r = SQ.concrete c.local.conn w.ticks n cap in
       let draws = Sign.native c.local w.ticks src chain n cap r f.input (f.policy st.world.rng 32) in
       G.expect draws (score b k a remaining st server c offered cap hash i j) <=.
       D.expect (V.signing b server blank f w u (Some?.v (u.at server)) offered cap
         (schedule client server blank b k a remaining resume)) (fun d -> D.expect d test)))) =
  let n = min offered (B.length c.pending) in
  let one (q:Sign.result n cap) (pc:V.progress) (shadow:N.world E.local) :
    Lemma (S.generated src w c.local q pc /\ W.continues src alg kc ks q pc /\ I.agrees (Mask.pair client server)
      (Mon.erase (committed b k st server c offered cap q).world) shadow ==>
      score b k a remaining st server c offered cap hash i j q <=.
        D.expect (schedule client server blank b k a remaining resume pc shadow) test) =
    if S.generated src w c.local q pc /\ W.continues src alg kc ks q pc /\ I.agrees (Mask.pair client server)
      (Mon.erase (committed b k st server c offered cap q).world) shadow then (
      let obs = Tail.score client server blank (fun cut -> test (resume pc cut)) in
      let positive (v:N.world E.local) : Lemma (0.0R <=. obs (I.Ended v)) =
        assert (0.0R <=. test (resume pc (Tail.visible client server blank (I.Ended v)))) in
      FStar.Classical.forall_intro positive;
      Await.server_drives client server i j hash b k a remaining st c offered cap q obs;
      Out.wait client server blank b k a remaining (committed b k st server c offered cap q).world shadow (resume pc) test) in
  FStar.Classical.forall_intro_3 one;
  S.upper client server b k st u blank c src alg kc ks w chain f offered cap
    (schedule client server blank b k a remaining resume) (fun d -> D.expect d test)
    (score b k a remaining st server c offered cap hash i j)
