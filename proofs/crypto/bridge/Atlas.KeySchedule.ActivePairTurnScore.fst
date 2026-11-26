module Atlas.KeySchedule.ActivePairTurnScore

open FStar.Real
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module H = Atlas.KeySchedule.ActiveFinishedInstall
module C = TLS13.Crypto.Spec
module Rx = Atlas.KeySchedule.ActiveReceiveRouter
module A = Atlas.KeySchedule.ActiveReceiveCheck
module W = Atlas.KeySchedule.ActiveWaitingFinished
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Slots = TLS.OutputFunctionality
module Hidden = Atlas.KeySchedule.ActiveHiddenOutput
module B = TLS13.Bytes

let below (#s #db:Type0) (#h:H.handle) (l r:s -> R.program h) (step:R.handler h db) (tag:Mac.word -> Mac.word) =
  forall x st seen. R.run (l x) step st tag seen <=. R.run (r x) step st tag seen

private let rec draws (#s #db:Type0) (#h:H.handle) (d:D.dist s) (l r:s -> R.program h)
  (step:R.handler h db) (tag:Mac.word -> Mac.word) (st:db) (seen:list Mac.word) :
  Lemma (requires below l r step tag)
    (ensures R.run (O.bind (O.sample d) l) step st tag seen <=.
      R.run (O.bind (O.sample d) r) step st tag seen) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice a b | D.Weighted _ a b -> draws a l r step tag st seen; draws b l r step tag st seen

private let output (#s #db:Type0) (#h:H.handle) (q:Hidden.request h) (next:Slots.response q -> s)
  (go:s -> R.program h) (step:R.handler h db) (tag:Mac.word -> Mac.word) (st:db) (seen:list Mac.word) :
  Lemma (R.run (O.Call (R.Output q) (fun x -> go (next x))) step st tag seen == D.expect (step q st)
    (fun z -> match z with | E.Win -> 0.0R | E.Normal (v,u) -> R.run (go (next v)) step u tag seen)) =
  assert (R.run (O.Call (R.Output q) (fun x -> go (next x))) step st tag seen == D.expect (step q st)
    (fun z -> match z with | E.Win -> 0.0R | E.Normal (v,u) -> R.run (go (next v)) step u tag seen)) by (FStar.Tactics.trefl ())

let advance (#s #db:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (op:T.turn h alg s)
  (l r:s -> R.program h) (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (st:db) (seen:list Mac.word) :
  Lemma (requires below l r step (mac fin))
    (ensures R.run (T.advance hash key iv op l) step st (mac fin) seen <=.
      R.run (T.advance hash key iv op r) step st (mac fin) seen) =
  let point x u hist : Lemma (R.run (l x) step u (mac fin) hist <=. R.run (r x) step u (mac fin) hist) = () in
  match op with
  | T.Stop -> ()
  | T.Move x -> point x st seen
  | T.Coin x y -> point x st seen; point y st seen
  | T.OpenRecord o wire next -> point (next (o key iv wire)) st seen
  | T.Seal fmt wire next -> point (next (fmt key iv wire)) st seen
  | T.Draw d -> draws d l r step (mac fin) st seen
  | T.Output q next ->
    let score go (z:E.result (Slots.response q & db)) = match z with | E.Win -> 0.0R
      | E.Normal (v,u) -> R.run (go (next v)) step u (mac fin) seen in
    output q next l step (mac fin) st seen; output q next r step (mac fin) st seen;
    let one z : Lemma (score l z <=. score r z) = match z with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro one;
    D.supported_all (step q st) (fun x -> score l x <=. score r x);
    D.expect_mono (step q st) (score l) (score r);
    let eq go : Lemma (R.run (T.advance hash key iv (T.Output q next) go) step st (mac fin) seen == D.expect (step q st) (score go)) =
      assert (T.advance hash key iv (T.Output q next) go == O.Call (R.Output q) (fun x -> go (next x))) by (FStar.Tactics.trefl ());
      output q next go step (mac fin) st seen;
      D.expect_ext (step q st) (fun z -> match z with | E.Win -> 0.0R | E.Normal (v,u) -> R.run (go (next v)) step u (mac fin) seen) (score go) in
    eq l; eq r
  | T.Send t fmt cap next ->
    T.send_call hash key iv t fmt cap next l; T.send_call hash key iv t fmt cap next r;
    let m = hash t in let v = mac fin m in let raw = fmt key iv v in
    point (next v (B.take (min cap (B.length raw)) raw)) st (m::seen)
  | T.Verify t tag next ->
    let ok = mac fin (hash t) = tag in
    let eq go : Lemma (T.advance hash key iv (T.Verify t tag next) go ==
      O.Call (R.Finished (Atlas.KeySchedule.ActiveFinishedOnline.Verify (hash t) tag)) (fun v -> go (next v))) =
      assert (T.advance hash key iv (T.Verify t tag next) go ==
        O.Call (R.Finished (Atlas.KeySchedule.ActiveFinishedOnline.Verify (hash t) tag)) (fun v -> go (next v))) by (FStar.Tactics.trefl ()) in
    eq l; eq r; point (next ok) st seen
  | T.Drain t m seq buf p next ->
    let d = A.drain p m seq (B.length t) buf in
    Rx.score hash t d (fun v -> l (next v)) step st mac fin seen;
    Rx.score hash t d (fun v -> r (next v)) step st mac fin seen
  | T.Receive t m seq buf p open_ wire next ->
    let d = W.open_input p m seq (B.length t) buf (open_ key iv) wire in
    Rx.score hash t d (fun v -> l (next v)) step st mac fin seen;
    Rx.score hash t d (fun v -> r (next v)) step st mac fin seen

let rec simulation (#s #u #db:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (lift:s -> u) (left:s -> T.turn h alg s)
  (right:u -> T.turn h alg u)
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (n m:nat{n <= m})
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (x:s) (st:db) (seen:list Mac.word) :
  Lemma (requires forall v. right (lift v) == Map.map_turn lift (left v))
    (ensures R.run (T.run left hash key iv n x) step st (mac fin) seen <=.
    R.run (T.run right hash key iv m (lift x)) step st (mac fin) seen) (decreases n) =
  if n = 0 then R.range (T.run right hash key iv m (lift x)) step st (mac fin) seen else (
    let l = T.run left hash key iv (n-1) in let r = T.run right hash key iv (m-1) in
    let one y u history : Lemma (R.run (l y) step u (mac fin) history <=. R.run (r (lift y)) step u (mac fin) history) =
      simulation lift left right hash key iv (n-1) (m-1) step mac fin y u history in
    FStar.Classical.forall_intro_3 one;
    assert (T.run left hash key iv n x == T.advance hash key iv (left x) l) by
      (FStar.Tactics.norm [delta_only [`%T.run]; iota; zeta]; FStar.Tactics.smt ());
    assert (T.run right hash key iv m (lift x) == T.advance hash key iv (right (lift x)) r) by
      (FStar.Tactics.norm [delta_only [`%T.run]; iota; zeta]; FStar.Tactics.smt ());
    assert (right (lift x) == Map.map_turn lift (left x));
    advance hash key iv (left x) l (fun y -> r (lift y)) step mac fin st seen;
    Map.mapped hash key iv lift (left x) r)

let rec monotone (#s #db:Type0) (#h:H.handle) (#alg:C.aead_alg) (choose:s -> T.turn h alg s)
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (n m:nat{n <= m})
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (x:s) (st:db) (seen:list Mac.word) :
  Lemma (ensures R.run (T.run choose hash key iv n x) step st (mac fin) seen <=.
    R.run (T.run choose hash key iv m x) step st (mac fin) seen) (decreases n) =
  if n = 0 then R.range (T.run choose hash key iv m x) step st (mac fin) seen else (
    let l = T.run choose hash key iv (n-1) in let r = T.run choose hash key iv (m-1) in
    FStar.Classical.forall_intro_3 (monotone choose hash key iv (n-1) (m-1) step mac fin);
    assert (T.run choose hash key iv n x == (if n = 0 then O.Ret () else T.advance hash key iv (choose x) (T.run choose hash key iv (n-1))))
      by (FStar.Tactics.trefl ());
    assert (T.run choose hash key iv m x == (if m = 0 then O.Ret () else T.advance hash key iv (choose x) (T.run choose hash key iv (m-1))))
      by (FStar.Tactics.trefl ());
    advance hash key iv (choose x) l r step mac fin st seen)
