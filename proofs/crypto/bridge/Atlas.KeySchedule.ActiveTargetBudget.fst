module Atlas.KeySchedule.ActiveTargetBudget

module O = SSProve.Oracle
module Q = SSProve.QueryBound
module F = TLS.OutputFunctionality
module I = Atlas.KeySchedule.ActiveFinishedInstall
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Mac = Atlas.KeySchedule.ActiveFinished
module T = Atlas.KeySchedule.ActiveTrafficFinished
module H = Atlas.KeySchedule.ActiveCollisionReport
module C = TLS13.Crypto.Spec
module TI = Atlas.KeySchedule.ActiveTargetInteraction
module Game = Atlas.KeySchedule.ActiveTargetReplay
module A = Atlas.KeySchedule.ActiveReceiveCheck
module W = Atlas.KeySchedule.ActiveWaitingFinished
module Online = Atlas.KeySchedule.ActiveFinishedOnline
module B = TLS13.Bytes
module X = Atlas.KeySchedule.Encoding
module D = SSProve.Distribution

private let rec draw (#h:I.handle) (#s:Type0) (d:D.dist s) (go:s -> R.program h) (tag:Mac.word -> Mac.word)
  (seen:list Mac.word) (n:nat) : Lemma (requires forall v. Q.bounded (Game.replay (go v) tag seen) n)
    (ensures Q.bounded (Game.replay (O.bind (O.sample d) go) tag seen) n) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> draw l go tag seen n; draw r go tag seen n

private let step (#h:I.handle) (#alg:C.aead_alg) (#s:Type0) (hash:H.hash) (k:C.aead_key alg) (iv:C.aead_nonce)
  (op:TI.turn h alg s) (go:s -> R.program h) (n:nat) (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  : Lemma (requires forall s' seen'. Q.bounded (Game.replay (go s') tag seen') n)
    (ensures Q.bounded (Game.replay (TI.advance hash k iv op go) tag seen) (n+1)) =
  let more s' seen' : Lemma (Q.bounded (Game.replay (go s') tag seen') (n+1)) =
    Q.monotone (Game.replay (go s') tag seen') n (n+1) in
  match op with
  | TI.Stop -> ()
  | TI.Move s' -> more s' seen
  | TI.Coin l r -> more l seen; more r seen
  | TI.Draw d -> FStar.Classical.forall_intro (fun v -> more v seen); draw d go tag seen (n+1)
  | TI.Seal op fragment next -> more (next (op k iv fragment)) seen
  | TI.OpenRecord op wire next -> more (next (op k iv wire)) seen
  | TI.Output q next -> Game.output_cost q (fun v -> go (next v)) tag seen n
  | TI.Send t fmt cap next ->
    TI.send_call hash k iv t fmt cap next go;
    let v = tag (hash t) in let raw = fmt k iv v in
    more (next v (B.take (min cap (B.length raw)) raw)) (hash t::seen)
  | TI.Receive t m seq b p opener wire next ->
    let d = W.open_input p m seq (B.length t) b (opener k iv) wire in
    (match d with | A.Done v -> more (next v) seen
     | A.Check v reply -> more (next (reply (tag (hash t) = v))) seen)
  | TI.Drain t m seq b p next ->
    (match A.drain p m seq (B.length t) b with | A.Done v -> more (next v) seen
     | A.Check v reply -> more (next (reply (tag (hash t) = v))) seen)
  | TI.Verify t v next -> more (next (tag (hash t) = v)) seen

let rec suffix (#h:I.handle) (#alg:C.aead_alg) (#s:Type0) (choose:s -> TI.turn h alg s)
  (hash:H.hash) (k:C.aead_key alg) (iv:C.aead_nonce) (fuel:nat) (st:s) (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  : Lemma (Q.bounded (Game.replay (TI.run choose hash k iv fuel st) tag seen) fuel) (decreases fuel) =
  if fuel > 0 then (
    let go = TI.run choose hash k iv (fuel-1) in
    assert (TI.run choose hash k iv fuel st == TI.advance hash k iv (choose st) go) by
      (FStar.Tactics.norm [delta_only [`%TI.run]; iota; zeta]; FStar.Tactics.smt ());
    FStar.Classical.forall_intro (fun s' -> FStar.Classical.forall_intro
      (fun seen' -> suffix choose hash k iv (fuel-1) s' tag seen'));
    step hash k iv (choose st) go (fuel-1) tag seen)

let trial (#h:I.handle) (#alg:C.aead_alg) (#s:Type0) (choose:s -> TI.turn h alg s)
  (hash:H.hash) (fuel:nat) (#calls:nat{calls == fuel+2}) (st:s) (x:T.expand alg) (mac:Mac.mac)
  : Lemma (Q.bounded (Game.trial (TI.suffix choose hash fuel st) x mac) calls) =
  let p = TI.suffix choose hash fuel st in
  let one (r:F.response (F.Read h)) : Lemma (Q.bounded (Game.use p x mac r) fuel) =
    let stored,hon = r in
    if hon && stored.algorithm = Some TLS.Types.SHA256 && FStar.List.Tot.length stored.value = 256 then
      let v = X.decode stored.value in suffix choose hash (x v T.RecordKey) (x v T.RecordIV) fuel st (mac (x v T.Finished)) [] in
  FStar.Classical.forall_intro one; Game.trial_cost p x mac fuel
