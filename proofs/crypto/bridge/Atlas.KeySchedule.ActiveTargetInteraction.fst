module Atlas.KeySchedule.ActiveTargetInteraction

open FStar.Real
module A = Atlas.KeySchedule.ActiveReceiveCheck
module W = Atlas.KeySchedule.ActiveWaitingFinished
module G = Atlas.KeySchedule.ActiveFragment
module CI = Atlas.KeySchedule.ClientInput
module Rd = Atlas.KeySchedule.ActiveClientRecord
module Sibling = Atlas.KeySchedule.ActiveSiblingRecords
module Writer = Atlas.KeySchedule.ActiveTrafficWriter
module Mixed = Atlas.KeySchedule.ActiveMixedFinishedStep
module Online = Atlas.KeySchedule.ActiveFinishedOnline
module Rx = Atlas.KeySchedule.ActiveReceiveRouter
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Hidden = Atlas.KeySchedule.ActiveHiddenOutput
module F = TLS.OutputFunctionality
module I = Atlas.KeySchedule.ActiveFinishedInstall
module MAC = Atlas.KeySchedule.ActiveFinished
module H = Atlas.KeySchedule.ActiveCollisionReport
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module L = FStar.List.Tot

noeq type turn (h:I.handle) (alg:C.aead_alg) (s:Type0) =
  | Stop : turn h alg s
  | Move : s -> turn h alg s
  | Coin : s -> s -> turn h alg s
  | Draw : D.dist s -> turn h alg s
  | Seal : Sibling.operation alg B.bytes -> TLS.Types.bytes -> (B.bytes -> s) -> turn h alg s
  | OpenRecord : Sibling.operation alg (option Rd.opened) -> TLS.Types.bytes -> (option Rd.opened -> s) -> turn h alg s
  | Output : q:Hidden.request h -> (F.response q -> s) -> turn h alg s
  | Send : H.input -> Writer.format alg -> nat -> (MAC.word -> B.bytes -> s) -> turn h alg s
  | Receive : H.input -> m:CI.metadata{m.control == W.waiting} -> nat -> G.buffer -> G.parser ->
      Sibling.operation alg (option Rd.opened) -> TLS.Types.bytes -> (W.reply -> s) -> turn h alg s
  | Drain : H.input -> CI.metadata -> nat -> G.buffer -> G.parser -> (G.attempt -> s) -> turn h alg s
  | Verify : H.input -> MAC.word -> (bool -> s) -> turn h alg s

// The continuation gets the produced tag even when the transport writes no
// bytes. Only its capped prefix belongs on the adversary's network.
let advance (#h:I.handle) (#alg:C.aead_alg) (#s:Type0) (hash:H.hash) (k:C.aead_key alg) (iv:C.aead_nonce)
  (op:turn h alg s) (go:s -> R.program h) : R.program h =
  match op with
  | Stop -> O.Ret ()
  | Move s' -> go s'
  | Coin l r -> O.Flip (go l) (go r)
  | Draw d -> O.bind (O.sample d) go
  | Seal op fragment next -> go (next (op k iv fragment))
  | OpenRecord op wire next -> go (next (op k iv wire))
  | Output q next -> O.Call (R.Output q) (fun v -> go (next v))
  | Send t fmt cap next -> Mixed.write hash t fmt cap (fun tag wire -> go (next tag wire)) k iv
  | Receive t m seq b p op wire next -> Rx.issue hash t
      (W.open_input p m seq (B.length t) b (op k iv) wire) (fun r -> go (next r))
  | Drain t m seq b p next -> Rx.issue hash t (A.drain p m seq (B.length t) b) (fun r -> go (next r))
  | Verify t tag next -> Mixed.check hash t tag (fun ok -> go (next ok))

let rec run (#h:I.handle) (#alg:C.aead_alg) (#s:Type0) (choose:s -> turn h alg s)
  (hash:H.hash) (k:C.aead_key alg) (iv:C.aead_nonce) (fuel:nat) (st:s)
  : Tot (R.program h) (decreases fuel) =
  if fuel = 0 then O.Ret () else advance hash k iv (choose st) (run choose hash k iv (fuel-1))

let send_call (#h:I.handle) (#alg:C.aead_alg) (#s:Type0) (hash:H.hash) (k:C.aead_key alg) (iv:C.aead_nonce)
  (t:H.input) (fmt:Writer.format alg) (cap:nat) (next:MAC.word -> B.bytes -> s) (go:s -> R.program h) :
  Lemma (advance hash k iv (Send t fmt cap next) go == O.Call (R.Finished (Online.Produce (hash t))) (fun v ->
    let raw = fmt k iv v in go (next v (B.take (min cap (B.length raw)) raw)))) =
  assert (advance hash k iv (Send t fmt cap next) go == O.Call (R.Finished (Online.Produce (hash t))) (fun v ->
    let raw = fmt k iv v in go (next v (B.take (min cap (B.length raw)) raw)))) by (FStar.Tactics.trefl ())

let checked_call (#h:I.handle) (hash:H.hash) (t:H.input) (tag:MAC.word)
  (reply:bool -> W.reply) (next:W.reply -> R.program h) :
  Lemma (Rx.issue hash t (A.Check tag reply) next ==
    O.Call (R.Finished (Online.Verify (hash t) tag)) (fun ok -> next (reply ok))) =
  assert (Rx.issue hash t (A.Check tag reply) next ==
    O.Call (R.Finished (Online.Verify (hash t) tag)) (fun ok -> next (reply ok))) by (FStar.Tactics.trefl ())

private let rec draw_bound (#h:I.handle) (#s:Type0) (d:D.dist s) (go:s -> R.program h) (q:nat) :
  Lemma (requires forall v. R.cost (go v) q)
    (ensures R.cost (O.bind (O.sample d) go) q) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> draw_bound l go q; draw_bound r go q

private let advance_bound (#h:I.handle) (#alg:C.aead_alg) (#s:Type0) (hash:H.hash) (k:C.aead_key alg) (iv:C.aead_nonce)
  (op:turn h alg s) (go:s -> R.program h) (q:nat) : Lemma (requires forall s'. R.cost (go s') q)
    (ensures R.cost (advance hash k iv op go) (q+1)) =
  match op with
  | Send t fmt cap next ->
    Mixed.write_cost hash t fmt cap q (fun tag wire -> go (next tag wire)) k iv
  | Receive t m seq b p op wire next ->
    Rx.issue_bound hash t (W.open_input p m seq (B.length t) b (op k iv) wire) q (fun r -> go (next r))
  | Drain t m seq b p next -> Rx.issue_bound hash t (A.drain p m seq (B.length t) b) q (fun r -> go (next r))
  | Verify t tag next -> Mixed.check_cost hash t tag q (fun ok -> go (next ok))
  | Move s' -> Rx.weaken (go s') q (q+1)
  | Coin l r -> Rx.weaken (go l) q (q+1); Rx.weaken (go r) q (q+1)
  | Draw d -> draw_bound d go q; Rx.weaken (O.bind (O.sample d) go) q (q+1)
  | Seal op fragment next -> Rx.weaken (go (next (op k iv fragment))) q (q+1)
  | OpenRecord op wire next -> Rx.weaken (go (next (op k iv wire))) q (q+1)
  | Output q' next -> FStar.Classical.forall_intro (fun v -> Rx.weaken (go (next v)) q (q+1))
  | Stop -> ()

let rec bounded (#h:I.handle) (#alg:C.aead_alg) (#s:Type0) (choose:s -> turn h alg s)
  (hash:H.hash) (k:C.aead_key alg) (iv:C.aead_nonce) (fuel:nat) (st:s)
  : Lemma (R.cost (run choose hash k iv fuel st) fuel) (decreases fuel) =
  if fuel > 0 then (
    let go = run choose hash k iv (fuel-1) in
    assert (run choose hash k iv fuel st == advance hash k iv (choose st) go) by
      (FStar.Tactics.norm [delta_only [`%run]; iota; zeta]; FStar.Tactics.smt ());
    FStar.Classical.forall_intro (bounded choose hash k iv (fuel-1));
    advance_bound hash k iv (choose st) go (fuel-1))

let suffix (#h:I.handle) (#alg:C.aead_alg) (#s:Type0) (choose:s -> turn h alg s)
  (hash:H.hash) (fuel:nat) (st:s)
  : Tot (p:(C.aead_key alg -> C.aead_nonce -> R.program h){forall k iv.
      p k iv == run choose hash k iv fuel st /\ R.cost (p k iv) fuel}) =
  let p k iv = run choose hash k iv fuel st in
  FStar.Classical.forall_intro (fun k -> FStar.Classical.forall_intro (fun iv -> bounded choose hash k iv fuel st));
  p

