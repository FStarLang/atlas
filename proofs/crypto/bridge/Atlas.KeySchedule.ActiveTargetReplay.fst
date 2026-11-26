module Atlas.KeySchedule.ActiveTargetReplay

open FStar.Real
module R = Atlas.KeySchedule.ActiveFinishedRouter
module I = Atlas.KeySchedule.ActiveFinishedInstall
module Online = Atlas.KeySchedule.ActiveFinishedOnline
module F = TLS.OutputFunctionality
module Mac = Atlas.KeySchedule.ActiveFinished
module Cut = Atlas.KeySchedule.ActiveFirstIssuance
module Idx = Atlas.KeySchedule.ActiveIssuanceIndex
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module L = FStar.List.Tot

private let call (q:F.request) (k:F.response q -> Cut.program bool) : Cut.program bool = O.Call q k

// Ordinary output-game interpreter. The seen-list belongs to the experiment,
// not to the adaptive controller. No Finished oracle exists on this side.
let rec replay (#h:I.handle) (p:R.program h) (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  : Tot (Cut.program bool) (decreases p) =
  match p with
  | O.Ret _ -> O.Ret false
  | O.Fail -> O.Fail
  | O.Flip l r -> O.Flip (replay l tag seen) (replay r tag seen)
  | O.Choose w l r -> O.Choose w (replay l tag seen) (replay r tag seen)
  | O.Call (R.Output q) k -> call q (fun v -> replay (k v) tag seen)
  | O.Call (R.Finished (Online.Produce m)) k -> replay (k (tag m)) tag (m::seen)
  | O.Call (R.Finished (Online.Verify m v)) k ->
    if tag m = v && not (L.mem m seen) then O.Ret true else replay (k (tag m = v)) tag seen

let event (v:E.result (bool & F.state)) : bool = match v with | E.Normal vs -> fst vs | E.Win -> false

let output_cost (#h:I.handle) (q:Atlas.KeySchedule.ActiveHiddenOutput.request h)
  (k:F.response q -> R.program h) (tag:Mac.word -> Mac.word) (seen:list Mac.word) (n:nat) :
  Lemma (requires forall v. SSProve.QueryBound.bounded (replay (k v) tag seen) n)
    (ensures SSProve.QueryBound.bounded (replay (O.Call (R.Output q) k) tag seen) (n+1)) =
  assert (replay #h (O.Call (R.Output #h q) k) tag seen == call q (fun v -> replay #h (k v) tag seen))
    by (FStar.Tactics.trefl ())

let rec exact (#h:I.handle) (p:R.program h) (tag:Mac.word -> Mac.word) (seen:list Mac.word) (st:F.state)
  : Lemma (D.probability (E.run (replay p tag seen) F.step st) event == R.run p F.step st tag seen) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> exact l tag seen st; exact r tag seen st
  | O.Call (R.Finished (Online.Produce m)) k -> exact (k (tag m)) tag (m::seen) st
  | O.Call (R.Finished (Online.Verify m v)) k ->
    if not (tag m = v && not (L.mem m seen)) then exact (k (tag m = v)) tag seen st
  | O.Call (R.Output q) k ->
    let next (v:F.response q) = replay (k v) tag seen in
    assert (replay #h (O.Call #(R.request h) #(R.response #h) #unit (R.Output #h q) k) tag seen ==
      call q (fun v -> replay #h (k v) tag seen))
      by (FStar.Tactics.trefl ());
    assert (replay #h p tag seen == call q next);
    Idx.call q next st (D.indicator event) (call q next);
    let rhs (v:E.result (F.response q & F.state)) = match v with
      | E.Normal rs -> R.run (k (fst rs)) F.step (snd rs) tag seen | E.Win -> 0.0R in
    assert (R.run (O.Call (R.Output q) k) F.step st tag seen == D.expect (F.step q st)
      (fun z -> match z with | E.Win -> 0.0R | E.Normal (v,s) -> R.run (k v) F.step s tag seen))
      by (FStar.Tactics.trefl ());
    let law (v:E.result (F.response q & F.state)) : Lemma (Idx.observe_call q next (D.indicator event) v == rhs v) =
      match v with | E.Win -> () | E.Normal (r,s) -> exact (k r) tag seen s in
    FStar.Classical.forall_intro law;
    D.expect_ext (F.step q st) (Idx.observe_call q next (D.indicator event)) rhs;
    D.expect_ext (F.step q st) rhs
      (fun z -> match z with | E.Win -> 0.0R | E.Normal (v,s) -> R.run (k v) F.step s tag seen)

module RI = Atlas.KeySchedule.ActiveRoutedInstall
module T = Atlas.KeySchedule.ActiveTrafficFinished
module X = Atlas.KeySchedule.Encoding
module Loss = Atlas.KeySchedule.ActiveInstallLoss
module K = TLS.Store
module C = TLS13.Crypto.Spec

let use (#h:I.handle) (#alg:C.aead_alg) (p:RI.suffix h alg) (x:T.expand alg) (mac:Mac.mac)
  (r:F.response (F.Read h)) : Cut.program bool =
  let k,hon = r in
  if hon && k.algorithm = Some TLS.Types.SHA256 && L.length k.value = 256 then
    let sht = X.decode k.value in
    replay (p (x sht T.RecordKey) (x sht T.RecordIV)) (mac (x sht T.Finished)) []
  else O.Ret false

let read_after (#h:I.handle) (#alg:C.aead_alg) (p:RI.suffix h alg) (x:T.expand alg) (mac:Mac.mac)
  (_:unit) : Cut.program bool = call (F.Read h) (use p x mac)

let trial (#h:I.handle) (#alg:C.aead_alg) (p:RI.suffix h alg) (x:T.expand alg) (mac:Mac.mac) : Cut.program bool =
  call (F.Fresh h) (read_after p x mac)

let trial_cost (#h:I.handle) (#alg:C.aead_alg) (p:RI.suffix h alg) (x:T.expand alg) (mac:Mac.mac) (n:nat) :
  Lemma (requires forall r. SSProve.QueryBound.bounded (use p x mac r) n)
    (ensures SSProve.QueryBound.bounded (trial p x mac) (n+2)) = ()

let trial_exact (#h:I.handle) (#alg:C.aead_alg) (p:RI.suffix h alg) (x:T.expand alg) (mac:Mac.mac)
  (st:F.state) : Lemma (D.probability (E.run (trial p x mac) F.step st) event == RI.trial p x mac st) =
  let read = F.Read h in let fresh = F.Fresh h in let k = use p x mac in let obs = D.indicator event in
  let next = read_after p x mac in
  let at (s:F.state) : Lemma (D.expect (E.run (next ()) F.step s) obs == RI.observed p x mac s) =
    Idx.call read k s obs (next ());
    let d = K.get h (s TLS.Types.SHT) in
    let wrap (r:K.tagged & bool) : E.result (F.response read & F.state) = E.Normal (r,s) in
    let right = I.read_score (RI.local p x mac s) in let left = Idx.observe_call read k obs in
    let common r = right (wrap r) in
    let law (r:K.tagged & bool) : Lemma (left (wrap r) == common r) =
      let stored,hon = r in
      if hon && stored.algorithm = Some TLS.Types.SHA256 && L.length stored.value = 256 then
        let sht = X.decode stored.value in exact (p (x sht T.RecordKey) (x sht T.RecordIV)) (mac (x sht T.Finished)) [] s in
    FStar.Classical.forall_intro law;
    D.expect_map_as d wrap left common;
    D.expect_map_as d wrap right common in
  assert (trial p x mac == call fresh next);
  Idx.call fresh next st obs (call fresh next);
  let law (v:E.result (unit & F.state)) : Lemma (
    Idx.observe_call fresh next obs v == Loss.observe (RI.observed p x mac) v) =
    match v with | E.Win -> () | E.Normal (_,s) -> at s in
  FStar.Classical.forall_intro law;
  D.expect_ext (F.step fresh st) (Idx.observe_call fresh next obs) (Loss.observe (RI.observed p x mac))
