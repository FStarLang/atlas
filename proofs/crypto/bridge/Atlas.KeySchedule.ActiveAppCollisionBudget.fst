module Atlas.KeySchedule.ActiveAppCollisionBudget

open FStar.Real
module F = TLS.OutputFunctionality
module L = TLS.Log
module S = TLS.Secrets
module D = SSProve.Distribution
module W = SSProve.Word
module Swap = Atlas.KeySchedule.EntropyFactor
module Loss = Atlas.KeySchedule.ActiveInstallLoss

let hit (n:TLS.Dependencies.output_name) (st:F.state) (key:S.secret) =
  Some? (L.find_collision key false (st n).log.entries)

let direction (n:TLS.Dependencies.output_name) (st:F.state) =
  of_int (FStar.List.Tot.length (st n).log.entries) *. W.point_mass 256

let fixed (n:TLS.Dependencies.output_name) (st:F.state) :
  Lemma (D.probability (S.uniform 256) (hit n st) <=. direction n st) =
  Loss.membership_bound (st n).log.entries 256;
  D.expect_ext (S.uniform 256) (D.indicator (hit n st)) (D.indicator (fun v -> Some? (L.find_collision v false (st n).log.entries)))

let event (n:TLS.Dependencies.output_name) (key:S.secret) (st:F.state) = D.indicator (hit n st) key
let risk (n:TLS.Dependencies.output_name) (path:D.dist F.state) (key:S.secret) = D.expect path (event n key)

// The reference path is sampled without either hidden value. Its
// subdistribution includes only live leaves: shared aborts cost nothing.
let adaptive (n:TLS.Dependencies.output_name) (path:D.dist F.state) :
  Lemma (D.expect (S.uniform 256) (risk n path) <=. D.expect path (direction n)) =
  let d = S.uniform 256 in
  Swap.exchange d path (event n);
  D.expect_ext d (risk n path) (fun k -> D.expect path (event n k));
  let leaf st = D.expect d (fun k -> event n k st) in
  let each st : Lemma (leaf st <=. direction n st) =
    fixed n st; D.expect_ext d (fun k -> event n k st) (D.indicator (hit n st)) in
  FStar.Classical.forall_intro each; D.supported_all path (fun st -> leaf st <=. direction n st);
  D.expect_mono path leaf (direction n);
  D.expect_ext path (fun st -> D.expect d (fun k -> event n k st)) leaf
