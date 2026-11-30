module Atlas.KeySchedule.ActiveAppChargeBounds

open FStar.Real
module Prior = Atlas.KeySchedule.ActiveSharedPreplay
module D = SSProve.Distribution

let rec charge_nonneg (#a:Type0) (d:D.dist a) (public:a -> nat) (xs:list nat) :
  Lemma (ensures 0.0R <=. Prior.charge d public xs) (decreases xs) =
  match xs as ys returns squash (0.0R <=. Prior.charge d public ys) with
  | [] -> assert (Prior.charge d public [] == 0.0R)
  | x::tl ->
    assert (Prior.charge d public (x::tl) == D.probability d (Prior.point public x) +. Prior.charge d public tl)
      by (FStar.Tactics.trefl ());
    D.probability_bounds d (Prior.point public x); charge_nonneg d public tl
