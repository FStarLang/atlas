module Atlas.KeySchedule.ActiveAppNominatedPair

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module Nom = Atlas.KeySchedule.ActiveAppNomination
module L = FStar.List.Tot
module NomBool = Atlas.KeySchedule.ActiveFirstReport
open FStar.Real

private let keys (ms:list (N.milestone N.Client)) (ks:N.app_keys) (v:N.agreement) :
  Lemma (requires Cut.accepts ms == Some (ks,Some v)) (ensures ks == v.app) =
  match ms with | [] -> () | N.VerifiedServerFinished _::_ | N.VerifiedOutsideProfile _::_ -> ()

private let accepted (#s:Type0) (i:N.sid) (h:Cut.tick s) (r:Cut.cut s) (v:N.agreement) :
  Lemma (requires Cut.here i h r.prior == Some r /\ r.observed == Some v) (ensures r.keys == v.app) =
  match h with | Cut.Quiet _ -> () | Cut.Ran j c _ _ _ q ->
    match c.side with | N.Server -> () | N.Client ->
    match Cut.accepts q.milestones with | None -> () | Some (ks,_) -> keys q.milestones ks v

// The target is chosen from the terminal history, but freshness is evaluated
// at first verification. The suffix may contain later credential disclosures.
let origin (#s:Type0) (st:T.state s) (i:N.sid) (ks:N.app_keys) :
  Lemma (requires not st.world.bad /\ N.nominated_keys st.world i == Some ks)
    (ensures exists (r:Cut.cut s) (v:N.agreement) future h.
      Cut.first i st.past == Some r /\ st.past == L.append future (h::r.prior) /\
      Cut.first i r.prior == None /\ Cut.here i h r.prior == Some r /\
      r.observed == Some v /\ r.intended == Some v.leaf_point /\ Cut.fresh r /\
      Cut.produced v r.prior /\ v.app == ks) =
  assert (st.world.first_keys i == Cut.key (Cut.first i st.past));
  assert (L.mem i st.world.eligible == Cut.eligible (Cut.first i st.past));
  assert (not (Cut.failed (Cut.first i st.past)));
  let Some r = Cut.first i st.past in let Some v = r.observed in
  Cut.original i st.past r;
  eliminate exists future h. st.past == L.append future (h::r.prior) /\ Cut.first i r.prior == None /\ Cut.here i h r.prior == Some r
  with (accepted i h r v;
    introduce exists (r':Cut.cut s) (v':N.agreement) suffix tick.
      Cut.first i st.past == Some r' /\ st.past == L.append suffix (tick::r'.prior) /\
      Cut.first i r'.prior == None /\ Cut.here i tick r'.prior == Some r' /\
      r'.observed == Some v' /\ r'.intended == Some v'.leaf_point /\ Cut.fresh r' /\
      Cut.produced v' r'.prior /\ v'.app == ks with r v future h and ())

let rec erase (#s:Type0) (d:D.dist (T.state s)) (answer:N.world s -> D.dist bool) :
  Lemma (D.bind (D.map (fun st -> st.T.world) d) answer == D.bind d (fun st -> answer st.world)) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> erase l answer; erase r answer | _ -> ()

let chronology (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (ideal:bool) :
  Lemma (Nom.run b k a ideal == D.bind (T.experiment b k a.act) (fun st -> Nom.terminal a ideal st.world)) =
  erase (T.experiment b k a.act) (Nom.terminal a ideal)

let from_producer (#s:Type0) (st:T.state s) (i:N.sid) : option N.app_keys =
  if st.world.bad then None else match Cut.first i st.past with
  | Some r -> (match r.observed with | Some v ->
    if Cut.fresh r && r.intended = Some v.leaf_point && Cut.produced v r.prior then Some v.app else None
    | None -> None)
  | None -> None

let lookup (#s:Type0) (st:T.state s) (i:N.sid) :
  Lemma (from_producer st i == (if st.world.bad then None else N.nominated_keys st.world i)) =
  if not st.world.bad then (
    assert (st.world.first_keys i == Cut.key (Cut.first i st.past));
    assert (L.mem i st.world.eligible == Cut.eligible (Cut.first i st.past));
    match N.nominated_keys st.world i with | Some ks -> origin st i ks
    | None -> (match Cut.first i st.past with | Some r -> (match r.observed with | None | Some _ -> ()) | None -> ()))

let reveal (#s:Type0) (a:N.adversary) (st:T.state s) =
  D.bind (a.nominate st.world.public_log) (fun i -> match from_producer st i with
    | Some ks -> a.distinguish st.world.public_log i (N.revealed st.world i) (Some ks)
    | None -> D.Return false)

private let at_world (#s:Type0) (a:N.adversary) (st:T.state s) :
  Lemma (D.probability (Nom.terminal a false st.world) NomBool.yes == D.probability (reveal a st) NomBool.yes) =
  let choices = a.nominate st.world.public_log in
  let test i = match from_producer st i with | Some ks -> a.distinguish st.world.public_log i (N.revealed st.world i) (Some ks) | None -> D.Return false in
  if st.world.bad then (
    D.expect_bind choices test (D.indicator NomBool.yes);
    D.expect_ext choices (fun i -> D.probability (test i) NomBool.yes) (fun _ -> 0.0R);
    D.expect_scale choices 0.0R (fun _ -> 1.0R))
  else (
    let one i : Lemma (Nom.selected a false st.world i == test i) =
      lookup st i; match N.nominated_keys st.world i with | Some _ | None -> () in
    FStar.Classical.forall_intro one; D.bind_ext choices (Nom.selected a false st.world) test)

let real (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) :
  Lemma (D.probability (Nom.run b k a false) NomBool.yes ==
    D.probability (D.bind (T.experiment b k a.act) (reveal a)) NomBool.yes) =
  chronology b k a false; let law = T.experiment b k a.act in
  D.expect_bind law (fun st -> Nom.terminal a false st.world) (D.indicator NomBool.yes);
  D.expect_bind law (reveal a) (D.indicator NomBool.yes);
  FStar.Classical.forall_intro (at_world #s a);
  D.expect_ext law (fun st -> D.probability (Nom.terminal a false st.world) NomBool.yes)
    (fun st -> D.probability (reveal a st) NomBool.yes)
