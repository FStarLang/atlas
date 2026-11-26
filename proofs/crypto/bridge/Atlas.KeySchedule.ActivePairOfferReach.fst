module Atlas.KeySchedule.ActivePairOfferReach

module J = Atlas.KeySchedule.ActivePairOfferJournal
module T = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActivePairInterleaving
module M = Atlas.KeySchedule.ActivePairStartupCommit
module N = Atlas.KeySchedule.ActiveHandshake
module Gate = Atlas.KeySchedule.ActivePairGate
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Cut = Atlas.KeySchedule.ActiveCut
module P = Atlas.KeySchedule.ActiveTraceProjection
module Pos = Atlas.KeySchedule.ActivePairPositions
module Names = Atlas.KeySchedule.ActiveSessionNames
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--z3rlimit 10"

let rec cuts (#s:Type0) (client:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (ok:T.state s -> prop) (skip fuel:nat) (st:T.state s{ok st}) :
  Lemma (requires forall (u:T.state s) act. ok u ==> D.supported (T.step b k u act) ok)
    (ensures D.supported (J.until client b k a skip fuel st) (fun z -> ok (J.state_at z))) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let g = if skip = 0 then 0 else skip-1 in let pred z = ok (J.state_at z) in
    let next = J.until client b k a g r in let at = J.advance client b k st skip r next in
    let choices = a st.world.public_log in
    assert_norm (J.until client b k a skip fuel st == (if fuel = 0 then D.Return (J.Ended st) else D.bind choices at));
    let one (ch:option N.action) : Lemma (D.supported (at ch) pred) =
      if skip > 0 then match ch with | None -> () | Some act ->
        if I.target (M.mask client) st.world act then (match act with | N.Drive _ _ _ -> () | _ -> false_elim ()) else (
          let d = T.step b k st act in
          let sub (u:T.state s) : Lemma (ok u ==> D.supported (next u) pred) =
            if ok u then cuts client b k a ok g r u in
          FStar.Classical.forall_intro sub;
          eliminate forall (u:T.state s) act. ok u ==> D.supported (T.step b k u act) ok with st act;
          D.supported_mono d ok (fun u -> D.supported (next u) pred); D.supported_bind d next pred;
          match act with | N.Drive _ _ _ | _ -> ()) in
    FStar.Classical.forall_intro one; D.supported_all choices (fun ch -> D.supported (at ch) pred);
    D.supported_bind choices at pred)

let born (client:N.sid) (i:nat) (st:T.state E.local) =
  i < L.length st.past /\ (match Pos.at i (P.trace E.project st.past) with
    | Some (Cut.Ran sid _ _ _ _ _) -> sid == client | _ -> False)

let sound (client:N.sid) (i:nat) (k:N.kernel E.local) (st:T.state E.local) =
  born client i st /\ T.invariant k st /\ Names.tracks k st.world

private let rec names (k:N.kernel E.local) (d:D.dist (T.state E.local)) :
  Lemma (requires D.supported (D.map (fun (u:T.state E.local) -> u.world) d) (Names.tracks k))
    (ensures D.supported d (fun u -> Names.tracks k u.world)) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> names k l; names k r | _ -> ()

let step (client:N.sid) (i:nat) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local{sound client i k st}) (act:N.action) :
  Lemma (D.supported (T.step b k st act) (sound client i k)) =
  let d = T.step b k st act in Gate.suffix_step b k st act;
  let sub (u:T.state E.local) : Lemma (Gate.extends st.past u ==> born client i u) =
    if Gate.extends st.past u then eliminate exists later. u.past == L.append later st.past with (
      FStar.List.Tot.Properties.map_append (P.tick E.project) later st.past;
      FStar.List.Tot.Properties.append_length later st.past;
      P.logs E.project st.past; Gate.fixed (P.trace E.project later) (P.trace E.project st.past) i) in
  FStar.Classical.forall_intro sub; D.supported_mono d (Gate.extends st.past) (born client i);
  Names.step b k st.world act; names k d;
  D.supported_mono d (fun u -> T.invariant k st ==> T.invariant k u) (T.invariant k);
  D.supported_conj d (T.invariant k) (fun u -> Names.tracks k u.world);
  D.supported_conj d (born client i) (fun u -> T.invariant k u /\ Names.tracks k u.world);
  D.supported_mono d (fun u -> born client i u /\ (T.invariant k u /\ Names.tracks k u.world)) (sound client i k)

let reachable (client:N.sid) (i:nat) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (skip fuel:nat) (st:T.state E.local{sound client i k st}) :
  Lemma (D.supported (J.until client b k a skip fuel st) (fun z -> sound client i k (J.state_at z))) =
  introduce forall (u:T.state E.local) act. sound client i k u ==> D.supported (T.step b k u act) (sound client i k)
    with (if sound client i k u then step client i b k u act);
  cuts client b k a (sound client i k) skip fuel st
