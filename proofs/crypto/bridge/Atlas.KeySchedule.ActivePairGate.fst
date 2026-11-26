module Atlas.KeySchedule.ActivePairGate

module Pos = Atlas.KeySchedule.ActivePairPositions
module Auth = Atlas.KeySchedule.ActivePairAuthentication
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module P = Atlas.KeySchedule.ActiveTraceProjection
module G = Atlas.KeySchedule.ActiveCutGuess
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module D = SSProve.Distribution
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module FC = Atlas.KeySchedule.ActiveFinishedCut

let rec fixed (#s:Type0) (future past:list (Cut.tick s)) (i:nat{i < L.length past}) :
  Lemma (Pos.at i (L.append future past) == Pos.at i past) (decreases future) =
  match future with | [] -> () | _::rest -> LP.append_length rest past; fixed rest past i

let ticket_eq (a b:list FC.tick) (i:nat) : Lemma (requires Pos.at i a == Pos.at i b)
  (ensures Pos.ticket i a == Pos.ticket i b) =
  match Pos.at i a with | Some (Cut.Ran j _ _ _ _ _) -> assert (Pos.start j i a == Pos.start j i b) | _ -> ()

let extends (#s:Type0) (past:list (Cut.tick s)) (out:T.state s) =
  exists future. out.past == L.append future past

let link (#s:Type0) (past:list (Cut.tick s)) (mid out:T.state s) :
  Lemma (requires extends past mid /\ extends mid.past out) (ensures extends past out) =
  eliminate exists pre. mid.past == L.append pre past with (
    eliminate exists post. out.past == L.append post mid.past with (
      LP.append_assoc post pre past; introduce exists xs. out.past == L.append xs past with (L.append post pre) and ()))

let suffix_step (#s:Type0) (b:N.limits) (k:N.kernel s) (st:T.state s) (act:N.action) :
  Lemma (D.supported (T.step b k st act) (extends st.past)) =
      let d = T.step b k st act in
      (if not (T.enabled b st.world act) then (
        let t = Cut.Quiet (T.disclosure k act) in
        let keep (u:T.state s) : Lemma (u.past == t::st.past ==> extends st.past u) =
          if u.past == t::st.past then introduce exists xs. u.past == L.append xs st.past with [t] and () in
        FStar.Classical.forall_intro keep;
        D.supported_mono d (fun u -> u.past == t::st.past) (extends st.past))
       else match act with | N.Drive i offered cap ->
        let Some c = st.world.at i in let n = min offered (TLS13.Bytes.length c.pending) in let work = min b.per_drive st.world.work_left in
        T.driven_step b k st i offered cap c;
        let law = k.drive c.side c.local st.world.rng (TLS13.Bytes.take n c.pending) cap work in
        let finish = T.drive_result k st i c n cap work act in
        let each q : Lemma (D.supported (finish q) (extends st.past)) =
          let u = T.driven k st i c n cap work act q in
          introduce exists xs. u.past == L.append xs st.past with [Cut.Ran i c (TLS13.Bytes.take n c.pending) cap work q] and () in
        FStar.Classical.forall_intro each;
        D.supported_all law (fun q -> D.supported (finish q) (extends st.past)); D.supported_bind law finish (extends st.past)
       | _ -> false_elim ())

let rec suffix (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (st:T.state s) :
  Lemma (D.supported (T.run b k a fuel st) (extends st.past)) (decreases fuel) =
  introduce exists xs. st.past == L.append xs st.past with [] and ();
  if fuel > 0 then (
    let next = T.run b k a (fuel-1) in let follow = T.follow b k st next in
    let one (choice:option N.action) : Lemma (D.supported (follow choice) (extends st.past)) =
      match choice with | None -> () | Some act ->
      let d = T.step b k st act in suffix_step b k st act;
      let sub (u:T.state s) : Lemma (extends st.past u ==> D.supported (next u) (extends st.past)) =
        if extends st.past u then (
          suffix b k a (fuel-1) u;
          let each (v:T.state s) : Lemma (extends u.past v ==> extends st.past v) =
            if extends u.past v then link st.past u v in
          FStar.Classical.forall_intro each;
          D.supported_mono (next u) (extends u.past) (extends st.past)) in
      FStar.Classical.forall_intro sub;
      D.supported_mono d (extends st.past) (fun u -> D.supported (next u) (extends st.past));
      D.supported_bind d next (extends st.past) in
    FStar.Classical.forall_intro one;
    let choices = a st.world.public_log in
    D.supported_all choices (fun ch -> D.supported (follow ch) (extends st.past));
    D.supported_bind choices follow (extends st.past); T.unfold_run b k a fuel st)

let eligible (g:nat & nat) (st:T.state E.local) (choice:option N.action) : GTot bool =
  let i,j = g in
  match choice with | Some (N.Drive sid _ cap) ->
    (match st.world.at sid with | Some c -> c.live && cap <= st.world.output_left && st.world.work_left > 0 &&
      Pos.gate (Pos.ticket i (P.trace E.project st.past)) c.side c.local.conn | _ -> false)
  | _ -> false

private let projected (#s #u:Type0) (p:s -> u) (future past:list (Cut.tick s)) : Lemma
  (P.trace p (L.append future past) == L.append (P.trace p future) (P.trace p past)) =
  LP.map_append (P.tick p) future past

// An action before the accepting report has the same chronological index
// in the real run and in the report's projected strict past.
let report_tick (sid:N.sid) (out:T.state E.local) (raw:Cut.cut E.local)
  (old:list (Cut.tick E.local)) (t:Cut.tick E.local) (future:list (Cut.tick E.local)) :
  Lemma (requires Cut.first sid out.past == Some raw /\ out.past == L.append future (t::old) /\ L.length old < L.length raw.prior)
    (ensures Pos.at (L.length old) (P.trace E.project raw.prior) == Some (P.tick E.project t)) =
  let i = L.length old in let proj = P.trace E.project in P.logs E.project old; P.logs E.project raw.prior;
  Cut.original sid out.past raw;
  eliminate exists post acc. out.past == L.append post (acc::raw.prior) /\ Cut.first sid raw.prior == None /\
    Cut.here sid acc raw.prior == Some raw with (
      projected E.project post (acc::raw.prior); projected E.project future (t::old);
      assert (proj (t::old) == P.tick E.project t::proj old);
      assert (proj (acc::raw.prior) == P.tick E.project acc::proj raw.prior);
      fixed (proj post) (proj (acc::raw.prior)) i; fixed [P.tick E.project acc] (proj raw.prior) i;
      fixed (proj future) (proj (t::old)) i)

private let necessary (h:Hash.hash) (i j:nat{i < j}) (out:T.state E.local{Auth.hit h (i,j) out})
  (old:list (Cut.tick E.local){L.length old == j}) (t:Cut.tick E.local) (future:list (Cut.tick E.local)) :
  Lemma (requires out.past == L.append future (t::old))
    (ensures (match t with | Cut.Quiet _ -> False | Cut.Ran _ c _ _ _ _ ->
      Pos.gate (Pos.ticket i (P.trace E.project old)) c.side c.local.conn /\
      Some? (Atlas.KeySchedule.ActiveHelloReceipt.emitted (P.tick E.project t)))) =
  let Some (_,sid) = G.first_bad out.past in let Some raw = Cut.first sid out.past in
  let r = P.cut E.project raw in
  assert (Pos.guard r sid i j);
  (match Pos.at j r.prior with | None | Some (Cut.Quiet _) -> false_elim () | Some (Cut.Ran _ _ _ _ _ _) -> ());
  assert (Some? (Pos.at j r.prior));
  Pos.within j r.prior; assert (i < L.length r.prior /\ j < L.length r.prior); P.logs E.project old;
  Cut.original sid out.past raw;
  eliminate exists post acc. out.past == L.append post (acc::raw.prior) /\ Cut.first sid raw.prior == None /\
    Cut.here sid acc raw.prior == Some raw with (
      projected E.project post (acc::raw.prior); projected E.project future (t::old);
      assert (P.trace E.project (acc::raw.prior) == P.tick E.project acc::r.prior);
      assert (P.trace E.project (t::old) == P.tick E.project t::P.trace E.project old);
      assert (P.trace E.project out.past == L.append (P.trace E.project post) (P.trace E.project (acc::raw.prior)));
      assert (P.trace E.project out.past == L.append (P.trace E.project future) (P.trace E.project (t::old)));
      fixed ((P.trace E.project post)) (P.trace E.project (acc::raw.prior)) i;
      fixed ((P.trace E.project post)) (P.trace E.project (acc::raw.prior)) j;
      fixed (P.trace E.project future) (P.trace E.project (t::old)) i;
      fixed (P.trace E.project future) (P.trace E.project (t::old)) j;
      fixed [P.tick E.project acc] r.prior i; fixed [P.tick E.project acc] r.prior j;
      assert (Pos.at i (P.trace E.project (acc::raw.prior)) == Pos.at i r.prior);
      assert (Pos.at j (P.trace E.project (acc::raw.prior)) == Pos.at j r.prior);
      assert (Pos.at i (P.trace E.project (t::old)) == Pos.at i (P.trace E.project old));
      assert (Pos.at j (P.trace E.project (t::old)) == Some (P.tick E.project t));
      assert (Pos.at i r.prior == Pos.at i (P.trace E.project old));
      ticket_eq r.prior (P.trace E.project old) i;
      assert (Pos.at j r.prior == Some (P.tick E.project t));
      match t with | Cut.Quiet _ -> false_elim () | Cut.Ran _ _ _ _ _ _ -> ())

let negative (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (fuel:nat)
  (h:Hash.hash) (i j:nat{i < j}) (st:T.state E.local{L.length st.past == j})
  (choice:option N.action{not (eligible (i,j) st choice)}) :
  Lemma (D.supported (T.follow b k st (T.run b k a fuel) choice) (fun u -> not (Auth.hit h (i,j) u))) =
  let bad = Auth.hit h (i,j) in let clean (u:T.state E.local) : prop = not (bad u) in
  let suffix_at (u:T.state E.local) (t:Cut.tick E.local{u.past == t::st.past})
    : Lemma (requires (match t with | Cut.Quiet _ -> True | Cut.Ran _ c _ _ _ _ ->
      not (Pos.gate (Pos.ticket i (P.trace E.project st.past)) c.side c.local.conn)))
      (ensures D.supported (T.run b k a fuel u) clean) =
    suffix b k a fuel u;
    let each (v:T.state E.local) : Lemma (extends u.past v ==> clean v) =
      if extends u.past v /\ bad v then
        eliminate exists future. v.past == L.append future u.past with (
          necessary h i j v st.past t future; match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> false_elim ()) in
    FStar.Classical.forall_intro each;
    D.supported_mono (T.run b k a fuel u) (extends u.past) clean in
  let next = T.run b k a fuel in
  match choice with
  | None ->
    if bad st then (
      let Some (_,sid) = G.first_bad st.past in let Some raw = Cut.first sid st.past in let r = P.cut E.project raw in
      G.exact st.past; P.logs E.project raw.prior;
      Pos.within j r.prior; assert (not (Pos.guard r sid i j)))
  | Some act ->
    let law = T.step b k st act in let ok (u:T.state E.local) = D.supported (next u) clean in
    (if not (T.enabled b st.world act) then (
      let t = Cut.Quiet (T.disclosure k act) in
      let one (u:T.state E.local) : Lemma (u.past == t::st.past ==> ok u) = if u.past == t::st.past then suffix_at u t in
      FStar.Classical.forall_intro one;
      D.supported_mono law (fun u -> u.past == t::st.past) ok)
     else match act with | N.Drive sid offered cap ->
      let Some c = st.world.at sid in
      let n = min offered (TLS13.Bytes.length c.pending) in let work = min b.per_drive st.world.work_left in
      let input = TLS13.Bytes.take n c.pending in
      let drive = k.drive c.side c.local st.world.rng input cap work in let finish = T.drive_result k st sid c n cap work act in
      let each q : Lemma (D.supported (finish q) ok) =
        let u = T.driven k st sid c n cap work act q in suffix_at u (Cut.Ran sid c input cap work q) in
      T.driven_step b k st sid offered cap c;
      FStar.Classical.forall_intro each; D.supported_all drive (fun q -> D.supported (finish q) ok);
      D.supported_bind drive finish ok
     | _ -> false_elim ());
    D.supported_bind law next clean;
    assert (T.follow b k st next choice == D.bind law next);
    D.supported_mono (D.bind law next) clean (fun u -> not (Auth.hit h (i,j) u))

let no_issuance (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (fuel:nat) (h:Hash.hash) (i j:nat{i < j})
  (old:list (Cut.tick E.local){L.length old == j}) (t:Cut.tick E.local)
  (u:T.state E.local{u.past == t::old}) :
  Lemma (requires None? (Atlas.KeySchedule.ActiveHelloReceipt.emitted (P.tick E.project t)))
    (ensures D.supported (T.run b k a fuel u) (fun out -> not (Auth.hit h (i,j) out))) =
  suffix b k a fuel u;
  let one (v:T.state E.local) : Lemma (extends u.past v ==> not (Auth.hit h (i,j) v)) =
    if extends u.past v /\ Auth.hit h (i,j) v then
      eliminate exists future. v.past == L.append future u.past with (
        necessary h i j v old t future; match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> false_elim ()) in
  FStar.Classical.forall_intro one;
  D.supported_mono (T.run b k a fuel u) (extends u.past) (fun out -> not (Auth.hit h (i,j) out))
