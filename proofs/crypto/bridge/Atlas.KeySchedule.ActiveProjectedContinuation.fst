module Atlas.KeySchedule.ActiveProjectedContinuation

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module P = Atlas.KeySchedule.ActiveTraceProjection
module C = Atlas.KeySchedule.ActiveCut
module D = SSProve.Distribution
module B = TLS13.Bytes

let holds (#s #t:Type0) (p:s -> t) (spec:P.contract t) (st:T.state s) =
  P.steps spec (P.trace p st.past)

// The prefix may include a forced refresh whose draw is absent from the
// actual RNG's support. Only the projected contract on that prefix is needed.
let step (#s #t:Type0) (p:s -> t) (spec:P.contract t) (b:N.limits) (k:N.kernel s{P.implements k p spec})
  (st:T.state s{holds p spec st}) (act:N.action) :
  Lemma (D.supported (T.step b k st act) (holds p spec)) =
  let ok = holds p spec in
  if not (T.enabled b st.world act) then (
    let d = T.quiet b k st act in let tick = C.Quiet (T.disclosure k act) in
    D.supported_mono d (fun u -> u.past == tick::st.past) ok;
    match act with | N.Drive i _ _ -> (match st.world.at i with | None | Some _ -> ()) | _ -> ())
  else (
    let N.Drive id offered cap = act in let Some c = st.world.at id in
    let n = min offered (B.length c.pending) in let input = B.take n c.pending in let work = min b.per_drive st.world.work_left in
    let d = k.drive c.side c.local st.world.rng input cap work in
    let finish = T.drive_result k st id c n cap work act in
    let valid q = spec c.side (p c.local) st.world.rng input cap work (P.quantum p q) in
    P.logs p st.past; P.implementation_at p spec k c.side c.local st.world.rng input cap work;
    let one q : Lemma (valid q ==> D.supported (finish q) ok) =
      if valid q then (
        let u = T.driven k st id c n cap work act q in let tick = C.Ran id c input cap work q in
        assert (P.trace p u.past == P.tick p tick :: P.trace p st.past);
        assert (ok u)) in
    FStar.Classical.forall_intro one;
    D.supported_mono d valid (fun q -> D.supported (finish q) ok);
    D.supported_bind d finish ok; T.driven_step b k st id offered cap c)

let rec run (#s #t:Type0) (p:s -> t) (spec:P.contract t) (b:N.limits) (k:N.kernel s{P.implements k p spec})
  (a:N.strategy) (fuel:nat) (st:T.state s{holds p spec st}) :
  Lemma (D.supported (T.run b k a fuel st) (holds p spec)) (decreases fuel) =
  if fuel > 0 then (
    let ok = holds p spec in let next = T.run b k a (fuel-1) in let follow = T.follow b k st next in
    let sub (u:T.state s) : Lemma (ok u ==> D.supported (next u) ok) =
      if ok u then run p spec b k a (fuel-1) u in
    FStar.Classical.forall_intro sub;
    let one choice : Lemma (D.supported (follow choice) ok) = match choice with | None -> () | Some act ->
      let d = T.step b k st act in step p spec b k st act;
      D.supported_mono d ok (fun u -> D.supported (next u) ok); D.supported_bind d next ok in
    FStar.Classical.forall_intro one; D.supported_all (a st.world.public_log) (fun ch -> D.supported (follow ch) ok);
    D.supported_bind (a st.world.public_log) follow ok; T.unfold_run b k a fuel st)
