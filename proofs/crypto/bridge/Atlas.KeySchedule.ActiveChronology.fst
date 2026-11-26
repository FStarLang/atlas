module Atlas.KeySchedule.ActiveChronology

module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module L = FStar.List.Tot
module B = TLS13.Bytes
module Cut = Atlas.KeySchedule.ActiveCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
open Atlas.KeySchedule.ActiveCut
open FStar.Real

// Newest first. Keep the actual sampled quantum, not just its public reply:
// in particular a server can sign without sending any bytes.
noeq type state (s:Type0) = {
  past:list (tick s);
  world:w:N.world s{w.signatures == ledger past /\ w.rng == Cut.rng past /\ Cut.agrees w past /\ Chain.tracks w past}
}

let invariant (#s:Type0) (k:N.kernel s) (st:state s) : prop =
  valid k st.past /\ Start.tracks k st.world st.past

private let bind (#a #b:Type0) (d:N.law a) (k:a -> N.law b) : N.law b =
  D.expect_bind d k (fun _ -> 1.0R);
  D.expect_ext d (fun x -> D.mass (k x)) (fun _ -> 1.0R);
  D.bind d k

private let rec frame (#s:Type0) (w:N.world s) (i:N.sid) (p:option N.point) (#r:N.role)
  (ms:list (N.milestone r)) : Lemma ((N.record_many w i p ms).signatures == w.signatures /\
      (N.record_many w i p ms).rng == w.rng)
  (decreases ms) =
  match ms with
  | [] -> ()
  | e::rest -> (match e with
    | N.ProducedServerFinished _ | N.VerifiedClientFinished | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ ->
      frame (N.record w i p (Some e)) i p rest)

let driven (#s:Type0) (k:N.kernel s) (st:state s) (i:N.sid) (c:N.cell s)
  (n:nat{n<=B.length c.pending /\ st.world.at i == Some c /\ c.live}) (cap:nat{cap<=st.world.output_left})
  (fuel:nat{fuel<=st.world.work_left}) (a:N.action) (q:N.quantum s c.side n cap)
  : out:state s{out.past == Ran i c (B.take n c.pending) cap fuel q::st.past /\
      (let u = N.finish_drive st.world i c n cap fuel q in
       out.world == {u with public_log=(a,N.Output q.emitted q.outcome)::u.public_log}) /\
      (Start.tracks k st.world st.past ==> Start.tracks k out.world out.past)} =
  let w = st.world in
  let sigs = match c.side,c.intended with
    | N.Server,Some p -> L.append w.signatures (N.tag_attempts i p q.attempts)
    | _ -> w.signatures in
  frame {w with signatures=sigs; work_left=w.work_left-fuel; output_left=w.output_left-cap;
    rng=L.append w.rng q.draws} i c.intended q.milestones;
  let u = N.finish_drive w i c n cap fuel q in
  let final = {u with public_log=(a,N.Output q.emitted q.outcome)::u.public_log} in
  Cut.drive w st.past i c n cap fuel q final;
  Chain.drive_table w i c n cap fuel q;
  Chain.drive w final st.past i c (B.take n c.pending) cap fuel q;
  (if Start.tracks k w st.past then Start.drive k w final st.past i c (B.take n c.pending) cap fuel q);
  {past=Ran i c (B.take n c.pending) cap fuel q::st.past; world=final}

let enabled (#s:Type0) (b:N.limits) (w:N.world s) (a:N.action) : bool =
  match a with
  | N.Drive i _ cap -> (match w.at i with
    | Some c -> c.live && cap <= w.output_left && w.work_left > 0
    | None -> false)
  | _ -> false

let disclosure (#s:Type0) (k:N.kernel s) (a:N.action) : option N.point = match a with
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with
    | Some c -> Some c.verification_point | None -> None) | _ -> None

let quiet (#s:Type0) (b:N.limits) (k:N.kernel s) (st:state s)
  (a:N.action{not (enabled b st.world a)})
  : Tot (e:N.law (state s){D.map (fun x -> x.world) e == N.step b k st.world a /\
      D.supported e (fun x -> invariant k st ==> invariant k x) /\
      D.supported e (fun x -> L.length x.past == 1 + L.length st.past) /\
      D.supported e (fun x -> x.past == Quiet (disclosure k a)::st.past)}) =
  let w = st.world in
  let d = N.step b k w a in
  let leak = disclosure k a in
  let unchanged (u:N.world s) = u.rng == w.rng /\ u.signatures == w.signatures /\ u.first_keys == w.first_keys /\
    u.eligible == w.eligible /\
    u.events == w.events /\ u.bad == w.bad /\
    u.exposed == (match leak with | None -> w.exposed | Some p -> p::w.exposed) in
  (match a with
   | N.Start r name -> (match r,N.lookup name k.credentials with
     | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
   | N.CorruptSigningKey name -> Start.lookup_registered k name; (match N.lookup name k.credentials with | None | Some _ -> ())
   | N.Feed i _ | N.Disconnect i | N.Drive i _ _ -> (match w.at i with | None | Some _ -> ()));
  assert (D.supported d unchanged);
  let free (i:N.sid) : Lemma (i >= w.next ==> w.at i == None) = assert (Chain.slot w st.past i) in
  FStar.Classical.forall_intro free;
  Chain.quiet_step b k w a;
  Start.quiet_step b k w a;
  let rec lift (d:D.dist (N.world s){D.supported d unchanged /\ D.supported d (Chain.quiet_frame w) /\
      D.supported d (Start.frame k w)})
    : Tot (e:D.dist (state s){D.map (fun x -> x.world) e == d /\
        D.supported e (fun x -> invariant k st ==> invariant k x) /\
        D.supported e (fun x -> L.length x.past == 1 + L.length st.past) /\
        D.supported e (fun x -> x.past == Quiet leak::st.past)}) (decreases d) =
    match d with
    | D.Return u -> Cut.silent w u st.past leak; Chain.idle w u st.past leak;
      (if Start.tracks k w st.past then Start.quiet k w u st.past leak);
      D.Return {past=Quiet leak::st.past;world=u}
    | D.Abort -> D.Abort
    | D.Choice l r -> D.Choice (lift l) (lift r)
    | D.Weighted p l r -> D.Weighted p (lift l) (lift r) in
  let e = lift d in
  D.expect_map e (fun x -> x.world) (fun _ -> 1.0R);
  e

let drive_result (#s:Type0) (k:N.kernel s) (st:state s) (i:N.sid) (c:N.cell s)
  (n:nat{n<=B.length c.pending /\ st.world.at i == Some c /\ c.live}) (cap:nat{cap<=st.world.output_left})
  (fuel:nat{fuel<=st.world.work_left}) (a:N.action) (q:N.quantum s c.side n cap) : N.law (state s) =
  D.Return (driven k st i c n cap fuel a q)

private let drive_step (#s:Type0) (b:N.limits) (k:N.kernel s) (st:state s) (i:N.sid)
  (offered cap:nat) (c:N.cell s{st.world.at i == Some c /\ c.live /\ cap <= st.world.output_left /\ st.world.work_left > 0})
  : Tot (d:N.law (state s){let a = N.Drive i offered cap in
      D.map (fun x -> x.world) d == N.step b k st.world a /\
      D.supported d (fun x -> invariant k st ==> invariant k x) /\
      D.supported d (fun x -> L.length x.past == 1 + L.length st.past) /\
      (let n = min offered (B.length c.pending) in let fuel = min b.per_drive st.world.work_left in
       d == D.bind (k.drive c.side c.local st.world.rng (B.take n c.pending) cap fuel)
         (drive_result k st i c n cap fuel a))}) =
      let a = N.Drive i offered cap in
      let w = st.world in
      let n = min offered (B.length c.pending) in
      let fuel = min b.per_drive w.work_left in
      let d = k.drive c.side c.local w.rng (B.take n c.pending) cap fuel in
      let finish = drive_result k st i c n cap fuel a in
      let project (x:state s) : D.dist (N.world s) = D.Return x.world in
      let real = N.drive_answer w i c n cap fuel a in
      N.scheduled_drive b k w i c offered cap;
      assert (N.step b k w a == D.bind d real);
      let one (q:N.quantum s c.side n cap) : Lemma (D.bind (finish q) project == real q) = () in
      FStar.Classical.forall_intro one;
      D.bind_ext d (fun q -> D.bind (finish q) project) real;
      D.bind_assoc d finish project;
      let ok (x:state s) = invariant k st ==> invariant k x in
      let sound (q:N.quantum s c.side n cap) : Lemma (branch d q ==> D.supported (finish q) ok) = () in
      FStar.Classical.forall_intro sound;
      branches d;
      D.supported_mono d (branch d) (fun q -> D.supported (finish q) ok);
      D.supported_bind d finish ok;
      let counted (x:state s) = L.length x.past == 1 + L.length st.past in
      D.supported_all d (fun q -> D.supported (finish q) counted);
      D.supported_bind d finish counted;
      bind d finish

let step (#s:Type0) (b:N.limits) (k:N.kernel s) (st:state s) (a:N.action)
  : Tot (d:N.law (state s){D.map (fun x -> x.world) d == N.step b k st.world a /\
      D.supported d (fun x -> invariant k st ==> invariant k x) /\
      D.supported d (fun x -> L.length x.past == 1 + L.length st.past)}) =
  let w = st.world in
  if not (enabled b w a) then quiet b k st a else
  match a with
  | N.Drive i offered cap -> (match w.at i with
    | Some c -> drive_step b k st i offered cap c
    | None -> false_elim ())
  | _ -> false_elim ()

let driven_step (#s:Type0) (b:N.limits) (k:N.kernel s) (st:state s) (i:N.sid)
  (offered cap:nat) (c:N.cell s{st.world.at i == Some c /\ c.live /\ cap <= st.world.output_left /\ st.world.work_left > 0})
  : Lemma (let n = min offered (B.length c.pending) in let fuel = min b.per_drive st.world.work_left in
    let a = N.Drive i offered cap in
    step b k st a == D.bind (k.drive c.side c.local st.world.rng (B.take n c.pending) cap fuel)
      (drive_result k st i c n cap fuel a)) =
  let Some cell = st.world.at i in
  assert (enabled b st.world (N.Drive i offered cap))

let follow (#s:Type0) (b:N.limits) (k:N.kernel s) (st:state s)
  (next:state s -> N.law (state s)) (choice:option N.action) : N.law (state s) =
  match choice with | None -> D.Return st | Some act -> bind (step b k st act) next

let rec run (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (st:state s)
  : Tot (N.law (state s)) (decreases fuel) =
  if fuel = 0 then D.Return st else
  bind (a st.world.public_log) (follow b k st (run b k a (fuel-1)))

let unfold_run (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (steps:pos) (st:state s)
  : Lemma (run b k a steps st ==
    D.bind (a st.world.public_log) (follow b k st (run b k a (steps-1)))) =
  assert_norm (run b k a steps st == (if steps = 0 then D.Return st else
    bind (a st.world.public_log) (follow b k st (run b k a (steps-1)))))

let rec erase (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (st:state s)
  : Lemma (D.map (fun x -> x.world) (run b k a fuel st) == N.interact b k a fuel st.world)
    (decreases fuel) =
  if fuel > 0 then (
    let project (x:state s) : D.dist (N.world s) = D.Return x.world in
    let next = run b k a (fuel-1) in
    let real_next = N.interact b k a (fuel-1) in
    let traced = follow b k st next in
    let real = N.follow b k st.world real_next in
    let agrees choice : Lemma (D.bind (traced choice) project == real choice) =
      match choice with
      | None -> ()
      | Some act ->
        let d = step b k st act in
        let one (x:state s) : Lemma (D.bind (next x) project == D.bind (project x) real_next) =
          erase b k a (fuel-1) x in
        FStar.Classical.forall_intro one;
        D.bind_assoc d next project;
        D.bind_assoc d project real_next;
        D.bind_ext d (fun x -> D.bind (next x) project) (fun x -> D.bind (project x) real_next) in
    FStar.Classical.forall_intro agrees;
    let choices = a st.world.public_log in
    D.bind_assoc choices traced project;
    D.bind_ext choices (fun choice -> D.bind (traced choice) project) real;
    assert_norm (run b k a fuel st == (if fuel = 0 then D.Return st else bind choices traced));
    N.scheduled_round b k a fuel st.world)

let rec sound (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat)
  (st:state s{invariant k st})
  : Lemma (D.supported (run b k a fuel st) (invariant k)) (decreases fuel) =
  if fuel > 0 then (
    let ok = invariant k in
    let next = run b k a (fuel-1) in
    let cont = follow b k st next in
    let one choice : Lemma (D.supported (cont choice) ok) =
      match choice with | None -> () | Some act ->
        let d = step b k st act in
        let sub (u:state s) : Lemma ((invariant k st ==> invariant k u) ==> D.supported (next u) ok) =
          if invariant k u then sound b k a (fuel-1) u in
        FStar.Classical.forall_intro sub;
        D.supported_mono d (fun u -> invariant k st ==> invariant k u) (fun u -> D.supported (next u) ok);
        D.supported_bind d next ok in
    FStar.Classical.forall_intro one;
    let choices = a st.world.public_log in
    D.supported_all choices (fun choice -> D.supported (cont choice) ok);
    D.supported_bind choices cont ok;
    assert_norm (run b k a fuel st == (if fuel = 0 then D.Return st else bind choices cont)))

let experiment (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  : Tot (d:N.law (state s){D.map (fun x -> x.world) d == N.real b k a /\
      D.supported d (fun u -> valid k u.past) /\ D.supported d (invariant k)}) =
  let init = {past=[]; world=N.initial b} in
  erase b k a b.actions init;
  sound b k a b.actions init;
  D.supported_mono (run b k a b.actions init) (invariant k) (fun u -> valid k u.past);
  run b k a b.actions init

let bad (#s:Type0) (st:state s) = Cut.alarm st.past

let rec bounded (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (limit fuel:nat) (st:state s{L.length st.past + fuel <= limit})
  : Lemma (D.supported (run b k a fuel st) (fun x -> L.length x.past <= limit)) (decreases fuel) =
  if fuel > 0 then (
    let ok (x:state s) : prop = L.length x.past <= limit in
    let next = run b k a (fuel-1) in
    let cont = follow b k st next in
    let one choice : Lemma (D.supported (cont choice) ok) =
      match choice with | None -> () | Some act ->
        let d = step b k st act in
        let sub (u:state s) : Lemma (L.length u.past == 1 + L.length st.past ==> D.supported (next u) ok) =
          if L.length u.past == 1 + L.length st.past then bounded b k a limit (fuel-1) u in
        FStar.Classical.forall_intro sub;
        D.supported_mono d (fun x -> L.length x.past == 1 + L.length st.past) (fun u -> D.supported (next u) ok);
        D.supported_bind d next ok in
    FStar.Classical.forall_intro one;
    let choices = a st.world.public_log in
    D.supported_all choices (fun choice -> D.supported (cont choice) ok);
    D.supported_bind choices cont ok;
    assert_norm (run b k a fuel st == (if fuel = 0 then D.Return st else bind choices cont)))

let action_bound (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) : Lemma
  (D.supported (experiment b k a) (fun x -> L.length x.past <= b.actions)) =
  bounded b k a b.actions b.actions {past=[];world=N.initial b}

let authentication (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) : Lemma
  (N.auth_probability b k a == D.probability (experiment b k a) bad) =
  let d = experiment b k a in
  let realtest = D.indicator (fun (w:N.world s) -> w.bad) in
  let cuttest = D.indicator (bad #s) in
  FStar.Classical.forall_intro (fun (st:state s) -> Cut.alarm_exact st.past);
  D.expect_map_as #(state s) #(N.world s) d (fun x -> x.world) realtest cuttest
