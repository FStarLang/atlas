module Atlas.KeySchedule.ActiveTraceProjection

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot

// Erase endpoint-private state *after* sampling. Drivers with different
// read-ahead or cursors need not induce the same next-step distribution.
let cell (#a #b:Type0) (p:a -> b) (c:N.cell a) : v:N.cell b{v.side == c.side} =
  {side=c.side;intended=c.intended;local=p c.local;pending=c.pending;live=c.live}

let quantum (#a #b:Type0) (p:a -> b) (#r:N.role) (#n #cap:nat) (q:N.quantum a r n cap) : N.quantum b r n cap =
  {local'=p q.local';consumed=q.consumed;emitted=q.emitted;outcome=q.outcome;
   draws=q.draws;attempts=q.attempts;milestones=q.milestones}

let tick (#a #b:Type0) (p:a -> b) (h:C.tick a) : C.tick b =
  match h with
  | C.Quiet leak -> C.Quiet leak
  | C.Ran i c input cap fuel q -> C.Ran i (cell p c) input cap fuel (quantum p q)

let trace (#a #b:Type0) (p:a -> b) (ts:list (C.tick a)) = L.map (tick p) ts

let rec logs (#a #b:Type0) (p:a -> b) (ts:list (C.tick a)) : Lemma
  (let es = trace p ts in C.ledger es == C.ledger ts /\ C.leaks es == C.leaks ts /\ C.rng es == C.rng ts /\
   L.length es == L.length ts) (decreases ts) =
  match ts with
  | [] -> ()
  | C.Quiet leak::tl -> logs p tl; (match leak with | Some _ | None -> ())
  | C.Ran i c _ _ _ q::tl -> logs p tl; (match c.side,c.intended with | N.Server,Some _ | _ -> ())

let rec last (#a #b:Type0) (p:a -> b) (i:N.sid) (ts:list (C.tick a)) : Lemma
  (Chain.last i (trace p ts) == (match Chain.last i ts with
    | None -> None | Some (side,pt,x,live) -> Some (side,pt,p x,live))) (decreases ts) =
  match ts with | [] -> () | C.Quiet _::tl | C.Ran _ _ _ _ _ _::tl -> last p i tl

let rec chain (#a #b:Type0) (p:a -> b) (ts:list (C.tick a)) : Lemma
  (requires Chain.chain ts) (ensures Chain.chain (trace p ts)) (decreases ts) =
  match ts with | [] -> () | C.Quiet _::tl -> chain p tl
  | C.Ran i _ _ _ _ _::tl -> last p i tl; chain p tl; (match Chain.last i tl with | None | Some _ -> ())

let cut (#a #b:Type0) (p:a -> b) (r:C.cut a) : C.cut b =
  {prior=trace p r.prior;intended=r.intended;after=p r.after;keys=r.keys;observed=r.observed}

let rec first (#a #b:Type0) (p:a -> b) (i:N.sid) (ts:list (C.tick a)) : Lemma
  (C.first i (trace p ts) == (match C.first i ts with | None -> None | Some r -> Some (cut p r))) (decreases ts) =
  match ts with
  | [] -> ()
  | h::tl -> first p i tl;
    match C.first i tl with | Some _ -> () | None ->
    match h with | C.Quiet _ -> () | C.Ran j c _ _ _ q ->
      if i = j then match c.side with | N.Server -> () | N.Client ->
        (match C.accepts q.milestones with | None | Some (_,_) -> ())

let rec produced (#a #b:Type0) (p:a -> b) (v:N.agreement) (ts:list (C.tick a)) : Lemma
  (C.produced v (trace p ts) == C.produced v ts) (decreases ts) =
  match ts with | [] -> () | C.Quiet _::tl -> produced p v tl
  | C.Ran _ c _ _ _ _::tl -> produced p v tl; (match c.side with | N.Client | N.Server -> ())

let violation (#a #b:Type0) (p:a -> b) (r:C.cut a) : Lemma (C.violation (cut p r) == C.violation r) =
  logs p r.prior;
  match r.observed with | None -> () | Some v -> produced p v r.prior

let rec alarm (#a #b:Type0) (p:a -> b) (ts:list (C.tick a)) : Lemma
  (C.alarm (trace p ts) == C.alarm ts) (decreases ts) =
  match ts with | [] -> () | C.Quiet _::tl -> alarm p tl
  | C.Ran i _ _ _ _ _::tl -> alarm p tl; first p i ts;
    (match C.first i ts with | None -> () | Some r -> violation p r)

let state (#a #b:Type0) (p:a -> b) (st:T.state a) : v:T.state b{v.past == trace p st.past} =
  let ts = st.past in let es = trace p ts in let w = st.world in
  let u:N.world b = {next=w.next;at=(fun i -> match w.at i with | None -> None | Some c -> Some (cell p c));
    input_left=w.input_left;output_left=w.output_left;work_left=w.work_left;public_log=w.public_log;rng=w.rng;
    signatures=w.signatures;events=w.events;first_keys=w.first_keys;exposed=w.exposed;eligible=w.eligible;
    server_accepts=w.server_accepts;bad=w.bad} in
  logs p ts; chain p ts;
  let slots (i:N.sid) : Lemma (Chain.slot u es i) =
    assert (Chain.slot w ts i); last p i ts;
    match Chain.last i ts,w.at i with | Some (_,_,_,_),Some _ | _,_ -> () in
  FStar.Classical.forall_intro slots;
  let cuts (i:N.sid) : Lemma (C.key (C.first i es) == C.key (C.first i ts) /\
    C.eligible (C.first i es) == C.eligible (C.first i ts) /\ C.failed (C.first i es) == C.failed (C.first i ts) /\
    (match C.first i es with Some r -> r.observed | None -> None) == (match C.first i ts with Some r -> r.observed | None -> None)) =
    first p i ts; match C.first i ts with | None -> () | Some r -> logs p r.prior; violation p r in
  FStar.Classical.forall_intro cuts;
  FStar.Classical.forall_intro (fun v -> produced p v ts);
  {T.world=u;past=es}

let authentication (#a #b:Type0) (p:a -> b) (lim:N.limits) (k:N.kernel a) (adv:N.strategy) : Lemma
  (N.auth_probability lim k adv ==
   D.probability (D.map (fun (st:T.state a) -> trace p st.past) (T.experiment lim k adv)) (C.alarm #b)) =
  T.authentication lim k adv;
  FStar.Classical.forall_intro (fun (st:T.state a) -> alarm p st.past);
  D.expect_map_as (T.experiment lim k adv) (fun (st:T.state a) -> trace p st.past)
    (D.indicator (C.alarm #b)) (D.indicator (T.bad #a))

type contract (b:Type0) =
  r:N.role -> b -> N.rng_history -> input:B.bytes -> cap:nat -> fuel:nat ->
  N.quantum b r (B.length input) cap -> prop

let implements (#a #b:Type0) (k:N.kernel a) (p:a -> b) (spec:contract b) =
  forall r x hist input cap fuel. D.supported (k.drive r x hist input cap fuel)
    (fun q -> spec r (p x) hist input cap fuel (quantum p q))

let implementation_at (#a #b:Type0) (p:a -> b) (spec:contract b) (k:N.kernel a{implements k p spec})
  (r:N.role) (x:a) (hist:N.rng_history) (input:B.bytes) (cap fuel:nat)
  : Lemma (D.supported (k.drive r x hist input cap fuel)
    (fun q -> spec r (p x) hist input cap fuel (quantum p q))) =
  eliminate forall role state h bytes n f. D.supported (k.drive role state h bytes n f)
    (fun v -> spec role (p state) h bytes n f (quantum p v)) with r x hist input cap fuel

let rec steps (#b:Type0) (spec:contract b) (ts:list (C.tick b)) : prop =
  match ts with
  | [] -> True
  | C.Quiet _::tl -> steps spec tl
  | C.Ran _ c input cap fuel q::tl -> steps spec tl /\ spec c.side c.local (C.rng tl) input cap fuel q

let rec project_steps (#a #b:Type0) (p:a -> b) (spec:contract b) (k:N.kernel a{implements k p spec})
  (ts:list (C.tick a)) : Lemma (requires C.valid k ts) (ensures steps spec (trace p ts)) (decreases ts) =
  match ts with
  | [] -> ()
  | C.Quiet _::tl -> project_steps p spec k tl
  | C.Ran _ c input cap fuel q::tl ->
    project_steps p spec k tl;
    logs p tl;
    let hist = C.rng tl in
    implementation_at p spec k c.side c.local hist input cap fuel;
    C.on_branch (k.drive c.side c.local hist input cap fuel) q
      (fun v -> spec c.side (p c.local) hist input cap fuel (quantum p v))

let sampled (#a #b:Type0) (p:a -> b) (spec:contract b) (lim:N.limits)
  (k:N.kernel a{implements k p spec}) (adv:N.strategy) : Lemma
  (D.supported (T.experiment lim k adv) (fun st -> steps spec (trace p st.T.past) /\ Chain.chain (trace p st.T.past))) =
  let one (st:T.state a) : Lemma (T.invariant k st ==> steps spec (trace p st.past) /\ Chain.chain (trace p st.past)) =
    if T.invariant k st then (project_steps p spec k st.past; chain p st.past) in
  FStar.Classical.forall_intro one;
  D.supported_mono (T.experiment lim k adv) (T.invariant k)
    (fun st -> steps spec (trace p st.T.past) /\ Chain.chain (trace p st.T.past))

// Only the setup fields of the projected kernel are used for provenance.
let setup (#a #b:Type0) (p:a -> b) (k:N.kernel a) (v:N.kernel b) =
  k.credentials == v.credentials /\
  (forall name. p (k.init_client name) == v.init_client name) /\
  (forall name cred. p (k.init_server name cred) == v.init_server name cred)

let rec starts (#a #b:Type0) (p:a -> b) (k:N.kernel a) (v:N.kernel b{setup p k v}) (ts:list (C.tick a))
  : Lemma (requires Start.firsts k ts) (ensures Start.firsts v (trace p ts)) (decreases ts) =
  match ts with
  | [] -> ()
  | C.Quiet leak::tl -> starts p k v tl; (match leak with | None | Some _ -> ())
  | C.Ran i c _ _ _ _::tl -> starts p k v tl; last p i tl;
    if None? (Chain.last i tl) then
      eliminate exists name. Start.from k c name with (
        (match c.side,N.lookup name k.credentials with
         | N.Server,Some cred -> eliminate forall nm cr. p (k.init_server nm cr) == v.init_server nm cr with name cred
         | N.Client,_ -> eliminate forall nm. p (k.init_client nm) == v.init_client nm with name
         | _ -> false_elim ());
        introduce exists nm. Start.from v (cell p c) nm with name and ())

let provisioned (#a #b:Type0) (p:a -> b) (spec:contract b) (lim:N.limits)
  (k:N.kernel a{implements k p spec}) (v:N.kernel b{setup p k v}) (adv:N.strategy) : Lemma
  (D.supported (T.experiment lim k adv) (fun st -> let ts = trace p st.T.past in
    steps spec ts /\ Chain.chain ts /\ Start.firsts v ts)) =
  let one (st:T.state a) : Lemma (T.invariant k st ==> (let ts = trace p st.past in
    steps spec ts /\ Chain.chain ts /\ Start.firsts v ts)) =
    if T.invariant k st then (project_steps p spec k st.past; chain p st.past; starts p k v st.past) in
  FStar.Classical.forall_intro one;
  D.supported_mono (T.experiment lim k adv) (T.invariant k)
    (fun st -> let ts = trace p st.T.past in steps spec ts /\ Chain.chain ts /\ Start.firsts v ts)
