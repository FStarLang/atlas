module Atlas.KeySchedule.ActiveCut

module N = Atlas.KeySchedule.ActiveHandshake
module L = FStar.List.Tot
module B = TLS13.Bytes

noeq type tick (s:Type0) =
  | Quiet : disclosed:option N.point -> tick s
  | Ran : id:N.sid -> cell:N.cell s -> input:B.bytes -> cap:nat -> fuel:nat ->
      q:N.quantum s cell.side (B.length input) cap -> tick s

type stamped = N.sid & N.point & N.signing_attempt

let rec ledger (#s:Type0) (ts:list (tick s)) : Tot (list stamped) (decreases ts) =
  match ts with
  | [] -> []
  | Ran i c _ _ _ q::prior -> (match c.side,c.intended with
    | N.Server,Some p -> L.append (ledger prior) (N.tag_attempts i p q.attempts)
    | _ -> ledger prior)
  | Quiet _::prior -> ledger prior

let rec leaks (#s:Type0) (ts:list (tick s)) : list N.point =
  match ts with
  | [] -> []
  | Quiet (Some p)::prior -> p::leaks prior
  | _::prior -> leaks prior

let rec rng (#s:Type0) (ts:list (tick s)) : N.rng_history =
  match ts with
  | [] -> []
  | Ran _ _ _ _ _ q::prior -> L.append (rng prior) q.draws
  | Quiet _::prior -> rng prior

// Support is structural: even a zero-weight branch must satisfy the local
// invariant. No assertion about a whole execution is required of the kernel.
module D = SSProve.Distribution
let rec branch (#a:Type0) (d:D.dist a) (x:a) : prop =
  match d with | D.Return y -> x == y | D.Abort -> False
  | D.Choice l r | D.Weighted _ l r -> branch l x \/ branch r x

let rec branches (#a:Type0) (d:D.dist a) : Lemma (D.supported d (branch d)) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r ->
    branches l; branches r;
    D.supported_mono l (branch l) (branch d);
    D.supported_mono r (branch r) (branch d)

let rec on_branch (#a:Type0) (d:D.dist a) (x:a) (p:a -> prop)
  : Lemma (requires D.supported d p /\ branch d x) (ensures p x) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> if branch l x then on_branch l x p else on_branch r x p

let rec valid (#s:Type0) (k:N.kernel s) (ts:list (tick s)) : prop =
  match ts with
  | [] -> True
  | Quiet _::prior -> valid k prior
  | Ran _ c input cap fuel q::prior ->
    valid k prior /\ fuel > 0 /\
    branch (k.drive c.side c.local (rng prior) input cap fuel) q

let accepts (ms:list (N.milestone N.Client)) : option (N.app_keys & option N.agreement) =
  match ms with
  | [] -> None
  | N.VerifiedOutsideProfile keys::_ -> Some (keys,None)
  | N.VerifiedServerFinished v::_ -> Some (v.app,Some v)

noeq type cut (s:Type0) = {
  prior:list (tick s);
  intended:option N.point;
  after:s;
  keys:N.app_keys;
  observed:option N.agreement
}

let here (#s:Type0) (i:N.sid) (h:tick s) (prior:list (tick s)) : option (cut s) =
  match h with
  | Ran j c _ _ _ q ->
    if i <> j then None else (match c.side with
    | N.Client -> (match accepts q.milestones with
      | None -> None
      | Some (keys,obs) -> Some {prior=prior; intended=c.intended; after=q.local'; keys=keys; observed=obs})
    | N.Server -> None)
  | Quiet _ -> None

let rec first (#s:Type0) (i:N.sid) (ts:list (tick s)) : option (cut s) =
  match ts with
  | [] -> None
  | h::prior -> (match first i prior with | Some old -> Some old | None -> here i h prior)

let key (#s:Type0) (c:option (cut s)) : option N.app_keys =
  match c with | None -> None | Some v -> Some v.keys

let rec original (#s:Type0) (i:N.sid) (ts:list (tick s)) (r:cut s)
  : Lemma (requires first i ts == Some r)
    (ensures exists future h. ts == L.append future (h::r.prior) /\
      first i r.prior == None /\ here i h r.prior == Some r) (decreases ts) =
  match ts with
  | [] -> false_elim ()
  | h::prior -> (match first i prior with
    | Some _ ->
      original i prior r;
      eliminate exists future h0. prior == L.append future (h0::r.prior) /\
        first i r.prior == None /\ here i h0 r.prior == Some r
      with (introduce exists suffix v. ts == L.append suffix (v::r.prior) /\
        first i r.prior == None /\ here i v r.prior == Some r with (h::future) h0 and ())
    | None -> (match h with
      | Ran j c _ _ _ q -> (match c.side with
        | N.Client -> (match accepts q.milestones with | None -> false_elim () | Some _ ->
          introduce exists future v. ts == L.append future (v::r.prior) /\
            first i r.prior == None /\ here i v r.prior == Some r with [] h and ())
        | N.Server -> false_elim ())
      | Quiet _ -> false_elim ()))

let fresh (#s:Type0) (c:cut s) =
  match c.intended with | None -> false | Some p -> not (L.mem p (leaks c.prior))

let eligible (#s:Type0) (c:option (cut s)) =
  match c with | None -> false | Some x -> fresh x

let rec emits (v:N.agreement) (ms:list (N.milestone N.Server)) : bool =
  match ms with | [] -> false | N.ProducedServerFinished x::tl -> x = v || emits v tl
  | N.VerifiedClientFinished::tl -> emits v tl

let rec produced (#s:Type0) (v:N.agreement) (ts:list (tick s)) : bool =
  match ts with
  | [] -> false
  | h::prior -> (match h with
    | Ran _ c _ _ _ q -> (match c.side with
      | N.Server -> emits v q.milestones || produced v prior
      | N.Client -> produced v prior)
    | Quiet _ -> produced v prior)

let violation (#s:Type0) (c:cut s) : bool =
  fresh c && (match c.observed with
    | None -> true | Some v -> not (c.intended = Some v.leaf_point && produced v c.prior))

let failed (#s:Type0) (c:option (cut s)) =
  match c with | Some x -> violation x | None -> false

let rec alarm (#s:Type0) (ts:list (tick s)) : bool =
  match ts with
  | [] -> false
  | h::prior -> alarm prior || (match h with | Ran i _ _ _ _ _ -> failed (first i ts) | Quiet _ -> false)

let rec alarm_exact (#s:Type0) (ts:list (tick s)) : Lemma
  (alarm ts <==> (exists i. failed (first i ts))) (decreases ts) =
  match ts with
  | [] -> ()
  | h::prior ->
    alarm_exact prior;
    let keeps i : Lemma (Some? (first i prior) ==> first i ts == first i prior) =
      match first i prior with | None | Some _ -> () in
    FStar.Classical.forall_intro keeps;
    match h with
    | Quiet _ ->
      let law i : Lemma (first i ts == first i prior) = match first i prior with | None | Some _ -> () in
      FStar.Classical.forall_intro law
    | Ran j _ _ _ _ _ ->
      let law i : Lemma (i <> j ==> first i ts == first i prior) =
        match first i prior with | None | Some _ -> () in
      FStar.Classical.forall_intro law;
      if failed (first j ts) then (introduce exists i. failed (first i ts) with j and ())

let agrees (#s:Type0) (w:N.world s) (ts:list (tick s)) : prop =
  w.exposed == leaks ts /\
  (forall i. w.first_keys i == key (first i ts)) /\
  (forall i. L.mem i w.eligible == eligible (first i ts)) /\
  (forall v. N.found N.Server v w.events == produced v ts) /\
  (forall i. N.client_view i w.events == (match first i ts with Some r -> r.observed | None -> None)) /\
  (w.bad <==> (exists i. failed (first i ts)))

let silent (#s:Type0) (st u:N.world s) (ts:list (tick s)) (p:option N.point)
  : Lemma (requires agrees st ts /\ st.first_keys == u.first_keys /\ st.eligible == u.eligible /\ st.bad == u.bad /\
      st.events == u.events /\ u.exposed == (match p with | None -> st.exposed | Some x -> x::st.exposed))
    (ensures agrees u (Quiet p::ts)) =
  let unchanged i : Lemma (first i (Quiet p::ts) == first i ts) =
    match first i ts with | None | Some _ -> () in
  FStar.Classical.forall_intro unchanged;
  match p with | None | Some _ -> ()

private let rec server (#s:Type0) (w:N.world s) (i:N.sid) (p:option N.point)
  (ms:list (N.milestone N.Server)) (v:N.agreement)
  : Lemma (let u = N.record_many w i p ms in
      u.exposed == w.exposed /\ u.first_keys == w.first_keys /\ u.bad == w.bad /\
      N.found N.Server v u.events == (emits v ms || N.found N.Server v w.events))
    (decreases ms) =
  match ms with
  | [] -> ()
  | e::tl -> (match e with | N.ProducedServerFinished _ | N.VerifiedClientFinished ->
    server (N.record w i p (Some e)) i p tl v)

private let rec server_view (#s:Type0) (w:N.world s) (i:N.sid) (p:option N.point)
  (ms:list (N.milestone N.Server)) (j:N.sid)
  : Lemma (N.client_view j (N.record_many w i p ms).events == N.client_view j w.events)
    (decreases ms) =
  match ms with | [] -> () | e::tl -> (match e with
    | N.ProducedServerFinished _ | N.VerifiedClientFinished -> server_view (N.record w i p (Some e)) i p tl j)

private let rec server_frame (#s:Type0) (w:N.world s) (i:N.sid) (p:option N.point)
  (ms:list (N.milestone N.Server))
  : Lemma (let u = N.record_many w i p ms in
      u.exposed == w.exposed /\ u.first_keys == w.first_keys /\ u.eligible == w.eligible /\ u.bad == w.bad)
    (decreases ms) =
  match ms with | [] -> () | e::tl -> (match e with
    | N.ProducedServerFinished _ | N.VerifiedClientFinished -> server_frame (N.record w i p (Some e)) i p tl)

private let rec sticky (#s:Type0) (w:N.world s) (i:N.sid{Some? (w.first_keys i)})
  (p:option N.point) (ms:list (N.milestone N.Client))
  : Lemma (N.record_many w i p ms == w) (decreases ms) =
  match ms with | [] -> () | e::tl -> (match e with
    | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ -> sticky w i p tl)

private let client_events (#s:Type0) (w:N.world s) (i j:N.sid) (p:option N.point)
  (ms:list (N.milestone N.Client))
  : Lemma (let u = N.record_many w i p ms in
      (match w.first_keys i,accepts ms with
       | None,Some (keys,obs) ->
         N.client_view j u.events == (if i = j then (match obs with
           | Some a -> Some a | None -> N.client_view j w.events) else N.client_view j w.events)
       | _ -> u.events == w.events)) =
  match ms with | [] -> () | e::tl -> (match e with
    | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ ->
      sticky (N.record w i p (Some e)) i p tl)

private let client (#s:Type0) (w:N.world s) (i j:N.sid) (p:option N.point)
  (ms:list (N.milestone N.Client)) (v:N.agreement)
  : Lemma (let u = N.record_many w i p ms in
      u.exposed == w.exposed /\ N.found N.Server v u.events == N.found N.Server v w.events /\
      (match w.first_keys i,accepts ms with
       | None,Some (keys,obs) ->
         u.first_keys j == (if i = j then Some keys else w.first_keys j) /\
         u.bad == (w.bad || ((match p with | None -> false | Some x -> not (L.mem x w.exposed)) &&
           (match obs with | None -> true | Some a -> not (p = Some a.N.leaf_point && N.found N.Server a w.events))))
       | _ -> u.first_keys == w.first_keys /\ u.bad == w.bad)) =
  match ms with | [] -> () | e::tl -> (match e with
    | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ ->
      sticky (N.record w i p (Some e)) i p tl)

let drive (#s:Type0) (w:N.world s) (ts:list (tick s){agrees w ts}) (i:N.sid) (c:N.cell s)
  (n:nat{n<=B.length c.pending}) (cap:nat{cap<=w.output_left}) (fuel:nat{fuel<=w.work_left})
  (q:N.quantum s c.side n cap) (u:N.world s)
  : Lemma (requires (
      let out = N.finish_drive w i c n cap fuel q in
      u.exposed == out.exposed /\ u.first_keys == out.first_keys /\ u.eligible == out.eligible /\
      u.events == out.events /\ u.bad == out.bad))
    (ensures agrees u (Ran i c (B.take n c.pending) cap fuel q::ts)) =
  let t = Ran i c (B.take n c.pending) cap fuel q in
  let sigs = match c.side,c.intended with
    | N.Server,Some p -> L.append w.signatures (N.tag_attempts i p q.attempts) | _ -> w.signatures in
  let base = {w with signatures=sigs;work_left=w.work_left-fuel;output_left=w.output_left-cap;
    rng=L.append w.rng q.draws} in
  let same j : Lemma (j <> i ==> first j (t::ts) == first j ts) =
    match first j ts with | Some _ | None -> () in
  FStar.Classical.forall_intro same;
  match c.side with
  | N.Server ->
    let unchanged j : Lemma (first j (t::ts) == first j ts) = match first j ts with | None | Some _ -> () in
    FStar.Classical.forall_intro unchanged;
    let one v : Lemma (N.found N.Server v u.events == produced v (t::ts)) =
      server base i c.intended q.milestones v in
    FStar.Classical.forall_intro one;
    FStar.Classical.forall_intro (server_view base i c.intended q.milestones);
    server_frame base i c.intended q.milestones
  | N.Client ->
    let keys j : Lemma (u.first_keys j == key (first j (t::ts)) /\
        L.mem j u.eligible == eligible (first j (t::ts))) =
      (match q.milestones with
       | [] -> ()
       | e::tl -> (match e with | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ ->
         sticky (N.record base i c.intended (Some e)) i c.intended tl));
      match first j ts,first i ts with | Some _,_ | None,Some _ | None,None -> () in
    FStar.Classical.forall_intro keys;
    let one v : Lemma (N.found N.Server v u.events == produced v (t::ts)) =
      client base i i c.intended q.milestones v in
    FStar.Classical.forall_intro one;
    let view j : Lemma (N.client_view j u.events ==
        (match first j (t::ts) with Some r -> r.observed | None -> None)) =
      client_events base i j c.intended q.milestones;
      match first j ts,first i ts with | Some _,_ | None,Some _ | None,None -> () in
    FStar.Classical.forall_intro view;
    (match q.milestones with
     | [] -> ()
     | e::tl -> (match e with | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ ->
       sticky (N.record base i c.intended (Some e)) i c.intended tl));
    (match first i ts with | None | Some _ -> ())
