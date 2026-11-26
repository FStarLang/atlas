module Atlas.KeySchedule.ActiveAppIssuingTick

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module A = Atlas.KeySchedule.ActiveAppFreshPair
module L = FStar.List.Tot

type pair = A.client & A.server
type position = nat & N.sid

// Multiple sessions may report the same addresses. Search by addresses,
// not by session identity, private key bytes, or matching agreement record.
let rec reports (#r:N.role) (p:pair) (ms:list (N.milestone r)) : Tot bool (decreases ms) =
  match ms with
  | [] -> false
  | N.ProducedServerFinished v::tl -> Pick.addresses v = p || reports p tl
  | N.VerifiedServerFinished v::tl -> Pick.addresses v = p || reports p tl
  | N.VerifiedClientFinished::tl -> reports p tl
  | N.VerifiedOutsideProfile _::tl -> reports p tl

let report (#s:Type0) (p:pair) (h:C.tick s) =
  match h with | C.Quiet _ -> None | C.Ran id _ _ _ _ q ->
    if reports p q.milestones then Some id else None

private let insert (p:pair) (xs:list pair) = if L.mem p xs then xs else p::xs

let rec addresses (#r:N.role) (ms:list (N.milestone r)) : Tot (list pair) (decreases ms) =
  match ms with | [] -> []
  | N.ProducedServerFinished v::tl -> insert (Pick.addresses v) (addresses tl)
  | N.VerifiedServerFinished v::tl -> insert (Pick.addresses v) (addresses tl)
  | N.VerifiedClientFinished::tl -> addresses tl
  | N.VerifiedOutsideProfile _::tl -> addresses tl

let rec enumeration (#r:N.role) (ms:list (N.milestone r)) (p:pair) :
  Lemma (L.noRepeats (addresses ms) /\ (reports p ms <==> L.mem p (addresses ms))) (decreases ms) =
  match ms with | [] -> ()
  | N.ProducedServerFinished _::tl -> enumeration tl p
  | N.VerifiedServerFinished _::tl -> enumeration tl p
  | N.VerifiedClientFinished::tl -> enumeration tl p
  | N.VerifiedOutsideProfile _::tl -> enumeration tl p

let rec first (#s:Type0) (p:pair) (ts:list (C.tick s)) : Tot (option position) (decreases ts) =
  match ts with | [] -> None | h::prior ->
    match first p prior with | Some pos -> Some pos | None ->
    match report p h with | Some id -> Some (L.length prior,id) | None -> None

private let rec unseen (#s:Type0) (ts:list (C.tick s)) (xs:list pair) : Tot (list pair) (decreases xs) =
  match xs with | [] -> [] | p::tl ->
    if None? (first p ts) then p::unseen ts tl else unseen ts tl

private let rec members (#s:Type0) (ts:list (C.tick s)) (xs:list pair) (p:pair) :
  Lemma (L.mem p (unseen ts xs) <==> (L.mem p xs /\ None? (first p ts))) (decreases xs) =
  match xs with | [] -> () | _::tl -> members ts tl p

private let rec unique (#s:Type0) (ts:list (C.tick s)) (xs:list pair{L.noRepeats xs}) :
  Lemma (L.noRepeats (unseen ts xs)) (decreases xs) =
  match xs with | [] -> () | p::tl -> members ts tl p; unique ts tl

let new_pairs (#s:Type0) (h:C.tick s) (prior:list (C.tick s)) : list pair =
  match h with | C.Quiet _ -> [] | C.Ran _ _ _ _ _ q -> unseen prior (addresses q.milestones)

let new_at (#s:Type0) (p:pair) (h:C.tick s) (prior:list (C.tick s)) :
  Lemma (L.noRepeats (new_pairs h prior) /\
    (L.mem p (new_pairs h prior) <==> (Some? (report p h) /\ None? (first p prior)))) =
  match h with | C.Quiet _ -> () | C.Ran _ _ _ _ _ q ->
    enumeration q.milestones p; members prior (addresses q.milestones) p; unique prior (addresses q.milestones)

private let rec emitted (v:N.agreement) (ms:list (N.milestone N.Server)) :
  Lemma (requires C.emits v ms) (ensures reports (Pick.addresses v) ms) (decreases ms) =
  match ms with | [] -> () | N.ProducedServerFinished w::tl -> if w <> v then emitted v tl
  | N.VerifiedClientFinished::tl -> emitted v tl

let rec bounded (#s:Type0) (p:pair) (ts:list (C.tick s)) :
  Lemma (match first p ts with | None -> True | Some (j,_) -> j < L.length ts) (decreases ts) =
  match ts with | [] -> () | h::prior -> bounded p prior;
    match first p prior,report p h with | None,Some _ | _,_ -> ()

let rec produced (#s:Type0) (v:N.agreement) (ts:list (C.tick s)) :
  Lemma (requires C.produced v ts) (ensures Some? (first (Pick.addresses v) ts)) (decreases ts) =
  match ts with | [] -> () | h::prior ->
    if C.produced v prior then produced v prior else
    match h with | C.Quiet _ -> () | C.Ran id c _ _ _ q ->
    match c.side with | N.Client -> () | N.Server -> emitted v q.milestones

let rec stable (#s:Type0) (p:pair) (prior:list (C.tick s){Some? (first p prior)}) (future:list (C.tick s)) :
  Lemma (first p (L.append future prior) == first p prior) (decreases future) =
  match future with | [] -> () | _::tl -> stable p prior tl

let rec locate (#s:Type0) (p:pair) (ts:list (C.tick s)) (j id:nat) :
  Lemma (requires first p ts == Some (j,id))
    (ensures exists before h after. ts == L.append after (h::before) /\ L.length before == j /\
      first p before == None /\ report p h == Some id) (decreases ts) =
  match ts with | [] -> () | h::prior -> match first p prior with
  | None -> let Some _ = report p h in
    introduce exists before tick after. ts == L.append after (tick::before) /\ L.length before == j /\
      first p before == None /\ report p tick == Some id with prior h [] and ()
  | Some _ -> locate p prior j id;
    eliminate exists before tick after. prior == L.append after (tick::before) /\ L.length before == j /\
      first p before == None /\ report p tick == Some id
    with (introduce exists b t a. ts == L.append a (t::b) /\ L.length b == j /\
      first p b == None /\ report p t == Some id with before tick (h::after) and ())

let nomination (#s:Type0) (st:T.state s) (client:N.sid) (v:N.agreement{Pick.nominated st client == Some v}) :
  Lemma (let p = Pick.addresses v in match first p st.past,Index.index st client with
    | Some (j,_),Some k -> j < k | _ -> False) =
  let Some r = C.first client st.past in
  assert (C.produced v r.prior);
  let p = Pick.addresses v in produced v r.prior; bounded p r.prior;
  C.original client st.past r;
  eliminate exists future h. st.past == L.append future (h::r.prior) /\ C.first client r.prior == None /\
    C.here client h r.prior == Some r with (
    stable p r.prior [h];
    stable p (h::r.prior) future)
