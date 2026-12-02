module Atlas.KeySchedule.ActiveAppNominationJoint

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Save = Atlas.KeySchedule.ActiveAppAcceptanceCut
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module Store = Atlas.KeySchedule.ActiveAppReportStore
module Tick = Atlas.KeySchedule.ActiveAppIssuingTick
module Pair = Atlas.KeySchedule.ActiveAppFreshPair
module RT = Atlas.KeySchedule.ActiveAppRevealTail
module RA = Atlas.KeySchedule.ActiveAppRevealAddress
module SR = Atlas.KeySchedule.ActiveAppSealedReveal
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module B = TLS.Components
module Core = TLS.Core
module E = SSProve.Stopped
module O = SSProve.Oracle
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module L = FStar.List.Tot
module FE = FStar.FunctionalExtensionality

type ticket = N.sid & Tick.pair

let redact (v:option Save.candidate) : option ticket =
  match v with | None -> None | Some (i,w) -> Some (i,Pick.addresses w)

let saved (#s:Type0) (j:nat) (st:T.state s) =
  if st.world.bad then None else redact (Save.frozen j st.past)

// Every fresh in-profile first acceptance so far, newest first, and the
// public addresses of their application keys.
let rec captures (#s:Type0) (ts:list (C.tick s)) : Tot (list Save.candidate) (decreases ts) =
  match ts with | [] -> [] | h::prior ->
    (match Save.capture h prior with | Some e -> e::captures prior | None -> captures prior)

let rec tickets (l:list Save.candidate) : list ticket =
  match l with | [] -> [] | (i,w)::t -> (i,Pick.addresses w)::tickets t

// The revealed tickets: sessions whose client address differs from the
// nominee's, which by RevealAddress are exactly the other sessions.
let rec reveal (c:Pair.client) (l:list ticket) : list RT.ticket =
  match l with | [] -> [] | (k,(c',s'))::t -> if c' = c then reveal c t else (k,c',s')::reveal c t

// Do not compare secret agreement records in the executable monitor.
// An unmatched first verification is charged to the authentication event.
type verification = | Outside | InProfile : N.point -> Tick.pair -> verification
type event = | Idle | Disclosure : N.point -> event
  | Accept : N.sid -> option N.point -> verification -> event
type monitor = { count:nat; seen:list N.sid; exposed:list N.point; ticket_at:option ticket; opened:list ticket }

let empty : monitor = {count=0;seen=[];exposed=[];ticket_at=None;opened=[]}

let entry (m:monitor) (i:N.sid) (intended:option N.point) (v:verification) : option ticket =
  match v with | Outside -> None | InProfile p pair ->
    if intended = Some p && not (L.mem p m.exposed) then Some (i,pair) else None

let advance_ticket (j:nat) (m:monitor) (event:event) : monitor =
  let next = {m with count=m.count+1} in match event with
  | Idle -> next
  | Disclosure p -> {next with exposed=p::m.exposed}
  | Accept i intended v ->
    if L.mem i m.seen then next else
    let t = entry m i intended v in
    {next with seen=i::m.seen;ticket_at=(if j=m.count then t else m.ticket_at);
      opened=(match t with | Some x -> x::m.opened | None -> m.opened)}

let base (h:N.history) (v:option ticket) (i:N.sid) : option (N.history & N.sid & Pair.client & Pair.server) =
  match v with | Some (id,(c,s)) -> if i = id then Some (h,i,c,s) else None | None -> None

let select (h:N.history) (m:monitor) (i:N.sid) : option Test.target =
  match m.ticket_at with | Some (id,(c,s)) -> if i = id then Some (h,i,c,s,reveal c m.opened) else None | None -> None

let nomination (a:N.adversary) (h:N.history) (m:monitor) : Test.prefix =
  O.sample (D.map (select h m) (a.nominate h))

let zero_queries (a:N.adversary) (h:N.history) (m:monitor) :
  Lemma (Q.bounded (nomination a h m) 0) =
  Atlas.KeySchedule.ActiveTrafficFinished.no_calls #Core.request #Core.response (D.map (select h m) (a.nominate h))

let agrees (#s:Type0) (j:nat) (st:T.state s) (i:N.sid) :
  Lemma (base st.world.public_log (saved j st) i == Test.head j st i) =
  Save.exact i j st.past;
  match Save.frozen j st.past,C.first i st.past with
  | None,_ | Some _,None -> ()
  | Some (id,w),Some r -> (match r.C.observed with | None | Some _ -> ())

type joint (s:Type0) = Test.joined s
let left_law (#s:Type0) (d:D.dist (joint s)) = D.map #(joint s) #(Store.terminal s) Test.native_end d
let right_law (#s:Type0) (d:D.dist (joint s)) = D.map #(joint s) #Test.real_end Test.core_end d
let ends (#s:Type0) (st:T.state s) (m:monitor) (db:B.state) (i:N.sid) : joint s =
  (st,i),E.Normal (select st.world.public_log m i,db)

private let rec marginals (#s:Type0) (st:T.state s) (m:monitor) (db:B.state)
  (d:D.dist N.sid) (step:E.handler Core.request Core.response B.state) :
  Lemma (ensures (let z = D.map (ends st m db) d in
    left_law z == D.map (fun i -> st,i) d /\
    right_law z == E.run (O.sample #Core.request #Core.response (D.map (select st.world.public_log m) d)) step db))
    (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> marginals st m db l step; marginals st m db r step | _ -> ()

open FStar.Real
module Plan = Atlas.KeySchedule.Plan
module Bind = Atlas.KeySchedule.ActiveAppPlanBind

type view = N.history & monitor
type boundary (s:Type0) = T.state s & E.result (view & B.state)

let finish (a:N.adversary) (x:view) = nomination a (fst x) (snd x)

let stopped_end (#s:Type0) (st:T.state s) (i:N.sid) : joint s = (st,i),E.Win
let stopped (#s:Type0) (st:T.state s) (d:D.dist N.sid) = D.map (stopped_end st) d

private let rec stopped_laws (#s:Type0) (st:T.state s) (d:D.dist N.sid) (f:Test.real_end -> Tot real) :
  Lemma (ensures left_law (stopped st d) == D.map (fun i -> st,i) d /\
    D.expect (right_law (stopped st d)) f == D.expect d (fun _ -> f E.Win))
    (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> stopped_laws st l f; stopped_laws st r f | _ -> ()

private let compose (#x #y #v:Type0) (d:D.dist x) (k:x -> D.dist y) (p:y -> Tot v)
  (score:x -> Tot real) (obs:v -> Tot real) :
  Lemma (requires D.supported d (fun z -> D.expect (D.map p (k z)) obs == score z))
    (ensures D.expect (D.map p (D.bind d k)) obs == D.expect d score) =
  let f z = obs (p z) in
  D.expect_map_as (D.bind d k) p obs f; D.expect_bind d k f;
  FStar.Classical.forall_intro (fun z -> D.expect_map_as (k z) p obs f);
  D.supported_mono d (fun z -> D.expect (D.map p (k z)) obs == score z) (fun z -> D.expect (k z) f == score z);
  D.expect_supported_ext d (fun z -> D.expect (k z) f) score

private let project (#a #b:Type0) (law:D.dist a) (p:a -> Tot b) (d:D.dist b{D.equivalent (D.map p law) d})
  (f:b -> Tot real) : Lemma (D.expect law (fun z -> f (p z)) == D.expect d f) =
  eliminate forall (g:b -> Tot real). D.expect (D.map p law) g == D.expect d g with f;
  D.expect_map_as law p f (fun z -> f (p z))

module Ext = TLS.StateExtension
module Enc = Atlas.KeySchedule.Encoding

let ledger_for (#s:Type0) (track:N.agreement -> bool) (ts:list (C.tick s)) (db:B.state) =
  forall v. track v /\ C.produced v ts ==> Test.real_rows v db

let ledger (#s:Type0) (ts:list (C.tick s)) (db:B.state) = ledger_for (fun _ -> true) ts db

let initial (#s:Type0) () : Lemma (ledger #s [] B.initial) = ()

let emitted (#s:Type0) (v:N.agreement) (tick:C.tick s) =
  match tick with | C.Quiet _ -> false | C.Ran _ c _ _ _ q ->
    match c.side with | N.Client -> false | N.Server -> C.emits v q.milestones

let advance_for (#s:Type0) (track:N.agreement -> bool) (ts:list (C.tick s)) (tick:C.tick s) (before after:B.state) :
  Lemma (requires ledger_for track ts before /\ Ext.extends before after /\
    (forall v. track v /\ emitted v tick ==> Test.real_rows v after))
    (ensures ledger_for track (tick::ts) after) =
  let one (v:N.agreement) : Lemma (track v /\ C.produced v (tick::ts) ==> Test.real_rows v after) =
    if track v && C.produced v ts then (
      let c,s = Pick.addresses v in
      Ext.lookup before after TLS.Types.CAT c {TLS.Store.value=Enc.encode v.app.client_app;honest=true};
      Ext.lookup before after TLS.Types.SAT s {TLS.Store.value=Enc.encode v.app.server_app;honest=true})
    else match tick with | C.Quiet _ -> () | C.Ran _ cell _ _ _ _ -> match cell.side with | N.Client | N.Server -> () in
  FStar.Classical.forall_intro one

let advance (#s:Type0) (ts:list (C.tick s)) (tick:C.tick s) (before after:B.state) :
  Lemma (requires ledger ts before /\ Ext.extends before after /\
    (forall v. emitted v tick ==> Test.real_rows v after))
    (ensures ledger (tick::ts) after) =
  advance_for (fun _ -> true) ts tick before after

private let rec persists (#s:Type0) (v:N.agreement) (prior:list (C.tick s){C.produced v prior})
  (later:list (C.tick s)) : Lemma (ensures C.produced v (L.append later prior)) (decreases later) =
  match later with | [] -> () | h::tl -> persists v prior tl;
    match h with | C.Quiet _ -> () | C.Ran _ c _ _ _ _ -> match c.side with | N.Server | N.Client -> ()

// Spec-level facts about the captured sessions.
let pick (#s:Type0) (r:C.cut s) : option N.agreement =
  match r.observed with | None -> None | Some v ->
    if C.fresh r && r.intended = Some v.leaf_point && C.produced v r.prior then Some v else None

let named (#s:Type0) (ts:list (C.tick s)) (i:N.sid) : option N.agreement =
  match C.first i ts with | Some r -> pick r | None -> None

let nominated_named (#s:Type0) (st:T.state s) (i:N.sid) :
  Lemma (Pick.nominated st i == (if st.world.bad then None else named st.past i)) =
  match C.first i st.past with | None -> () | Some r -> (match r.observed with | None | Some _ -> ())

private let unique (#s:Type0) (h:C.tick s) (prior:list (C.tick s)) :
  Lemma (match Save.capture h prior with | None -> True | Some (i,v) ->
    C.first i prior == None /\ named (h::prior) i == Some v) =
  match h with | C.Quiet _ -> () | C.Ran id c _ _ _ q ->
    match C.first id prior with | Some _ -> () | None ->
    match C.here id h prior with | None -> () | Some r -> (match r.observed with | None | Some _ -> ())

private let rec captured (#s:Type0) (ts:list (C.tick s)) :
  Lemma (ensures forall e. L.mem e (captures ts) ==> named ts (fst e) == Some (snd e)) (decreases ts) =
  match ts with | [] -> () | h::prior ->
    captured prior; unique h prior;
    let old (e:Save.candidate) : Lemma (L.mem e (captures prior) ==> named (h::prior) (fst e) == Some (snd e)) =
      if L.mem e (captures prior) then (match C.first (fst e) prior with | None -> () | Some _ -> ()) in
    FStar.Classical.forall_intro old

let captured_first (#s:Type0) (ts:list (C.tick s)) (e:Save.candidate) :
  Lemma (requires L.mem e (captures ts))
    (ensures (match C.first (fst e) ts with | Some r -> r.C.observed == Some (snd e) | None -> False)) =
  captured ts; match C.first (fst e) ts with | None -> () | Some r -> (match r.C.observed with | None | Some _ -> ())

private let rec complete (#s:Type0) (ts:list (C.tick s)) (i:N.sid) :
  Lemma (ensures (match named ts i with | Some v -> L.mem (i,v) (captures ts) | None -> True)) (decreases ts) =
  match ts with | [] -> () | h::prior ->
    complete prior i; unique h prior;
    match C.first i prior with
    | Some _ -> (match Save.capture h prior with | None | Some _ -> ())
    | None -> match h with | C.Quiet _ -> () | C.Ran id c _ _ _ q ->
      if id <> i then () else match C.here id h prior with | None -> () | Some r -> (match r.observed with | None | Some _ -> ())

private let rec fewer (#s:Type0) (ts:list (C.tick s)) :
  Lemma (ensures L.length (captures ts) <= L.length ts) (decreases ts) =
  match ts with | [] -> () | h::prior -> fewer prior

let rec frozen_captured (#s:Type0) (j:nat) (ts:list (C.tick s)) :
  Lemma (ensures (match Save.frozen j ts with | Some e -> L.mem e (captures ts) | None -> True)) (decreases ts) =
  match ts with | [] -> () | h::prior -> frozen_captured j prior

let produced_named (#s:Type0) (ts:list (C.tick s)) (i:N.sid) (w:N.agreement) :
  Lemma (requires named ts i == Some w) (ensures C.produced w ts) =
  let Some r = C.first i ts in
  C.original i ts r;
  eliminate exists future tick. ts == L.append future (tick::r.prior) /\ C.first i r.prior == None /\
    C.here i tick r.prior == Some r with (persists w r.prior [tick]; persists w (tick::r.prior) future)

// Every captured session in the list is nominated and keyed in the store.
let masked (#s:Type0) (st:T.state s) (vi:N.agreement) (k:N.sid) : option N.app_keys =
  match Pick.nominated st k with | Some vk -> if N.same_session vi vk then None else Some vk.app | None -> None

let rec has (l:list Save.candidate) (k:N.sid) : bool =
  match l with | [] -> false | (k',_)::t -> k' = k || has t k

let all_named (#s:Type0) (st:T.state s) (l:list Save.candidate) =
  forall e. L.mem e l ==> Pick.nominated st (fst e) == Some (snd e)

private let rec shape (vi:N.agreement) (l:list Save.candidate) :
  Lemma (ensures (let c,s = Pick.addresses vi in let rs = reveal c (tickets l) in
    L.length rs <= L.length l /\ L.for_all (SR.apart c s) (RT.flat rs))) (decreases l) =
  match l with | [] -> () | (k,w)::t -> shape vi t; RA.addresses vi w

private let rec rows (#s:Type0) (st:T.state s) (c:Pair.client) (l:list Save.candidate) (db:B.state) :
  Lemma (requires forall e. L.mem e l ==> Pick.nominated st (fst e) == Some (snd e) /\ Test.real_rows (snd e) db)
    (ensures Test.ticket_rows st (reveal c (tickets l)) db) (decreases l) =
  match l with | [] -> () | (k,w)::t -> rows st c t db

private let rec keyed (#s:Type0) (st:T.state s) (vi:N.agreement) (l:list Save.candidate) :
  Lemma (requires all_named st l)
    (ensures (let rs = reveal (fst (Pick.addresses vi)) (tickets l) in
      Some? (Test.known st rs) /\
      (forall k. RT.find (Some?.v (Test.known st rs)) k == (if has l k then masked st vi k else None)))) (decreases l) =
  match l with | [] -> () | (k,w)::t ->
    keyed st vi t; RA.addresses vi w;
    let c = fst (Pick.addresses vi) in let c',s' = Pick.addresses w in
    let rt = reveal c (tickets t) in let Some mt = Test.known st rt in
    assert (Pick.nominated st k == Some w);
    assert (tickets l == (k,(c',s'))::tickets t);
    if c' = c then (
      assert (reveal c (tickets l) == rt);
      assert (masked st vi k == None))
    else (
      assert (reveal c (tickets l) == (k,c',s')::rt);
      assert (Test.known st ((k,c',s')::rt) == Some ((k,w.N.app)::mt));
      assert (masked st vi k == Some w.N.app))

private let revealed_masked (#s:Type0) (st:T.state s) (i:N.sid) (vi:N.agreement) :
  Lemma (requires Pick.nominated st i == Some vi) (ensures forall k. N.revealed_at st.world i k == masked st vi k) =
  let one (k:N.sid) : Lemma (N.revealed_at st.world i k == masked st vi k) =
    Pick.eligible st k; Pick.eligible st i;
    match C.first k st.past with | None -> () | Some r -> (match r.C.observed with | None | Some _ -> ()) in
  FStar.Classical.forall_intro one

private let rec has_mem (l:list Save.candidate) (k:N.sid) (v:N.agreement) :
  Lemma (requires L.mem (k,v) l) (ensures has l k) =
  match l with | [] -> () | e::t -> if e = (k,v) then () else has_mem t k v

let ticketed (#s:Type0) (cap:nat) (st:T.state s) (i:N.sid) (vi:N.agreement) (db:B.state) :
  Lemma (requires Pick.nominated st i == Some vi /\ L.length st.past <= cap /\
    (forall e. L.mem e (captures st.past) ==> Test.real_rows (snd e) db))
    (ensures (let c,s = Pick.addresses vi in Test.tickets_ok cap st i c s (reveal c (tickets (captures st.past))) db)) =
  let l = captures st.past in let c,s = Pick.addresses vi in let rs = reveal c (tickets l) in
  captured st.past; fewer st.past;
  let named_ok (e:Save.candidate) : Lemma (L.mem e l ==> Pick.nominated st (fst e) == Some (snd e)) =
    nominated_named st (fst e) in
  FStar.Classical.forall_intro named_ok;
  shape vi l; rows st c l db; keyed st vi l; revealed_masked st i vi;
  let m = Some?.v (Test.known st rs) in
  let ext (k:N.sid) : Lemma (RT.find m k == N.revealed_at st.world i k) =
    complete st.past k; nominated_named st k;
    match Pick.nominated st k with | None -> () | Some vk -> has_mem l k vk in
  FStar.Classical.forall_intro ext;
  FE.extensionality N.sid (fun _ -> option N.app_keys) (RT.rebuild m) (N.revealed st.world i)

let rec for_all_mem (#a:eqtype) (f:a -> bool) (l:list a) :
  Lemma (ensures L.for_all f l <==> (forall x. L.mem x l ==> f x)) (decreases l) =
  match l with | [] -> () | _::t -> for_all_mem f t

let tracked_entry (track:N.agreement -> bool) (e:Save.candidate) : bool = track (snd e)

// The nominee and every captured session are tracked, and the run is
// short enough for the reveal capacity.
let covered (#s:Type0) (track:N.agreement -> bool) (cap:nat) (j:nat) (st:T.state s) : bool =
  match Save.frozen j st.past with
  | Some _ -> L.length st.past <= cap && L.for_all (tracked_entry track) (captures st.past)
  | None -> true

let event_of (#s:Type0) (tick:C.tick s) =
  match tick with | C.Quiet None -> Idle | C.Quiet (Some p) -> Disclosure p
  | C.Ran i c _ _ _ q -> match c.side with | N.Server -> Idle
    | N.Client -> match q.milestones with | [] -> Idle
      | N.VerifiedOutsideProfile _::_ -> Accept i c.intended Outside
      | N.VerifiedServerFinished w::_ -> Accept i c.intended (InProfile w.leaf_point (Pick.addresses w))

let rec monitor_at (#s:Type0) (j:nat) (ts:list (C.tick s)) : Tot monitor (decreases ts) =
  match ts with | [] -> empty | h::prior -> advance_ticket j (monitor_at j prior) (event_of h)

private let head (#s:Type0) (i:N.sid) (h:C.tick s) (prior:list (C.tick s)) :
  Lemma ((match event_of h with | Accept id _ _ -> i = id | _ -> false) == Some? (C.here i h prior)) =
  match h with | C.Quiet _ -> () | C.Ran id c _ _ _ q -> match c.side with | N.Server -> ()
    | N.Client -> match q.milestones with | [] | N.VerifiedOutsideProfile _::_ | N.VerifiedServerFinished _::_ -> ()

let rec history (#s:Type0) (j:nat) (ts:list (C.tick s)) :
  Lemma (ensures (let m = monitor_at j ts in m.count == L.length ts /\ m.exposed == C.leaks ts /\
    (forall i. L.mem i m.seen == Some? (C.first i ts)) /\ (j >= m.count ==> None? m.ticket_at))) (decreases ts) =
  match ts with | [] -> () | h::prior ->
    history j prior;
    let m = monitor_at j prior in let ev = event_of h in
    (match h with | C.Quiet None | C.Quiet (Some _) -> () | C.Ran _ c _ _ _ q ->
      match c.side with | N.Server -> () | N.Client -> match q.milestones with
      | [] | N.VerifiedOutsideProfile _::_ | N.VerifiedServerFinished _::_ -> ());
    let one (i:N.sid) : Lemma (L.mem i (advance_ticket j m ev).seen == Some? (C.first i (h::prior))) =
      head i h prior; match ev with | Idle | Disclosure _ | Accept _ _ _ -> () in
    FStar.Classical.forall_intro one

private let first_unmatched (#s:Type0) (i:N.sid) (ts:list (C.tick s)) =
  C.failed (C.first i ts)

private let rec authentic (#s:Type0) (j:nat) (ts:list (C.tick s)) :
  Lemma (requires (forall i. not (first_unmatched i ts)))
    (ensures (monitor_at j ts).ticket_at == redact (Save.frozen j ts) /\
      (monitor_at j ts).opened == tickets (captures ts)) (decreases ts) =
  match ts with | [] -> () | h::prior ->
    let clean (i:N.sid) : Lemma (not (first_unmatched i prior)) =
      match C.first i prior with | None | Some _ -> () in
    FStar.Classical.forall_intro clean; authentic j prior; history j prior;
    match h with | C.Quiet None | C.Quiet (Some _) -> () | C.Ran id c _ _ _ q ->
      match c.side with | N.Server -> () | N.Client ->
      match q.milestones with | [] | N.VerifiedOutsideProfile _::_ -> ()
      | N.VerifiedServerFinished w::_ ->
        eliminate forall i. not (first_unmatched i (h::prior)) with id;
        match C.first id prior with | None | Some _ -> ()

let authenticated_ticket (#s:Type0) (j:nat) (st:T.state s{not st.world.bad}) :
  Lemma ((monitor_at j st.past).ticket_at == saved j st /\
    (monitor_at j st.past).opened == tickets (captures st.past)) =
  let one (i:N.sid) : Lemma (not (first_unmatched i st.past)) =
    assert (not (C.failed (C.first i st.past))) in
  FStar.Classical.forall_intro one; authentic j st.past

let online_view (#s:Type0) (j:nat) (st:T.state s) : view =
  st.world.public_log,monitor_at j st.past

let online_end (#s:Type0) (j:nat) (st:T.state s) (db:B.state) (i:N.sid) : joint s =
  ends st (snd (online_view j st)) db i

let online_draw (#s:Type0) (a:N.adversary) (j:nat) (st:T.state s) (db:B.state) =
  D.map (online_end j st db) (a.nominate st.world.public_log)

let outside (#s:Type0) (track:N.agreement -> bool) (cap:nat) (j:nat) (st:T.state s) =
  st.world.bad || not (covered track cap j st)

private let corresponding (#s:Type0) (track:N.agreement -> bool) (cap:nat) (j:nat) (st:T.state s)
  (db:B.state{ledger_for track st.past db}) (i:N.sid) :
  Lemma (requires not (outside track cap j st))
    (ensures Test.corresponds cap j (st,i) (E.Normal (select st.world.public_log (monitor_at j st.past) i,db))) =
  authenticated_ticket j st; agrees j st i;
  match Pick.nominated st i with
  | None -> ()
  | Some vi -> if Index.index st i = Some j then (
      let Some e = Save.frozen j st.past in
      let l = captures st.past in
      for_all_mem (tracked_entry track) l; captured st.past;
      let row (e:Save.candidate) : Lemma (L.mem e l ==> Test.real_rows (snd e) db) =
        if L.mem e l then produced_named st.past (fst e) (snd e) in
      FStar.Classical.forall_intro row;
      nominated_named st i; complete st.past i;
      ticketed cap st i vi db)

let scoped_terminal (#s:Type0) (track:N.agreement -> bool) (cap:nat) (a:N.adversary) (j:nat) (st:T.state s)
  (db:B.state{ledger_for track st.past db}) (step:E.handler Core.request Core.response B.state) :
  Lemma (let z = online_draw a j st db in
    left_law z == Store.named a st /\ right_law z == E.run (finish a (online_view j st)) step db /\
    D.supported z (fun out -> not (outside track cap j (fst (Test.native_end out))) ==>
      Test.corresponds cap j (Test.native_end out) (Test.core_end out))) =
  let h = st.world.public_log in let d = a.nominate h in
  assert (left_law (online_draw a j st db) == Store.named a st /\
    right_law (online_draw a j st db) == E.run (finish a (online_view j st)) step db)
    by (FStar.Tactics.apply_lemma (quote (marginals st (snd (online_view j st)) db (a.nominate st.world.public_log) step)));
  [@@FStar.Attributes.inline_let_vc] let ok (out:joint s) = not (outside track cap j (fst (Test.native_end out))) ==>
    Test.corresponds cap j (Test.native_end out) (Test.core_end out) in
  let each (i:N.sid) : Lemma (ok (online_end j st db i)) =
    if not (outside track cap j st) then corresponding track cap j st db i in
  FStar.Classical.forall_intro each; D.supported_all d (fun i -> ok (online_end j st db i));
  D.supported_map d (online_end j st db) ok

type tracking (s:Type0) = T.state s -> N.agreement -> bool
let excluded (#s:Type0) (track:tracking s) (cap:nat) (j:nat) (st:T.state s) = outside (track st) cap j st

let monitored (#s:Type0) (track:tracking s) (j:nat) (z:boundary s) =
  match snd z with | E.Win -> True
  | E.Normal (v,db) -> v == online_view j (fst z) /\ ledger_for (track (fst z)) (fst z).past db

let online_extend (#s:Type0) (a:N.adversary) (j:nat) (z:boundary s) : D.dist (joint s) =
  let st,out = z in match out with | E.Normal (_,db) -> online_draw a j st db
  | E.Win -> stopped st (a.nominate st.world.public_log)

let exception_at (#s:Type0) (track:tracking s) (cap:nat) (j:nat) (out:joint s) =
  let (st,i),core = out in excluded track cap j st || (E.Win? core && Some? (Test.head j st i))

let trace (#s:Type0) (track:tracking s) (cap:nat) (a:N.adversary) (j:nat) (law:D.dist (boundary s)) : Test.trace s (joint s) =
  {Test.law=D.bind law (online_extend a j); native=Test.native_end; core=Test.core_end; bad=exception_at track cap j}

let eligible_draw (#s:Type0) (a:N.adversary) (j:nat) (st:T.state s) =
  D.probability (a.nominate st.world.public_log) (fun i -> Some? (Test.head j st i))

let residual (#s:Type0) (track:tracking s) (cap:nat) (a:N.adversary) (j:nat) (z:boundary s) =
  match z with | (st,E.Win) -> if excluded track cap j st then 0.0R else eligible_draw a j st | _ -> 0.0R

let leaf_cost (#s:Type0) (track:tracking s) (cap:nat) (a:N.adversary) (j:nat) (z:boundary s) :
  Lemma (D.probability (online_extend a j z) (exception_at track cap j) ==
    D.indicator (excluded track cap j) (fst z) +. residual track cap a j z) =
  [@@FStar.Attributes.inline_let_vc] let obs = D.indicator (exception_at #s track cap j) in
  match z with
  | (st,E.Normal (_,db)) ->
    [@@FStar.Attributes.inline_let_vc] let emit = online_end j st db in let bad = excluded track cap j st in
    [@@FStar.Attributes.inline_let_vc] let d = a.nominate st.world.public_log in
    assert (online_extend a j z == D.map emit d);
    assert (residual track cap a j z == 0.0R);
    D.expect_map_as d emit obs (fun _ -> if bad then 1.0R else 0.0R);
    Atlas.KeySchedule.EntropyFactor.constant d (if bad then 1.0R else 0.0R)
  | (st,E.Win) ->
    [@@FStar.Attributes.inline_let_vc] let emit = stopped_end st in let bad = excluded track cap j st in
    [@@FStar.Attributes.inline_let_vc] let d = a.nominate st.world.public_log in
    assert (online_extend a j z == D.map emit d);
    if bad then (D.expect_map_as d emit obs (fun _ -> 1.0R); Atlas.KeySchedule.EntropyFactor.constant d 1.0R)
    else (
      assert (residual track cap a j z == eligible_draw a j st);
      assert (eligible_draw a j st == D.probability d (fun i -> Some? (Test.head j st i))) by (FStar.Tactics.trefl ());
      assert (D.indicator (excluded track cap j) (fst z) == 0.0R);
      D.expect_map_as d emit obs (D.indicator (fun i -> Some? (Test.head j st i)));
      assert (D.probability (online_extend a j z) (exception_at track cap j) == residual track cap a j z))

let exception_mass (#s:Type0) (track:tracking s) (cap:nat) (a:N.adversary) (j:nat) (law:D.dist (boundary s))
  (play:D.dist (T.state s){D.equivalent (D.map fst law) play}) :
  Lemma (let v = trace track cap a j law in D.probability v.law v.bad ==
    D.probability play (excluded track cap j) +. D.expect law (residual track cap a j)) =
  [@@FStar.Attributes.inline_let_vc] let k = online_extend #s a j in
  [@@FStar.Attributes.inline_let_vc] let obs = D.indicator (exception_at #s track cap j) in
  [@@FStar.Attributes.inline_let_vc] let f = D.indicator (excluded #s track cap j) in
  [@@FStar.Attributes.inline_let_vc] let g (z:boundary s) = f (fst z) in let h = residual #s track cap a j in
  FStar.Classical.forall_intro (leaf_cost #s track cap a j);
  D.expect_bind law k obs; D.expect_ext law (fun z -> D.expect (k z) obs) (fun z -> g z +. h z);
  D.expect_add law g h; project law fst play f;
  assert (D.probability (trace track cap a j law).law (trace track cap a j law).bad == D.expect (D.bind law k) obs)
    by (FStar.Tactics.trefl ());
  assert (D.probability play (excluded track cap j) == D.expect play f) by (FStar.Tactics.trefl ());
  assert (D.expect law g == D.expect play f) by (FStar.Tactics.apply_lemma (quote (project law fst play f)))

let online_laws (#s:Type0) (track:tracking s) (cap:nat) (a:N.adversary) (j:nat) (z:boundary s{monitored track j z})
  (step:E.handler Core.request Core.response B.state) (f:Test.real_end -> Tot real) :
  Lemma (let d = online_extend a j z in left_law d == Store.named a (fst z) /\
    D.expect (right_law d) f == Bind.scored (finish a) step f (snd z) /\
    D.supported d (fun out -> not (exception_at track cap j out) ==> Test.corresponds cap j (Test.native_end out) (Test.core_end out))) =
  [@@FStar.Attributes.inline_let_vc] let ok (out:joint s) = not (exception_at track cap j out) ==>
    Test.corresponds cap j (Test.native_end out) (Test.core_end out) in
  match z with
  | (st,E.Normal (v,db)) ->
    scoped_terminal (track st) cap a j st db step;
    [@@FStar.Attributes.inline_let_vc] let emit = online_end j st db in
    [@@FStar.Attributes.inline_let_vc] let d = a.nominate st.world.public_log in
    assert (online_draw a j st db == D.map emit d) by (FStar.Tactics.trefl ());
    [@@FStar.Attributes.inline_let_vc] let same (out:joint s) = fst (Test.native_end out) == st in
    D.supported_all d (fun i -> same (emit i));
    D.supported_map d emit same;
    assert (D.supported (online_draw a j st db) same) by (FStar.Tactics.apply_lemma (quote (D.supported_map d emit same)));
    D.supported_conj (online_draw a j st db) same
      (fun out -> not (outside (track st) cap j (fst (Test.native_end out))) ==> Test.corresponds cap j (Test.native_end out) (Test.core_end out));
    D.supported_mono (online_draw a j st db)
      (fun out -> fst (Test.native_end out) == st /\ (not (outside (track st) cap j (fst (Test.native_end out))) ==>
        Test.corresponds cap j (Test.native_end out) (Test.core_end out))) ok
  | (st,E.Win) ->
    [@@FStar.Attributes.inline_let_vc] let d = a.nominate st.world.public_log in
    [@@FStar.Attributes.inline_let_vc] let emit = stopped_end st in let one (i:N.sid) : Lemma (ok (emit i)) = () in
    FStar.Classical.forall_intro one; D.supported_all d (fun i -> ok (emit i)); D.supported_map d emit ok;
    stopped_laws st d f; Atlas.KeySchedule.EntropyFactor.constant d (f E.Win);
    assert (online_extend a j z == D.map emit d);
    assert (Bind.scored (finish a) step f (E.Win #(view & B.state)) == f E.Win) by (FStar.Tactics.trefl ())

let charged_simulation (#s #u:Type0) (track:tracking s) (r:Test.reduction u) (j:nat)
  (prefix:O.code Core.request Core.response view) (play:D.dist (T.state s)) (law:D.dist (boundary s)) :
  Lemma (requires D.supported law (monitored track j) /\ D.equivalent (D.map fst law) play /\
    D.equivalent (D.map snd law) (E.run prefix (Plan.checked_handler r.pr r.parse r.dh) B.initial) /\
    O.bind r.before r.after == O.bind prefix (finish r.adversary))
    (ensures Test.coupled play j r (trace track r.reveals r.adversary j law)) =
  [@@FStar.Attributes.inline_let_vc] let a = r.adversary in let step = Plan.checked_handler r.pr r.parse r.dh in
  [@@FStar.Attributes.inline_let_vc] let cap = r.reveals in
  [@@FStar.Attributes.inline_let_vc] let k = online_extend #s a j in
  [@@FStar.Attributes.inline_let_vc] let good = monitored #s track j in
  [@@FStar.Attributes.inline_let_vc] let ok (out:joint s) = not (exception_at track cap j out) ==>
    Test.corresponds cap j (Test.native_end out) (Test.core_end out) in
  let support (z:boundary s) : Lemma (good z ==> D.supported (k z) ok) =
    if good z then online_laws track cap a j z step (fun _ -> 0.0R) in
  FStar.Classical.forall_intro support; D.supported_mono law good (fun z -> D.supported (k z) ok);
  D.supported_bind law k ok;
  let left (obs:Store.terminal s -> Tot real) :
    Lemma (D.expect (D.map Test.native_end (D.bind law k)) obs == D.expect (Test.native_prefix play a) obs) =
    let g (st:T.state s) = D.expect (Store.named a st) obs in
    let each (z:boundary s) : Lemma (good z ==> D.expect (D.map Test.native_end (k z)) obs == g (fst z)) =
      if good z then online_laws track cap a j z step (fun _ -> 0.0R) in
    FStar.Classical.forall_intro each;
    D.supported_mono law good (fun z -> D.expect (D.map Test.native_end (k z)) obs == g (fst z));
    compose law k Test.native_end (fun z -> g (fst z)) obs;
    project law fst play g; D.expect_bind play (Store.named a) obs in
  let right (obs:Test.real_end -> Tot real) :
    Lemma (D.expect (D.map Test.core_end (D.bind law k)) obs == D.expect (Test.checked_prefix r.pr r.dh r.parse (O.bind r.before r.after)) obs) =
    let g = Bind.scored (finish a) step obs in
    let each (z:boundary s) : Lemma (good z ==> D.expect (D.map Test.core_end (k z)) obs == g (snd z)) =
      if good z then online_laws track cap a j z step obs in
    FStar.Classical.forall_intro each;
    D.supported_mono law good (fun z -> D.expect (D.map Test.core_end (k z)) obs == g (snd z));
    compose law k Test.core_end (fun z -> g (snd z)) obs;
    project law snd (E.run prefix step B.initial) g; Bind.bound_run prefix (finish a) step B.initial obs in
  assert (Test.coupled play j r (trace track cap a j law)) by
    (FStar.Tactics.norm [delta_only [`%Test.coupled; `%trace; `%D.equivalent]; iota; zeta];
     FStar.Tactics.split (); FStar.Tactics.split ();
     FStar.Tactics.apply_lemma (quote (FStar.Classical.forall_intro left));
     FStar.Tactics.apply_lemma (quote (FStar.Classical.forall_intro right));
     FStar.Tactics.apply_lemma (quote (D.supported_bind law k ok)))
