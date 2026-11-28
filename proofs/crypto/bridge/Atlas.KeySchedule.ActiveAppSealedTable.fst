module Atlas.KeySchedule.ActiveAppSealedTable

// Bookkeeping for deferred application keys. An assignment lists the
// hidden 256-bit CAT/SAT addresses, oldest first, with their deferred
// values. The real store contains those entries; the erased store omits
// them. Clean means no value of the assignment equals another value in the
// same log, which is exactly when the real collision check passes.

open TLS.Types
module KS = Atlas.KeySchedule.ActiveAppKeyStream
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module F = TLS.OutputFunctionality
module K = TLS.Store
module H = TLS.Handles
module L = TLS.Log
module S = TLS.Secrets
module D = SSProve.Distribution
module E = SSProve.Stopped
module N = TLS.Dependencies
module List = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

type assignment = list (H.output_handle & S.secret)

let rec hides (asg:assignment) (j:H.raw) : bool =
  match asg with | [] -> false | p::t -> fst p = j || hides t j

let rec hidden_value (n:name) (asg:assignment) (v:S.secret) : bool =
  match asg with | [] -> false | p::t -> (H.name_of (fst p) = n && snd p = v) || hidden_value n t v

let rec has (#n:name) (v:S.secret) (es:list (L.entry n)) : bool =
  match es with | [] -> false | e::t -> e.L.value = v || has v t

let rec strip (#n:name) (asg:assignment) (es:list (L.entry n)) : list (L.entry n) =
  match es with | [] -> [] | e::t -> if hides asg e.L.source then strip asg t else e::strip asg t

let rec hides_mem (asg:assignment) (j:H.raw) :
  Lemma (ensures hides asg j <==> (exists p. List.mem p asg /\ fst p == j)) (decreases asg) =
  match asg with | [] -> () | _::t -> hides_mem t j

let rec hidden_value_mem (n:name) (asg:assignment) (v:S.secret) :
  Lemma (ensures hidden_value n asg v <==> (exists p. List.mem p asg /\ H.name_of (fst p) == n /\ snd p == v)) (decreases asg) =
  match asg with | [] -> () | _::t -> hidden_value_mem n t v

let rec has_mem (#n:name) (v:S.secret) (es:list (L.entry n)) :
  Lemma (ensures has v es <==> (exists (e:L.entry n). List.mem e es /\ e.L.value == v)) (decreases es) =
  match es with | [] -> () | _::t -> has_mem v t

let rec strip_mem (#n:name) (asg:assignment) (es:list (L.entry n)) (e:L.entry n) :
  Lemma (ensures List.mem e (strip asg es) <==> List.mem e es /\ not (hides asg e.L.source)) (decreases es) =
  match es with | [] -> () | _::t -> strip_mem asg t e

let rec strip_remove (#n:name) (asg:assignment) (j:H.raw) (es:list (L.entry n)) :
  Lemma (ensures L.remove j (strip asg es) == strip asg (L.remove j es)) (decreases es) =
  match es with | [] -> () | _::t -> strip_remove asg j t

let rec strip_lookup (#n:name) (asg:assignment) (j:H.raw) (es:list (L.entry n)) :
  Lemma (requires not (hides asg j)) (ensures L.lookup j (strip asg es) == L.lookup j es) (decreases es) =
  match es with | [] -> () | _::t -> strip_lookup asg j t

let rec hides_snoc (asg:assignment) (p:H.output_handle & S.secret) (j:H.raw) :
  Lemma (ensures hides (asg @ [p]) j == (hides asg j || fst p = j)) (decreases asg) =
  match asg with | [] -> () | _::t -> hides_snoc t p j

let rec hidden_value_snoc (n:name) (asg:assignment) (p:H.output_handle & S.secret) (v:S.secret) :
  Lemma (ensures hidden_value n (asg @ [p]) v == (hidden_value n asg v || (H.name_of (fst p) = n && snd p = v))) (decreases asg) =
  match asg with | [] -> () | _::t -> hidden_value_snoc n t p v

let rec absent (#n:name) (j:H.raw) (es:list (L.entry n)) :
  Lemma (requires L.lookup j es == None)
    (ensures L.remove j es == es /\ (forall (e:L.entry n). List.mem e es ==> e.L.source <> j)) (decreases es) =
  match es with | [] -> () | _::t -> absent j t

let rec strip_other (#n:name) (asg:assignment) (p:H.output_handle & S.secret) (es:list (L.entry n)) :
  Lemma (requires forall (e:L.entry n). List.mem e es ==> e.L.source <> fst p)
    (ensures strip (asg @ [p]) es == strip asg es) (decreases es) =
  match es with | [] -> () | e::t -> hides_snoc asg p e.L.source; strip_other asg p t

let rec collision_has (#n:name) (level:nat) (hon:bool) (v:S.secret) (es:list (L.entry n)) :
  Lemma (ensures L.collision_action L.F level hon v es == (if has v es then L.Abort else L.Allow)) (decreases es) =
  match es with | [] -> () | _::t -> collision_has level hon v t

let entry (#n:name) (j:L.named_handle n) (hon:bool) (v:S.secret) : L.entry n =
  {L.source=j;target=j;honest=hon;value=v}

let inserted (#n:name) (st:K.state n) (j:L.named_handle n) (hon:bool) (v:S.secret) : K.state n =
  K.install st j j hon v (L.put (entry j hon v) st.log)

let commit_shape (#n:name) (j:L.named_handle n) (hon:bool) (v:S.secret) (st:K.state n) :
  Lemma (K.commit L.F L.NoMap j hon v st ==
    (if has v st.log.entries then D.Abort else D.Return (E.Normal (j,inserted st j hon v)))) =
  Ref.no_mapping st.log.entries j hon v (List.mem v st.log.mapped);
  collision_has (H.level j) hon v st.log.entries

let row (asg:assignment) (n:N.output_name) (st base:K.state n) : prop =
  if n = CAT || n = SAT then
    base.log == {st.log with L.entries=strip asg st.log.entries} /\
    (forall (j:H.raw). not (hides asg j) ==> base.keys j == st.keys j) /\
    (forall p. List.mem p asg /\ H.name_of (fst p) == n ==>
      (match L.lookup (fst p) st.log.entries with
       | Some e -> e.L.target == fst p /\ e.L.honest == true /\ e.L.value == snd p
       | None -> False) /\
      st.keys (fst p) == Some ({K.value=snd p;honest=true})) /\
    (forall (e:L.entry n) p. List.mem e st.log.entries /\ List.mem p asg /\ e.L.source == fst p ==> e.L.value == snd p)
  else st == base

let table (asg:assignment) (db base:F.state) : prop =
  (forall (n:N.output_name). row asg n (db n) (base n)) /\ (forall p. List.mem p asg ==> KS.sealed (fst p))

// Real collisions in an application log are erased collisions or
// collisions with a deferred value of the same name.
let partition (asg:assignment) (n:N.output_name{n = CAT || n = SAT}) (st base:K.state n{row asg n st base}) (v:S.secret) :
  Lemma (has v st.log.entries == (has v base.log.entries || hidden_value n asg v)) =
  has_mem v st.log.entries; has_mem v base.log.entries; hidden_value_mem n asg v;
  FStar.Classical.forall_intro (strip_mem asg st.log.entries);
  FStar.Classical.forall_intro (hides_mem asg);
  let back (p:H.output_handle & S.secret) : Lemma (requires List.mem p asg /\ H.name_of (fst p) == n /\ snd p == v)
    (ensures has v st.log.entries) =
    L.lookup_member (fst p) st.log.entries in
  FStar.Classical.forall_intro (FStar.Classical.move_requires back)

let queries (asg:assignment) (n:N.output_name) (st base:K.state n{row asg n st base}) (j:H.raw) :
  Lemma (requires not (hides asg j)) (ensures L.query j st.log == L.query j base.log /\ st.keys j == base.keys j) =
  if n = CAT || n = SAT then strip_lookup asg j st.log.entries

let rec distinct (asg:assignment) : bool =
  match asg with | [] -> true | p::t -> not (hidden_value (H.name_of (fst p)) t (snd p)) && distinct t

let rec unused (asg:assignment) (base:F.state) : bool =
  match asg with | [] -> true | p::t -> not (has (snd p) (base (H.name_of (fst p))).log.entries) && unused t base

let clean (asg:assignment) (base:F.state) : bool = distinct asg && unused asg base

let rec distinct_snoc (asg:assignment) (p:H.output_handle & S.secret) :
  Lemma (ensures distinct (asg @ [p]) == (distinct asg && not (hidden_value (H.name_of (fst p)) asg (snd p)))) (decreases asg) =
  match asg with | [] -> ()
  | q::t -> distinct_snoc t p; hidden_value_snoc (H.name_of (fst q)) t p (snd q)

let rec unused_snoc (asg:assignment) (p:H.output_handle & S.secret) (base:F.state) :
  Lemma (ensures unused (asg @ [p]) base == (unused asg base && not (has (snd p) (base (H.name_of (fst p))).log.entries))) (decreases asg) =
  match asg with | [] -> () | _::t -> unused_snoc t p base

let rec unused_ext (asg:assignment) (b c:F.state) :
  Lemma (requires forall n. b n == c n) (ensures unused asg b == unused asg c) (decreases asg) =
  match asg with | [] -> () | _::t -> unused_ext t b c

// Adding an erased entry of value v at name n spoils exactly the deferred
// values of name n equal to v.
let rec unused_insert (asg:assignment) (b c:F.state) (n:N.output_name) (e:L.entry n) :
  Lemma (requires (forall m. m <> n ==> b m == c m) /\ (c n).log.entries == e :: (b n).log.entries)
    (ensures unused asg c == (unused asg b && not (hidden_value n asg e.L.value))) (decreases asg) =
  match asg with | [] -> () | _::t -> unused_insert t b c n e

let rec unused_frame (asg:assignment) (b c:F.state) (n:N.output_name) :
  Lemma (requires (forall m. m <> n ==> b m == c m) /\ (forall p. List.mem p asg ==> H.name_of (fst p) <> n))
    (ensures unused asg c == unused asg b) (decreases asg) =
  match asg with | [] -> () | _::t -> unused_frame t b c n

let rec sealed_names (asg:assignment) (n:N.output_name) :
  Lemma (requires (forall p. List.mem p asg ==> KS.sealed (fst p)) /\ n <> CAT /\ n <> SAT)
    (ensures forall p. List.mem p asg ==> H.name_of (fst p) <> n) (decreases asg) =
  match asg with | [] -> () | _::t -> sealed_names t n

let rec hidden_value_names (n:name) (asg:assignment) (v:S.secret) :
  Lemma (requires forall p. List.mem p asg ==> H.name_of (fst p) <> n) (ensures hidden_value n asg v == false) (decreases asg) =
  match asg with | [] -> () | _::t -> hidden_value_names n t v

// An erased commit at a visible address keeps the relation.
let commit_row (asg:assignment) (n:N.output_name) (st base:K.state n{row asg n st base})
  (j:L.named_handle n{not (hides asg j)}) (hon:bool) (v:S.secret) :
  Lemma (row asg n (inserted st j hon v) (inserted base j hon v)) =
  if n = CAT || n = SAT then (
    let e = entry j hon v in
    strip_remove asg j st.log.entries;
    assert ((L.put e base.log).entries == e :: L.remove j (strip asg st.log.entries));
    assert (strip asg (e :: L.remove j st.log.entries) == e :: strip asg (L.remove j st.log.entries));
    FStar.Classical.forall_intro (hides_mem asg);
    let found (p:H.output_handle & S.secret) : Lemma (requires List.mem p asg /\ H.name_of (fst p) == n)
      (ensures L.lookup (fst p) (L.put e st.log).entries == L.lookup (fst p) st.log.entries) =
      L.lookup_put_other e (fst p) st.log in
    FStar.Classical.forall_intro (FStar.Classical.move_requires found);
    FStar.Classical.forall_intro (fun (x:L.entry n) -> L.put_membership e x st.log))

// The erased commit and the real commit decide identically except when
// the new value equals a deferred value of the same name.
let commit_cases (asg:assignment) (n:N.output_name) (st base:K.state n{row asg n st base})
  (j:L.named_handle n{not (hides asg j)}) (hon:bool) (v:S.secret) :
  Lemma ((has v base.log.entries ==> has v st.log.entries) /\
    (not (has v base.log.entries) ==> has v st.log.entries == ((n = CAT || n = SAT) && hidden_value n asg v))) =
  if n = CAT || n = SAT then partition asg n st base v

let fresh_entries (#n:name) (st:K.state n) (j:L.named_handle n) (hon:bool) (v:S.secret) :
  Lemma (requires L.query j st.log == None)
    (ensures (inserted st j hon v).log.entries == entry j hon v :: st.log.entries) =
  L.query_none j st.log; absent j st.log.entries

// Deferring a new hidden value: the real store gains its entry, the
// erased store stays the same, and the relation extends.
let deferred_row (asg:assignment) (m:N.output_name) (st base:K.state m{row asg m st base})
  (h:H.output_handle{KS.sealed h /\ not (hides asg h)}) (v:S.secret)
  (st':K.state m) :
  Lemma (requires (if m = H.name_of h then L.query h st.log == None /\ st' == inserted st h true v else st' == st))
    (ensures row (asg @ [(h,v)]) m st' base) =
  let p = (h,v) in
  FStar.Classical.forall_intro (hides_snoc asg p);
  FStar.Classical.forall_intro (hides_mem asg);
  FStar.Classical.forall_intro (hides_mem (asg @ [p]));
  List.append_mem_forall asg [p];
  if m = CAT || m = SAT then (
    if m = H.name_of h then (
      let e = entry h true v in
      L.query_none h st.log; absent h st.log.entries;
      strip_other asg p st.log.entries;
      assert (st'.log.entries == e :: st.log.entries);
      assert (strip (asg @ [p]) st'.log.entries == strip (asg @ [p]) st.log.entries);
      let found (q:H.output_handle & S.secret) : Lemma (requires List.mem q asg /\ H.name_of (fst q) == m)
        (ensures L.lookup (fst q) st'.log.entries == L.lookup (fst q) st.log.entries) =
        assert (fst q <> h) in
      FStar.Classical.forall_intro (FStar.Classical.move_requires found))
    else (
      let other (e:L.entry m) : Lemma (e.L.source <> h) = () in
      FStar.Classical.forall_intro other;
      strip_other asg p st.log.entries))
