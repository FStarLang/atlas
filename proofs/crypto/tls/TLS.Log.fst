module TLS.Log

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type pattern = | Z | A | D | R | F
type mapping = | NoMap | Once | Unlimited
type verdict = | Allow | Abort | Win

let collision (p:pattern) (level:nat) (honest:bool)
  (old_level:nat) (old_honest:bool) : verdict =
  match p with
  | Z -> Allow
  | A -> if not honest && not old_honest && level = 0 && old_level = 0
         then Abort else Allow
  | D -> if not honest && not old_honest then Abort else Allow
  | R -> if not honest && not old_honest then Abort else Win
  | F -> Abort

let maps (m:mapping) (level:nat) (honest:bool)
  (old_level:nat) (old_honest:bool) (used:bool) : bool =
  not honest && not old_honest &&
  (match m with
   | NoMap -> false
   | Once -> level <> old_level && (level = 0 || old_level = 0) && not used
   | Unlimited -> true)

type named_handle (n:name) = h:H.handle{H.name_of h == n}

type entry (n:name) = {
  source:named_handle n;
  target:named_handle n;
  honest:bool;
  value:secret
}

type log (n:name) = {
  entries:list (entry n);
  mapped:list secret
}

let empty (n:name) : log n = {entries=[]; mapped=[]}

let rec lookup (#n:name) (h:H.raw) (entries:list (entry n))
  : Tot (option (entry n)) (decreases entries) =
  match entries with
  | [] -> None
  | e::rest -> if e.source = h then Some e else lookup h rest

let query (#n:name) (h:H.raw) (state:log n) : option H.handle =
  match lookup h state.entries with | None -> None | Some e -> Some e.target

let rec remove (#n:name) (h:H.raw) (entries:list (entry n))
  : Tot (list (entry n)) (decreases entries) =
  match entries with
  | [] -> []
  | e::rest -> if e.source = h then remove h rest else e::remove h rest

let put (#n:name) (e:entry n) (state:log n) : log n =
  {state with entries=e::remove e.source state.entries}

let rec find_collision (#n:name) (key:secret) (canonical:bool) (entries:list (entry n))
  : Tot (option (entry n)) (decreases entries) =
  match entries with
  | [] -> None
  | e::rest ->
    if e.value = key && (not canonical || e.source = e.target) then Some e
    else find_collision key canonical rest

type answer (n:name) =
  | Logged : h:H.handle{H.name_of h == n} -> log n -> answer n
  | Rejected : answer n
  | Won : answer n

let record (#n:name) (h:H.handle{H.name_of h == n})
  (honest:bool) (key:secret) (state:log n) : answer n =
  Logged h (put {source=h; target=h; honest=honest; value=key} state)

let rec collision_action (#n:name) (p:pattern) (level:nat) (honest:bool)
  (key:secret) (entries:list (entry n)) : Tot verdict (decreases entries) =
  match entries with
  | [] -> Allow
  | old::rest ->
    if old.value <> key then collision_action p level honest key rest
    else match collision p level honest (H.level old.source) old.honest with
         | Allow -> collision_action p level honest key rest
         | Abort -> Abort
         | Win -> Win

let check_collision (#n:name) (p:pattern) (h:H.handle{H.name_of h == n})
  (honest:bool) (key:secret) (state:log n) : answer n =
  match collision_action p (H.level h) honest key state.entries with
  | Allow -> record h honest key state
  | Abort -> Rejected
  | Win -> Won

let rec find_mapping (#n:name) (m:mapping) (level:nat) (honest:bool)
  (key:secret) (used:bool) (entries:list (entry n))
  : Tot (option (entry n)) (decreases entries) =
  match entries with
  | [] -> None
  | old::rest ->
    if old.value = key && old.source = old.target &&
      maps m level honest (H.level old.source) old.honest used
    then Some old
    else find_mapping m level honest key used rest

// Choose the newest eligible witness, not a collision that masks an eligible one.
let unq (#n:name) (p:pattern) (m:mapping) (h:H.handle{H.name_of h == n})
  (honest:bool) (key:secret) (state:log n) : answer n =
  match find_mapping m (H.level h) honest key (L.mem key state.mapped) state.entries with
  | Some old ->
    let next = put {source=h; target=old.target; honest=honest; value=key} state in
    Logged old.target {next with mapped=key::state.mapped}
  | None -> check_collision p h honest key state

let rec lookup_remove_other (#n:name) (h other:H.raw) (entries:list (entry n))
  : Lemma
      (requires other <> h)
      (ensures lookup other (remove h entries) == lookup other entries)
  = match entries with
    | [] -> ()
    | _::rest -> lookup_remove_other h other rest

let lookup_put (#n:name) (e:entry n) (state:log n)
  : Lemma (lookup e.source (put e state).entries == Some e)
  = ()

let lookup_put_other (#n:name) (e:entry n) (other:H.raw) (state:log n)
  : Lemma
      (requires other <> e.source)
      (ensures lookup other (put e state).entries == lookup other state.entries)
  = lookup_remove_other e.source other state.entries

let rec collision_witness (#n:name) (key:secret) (canonical:bool) (entries:list (entry n))
  : Lemma
      (match find_collision key canonical entries with
       | None -> True
       | Some e -> L.mem e entries /\ e.value == key /\
           (canonical ==> e.source == e.target))
  = match entries with
    | [] -> ()
    | _::rest -> collision_witness key canonical rest

let mapping_is_dishonest (m:mapping) (level old_level:nat)
  (honest old_honest used:bool)
  : Lemma
      (maps m level honest old_level old_honest used ==>
       honest == false /\ old_honest == false)
  = ()

let unq_records_result (#n:name) (p:pattern) (m:mapping)
  (h:H.handle{H.name_of h == n}) (honest:bool) (key:secret) (state:log n)
  : Lemma
      (match unq p m h honest key state with
       | Logged target next ->
         query h next == Some target /\
         lookup h next.entries == Some {source=h; target=target; honest=honest; value=key}
       | Rejected | Won -> True)
  = match find_mapping m (H.level h) honest key (L.mem key state.mapped) state.entries with
    | Some old ->
      lookup_put {source=h; target=old.target; honest=honest; value=key} state
    | None ->
      (match collision_action p (H.level h) honest key state.entries with
       | Allow -> lookup_put {source=h; target=h; honest=honest; value=key} state
       | Abort | Win -> ())

let rec collision_action_complete (#n:name) (p:pattern) (level:nat) (honest:bool)
  (key:secret) (entries:list (entry n)) (old:entry n)
  : Lemma
      (requires L.mem old entries /\ old.value == key /\
        collision p level honest (H.level old.source) old.honest <> Allow)
      (ensures collision_action p level honest key entries <> Allow)
  = match entries with
    | [] -> ()
    | e::rest ->
      if e = old then ()
      else collision_action_complete p level honest key rest old

let query_none (#n:name) (h:H.raw) (state:log n)
  : Lemma (query h state == None <==> lookup h state.entries == None)
  = match lookup h state.entries with | None | Some _ -> ()

let query_name (#n:name) (h:H.raw) (target:H.handle) (state:log n)
  : Lemma
      (requires query h state == Some target)
      (ensures H.name_of target == n)
  = match lookup h state.entries with | None | Some _ -> ()

let rec remove_membership (#n:name) (h:H.raw) (e:entry n) (entries:list (entry n))
  : Lemma
      (L.mem e (remove h entries) <==> L.mem e entries /\ e.source <> h)
  = match entries with
    | [] -> ()
    | _::rest -> remove_membership h e rest

let put_membership (#n:name) (new_entry old:entry n) (state:log n)
  : Lemma
      (L.mem old (put new_entry state).entries <==>
       old == new_entry \/ (L.mem old state.entries /\ old.source <> new_entry.source))
  = remove_membership new_entry.source old state.entries

let functional (#n:name) (state:log n) : prop =
  forall (e:entry n). L.mem e state.entries ==> lookup e.source state.entries == Some e

let put_functional (#n:name) (e:entry n) (state:log n)
  : Lemma
      (requires functional state)
      (ensures functional (put e state))
  = let per_entry (old:entry n) : Lemma
      (L.mem old (put e state).entries ==> lookup old.source (put e state).entries == Some old)
      = if L.mem old (put e state).entries then (
          put_membership e old state;
          if old = e then lookup_put e state
          else lookup_put_other e old.source state
        ) in
    FStar.Classical.forall_intro per_entry

let rec mapping_witness (#n:name) (m:mapping) (level:nat) (honest:bool)
  (key:secret) (used:bool) (entries:list (entry n))
  : Lemma
      (match find_mapping m level honest key used entries with
       | None -> True
       | Some old ->
         L.mem old entries /\ old.source == old.target /\ old.value == key /\
         old.honest == false /\ honest == false)
  = match entries with
    | [] -> ()
    | old::rest ->
      if old.value = key && old.source = old.target &&
         maps m level honest (H.level old.source) old.honest used
      then mapping_is_dishonest m level (H.level old.source) honest old.honest used
      else mapping_witness m level honest key used rest

let rec lookup_member (#n:name) (h:H.raw) (entries:list (entry n))
  : Lemma
      (match lookup h entries with
       | None -> True
       | Some e -> L.mem e entries /\ e.source == h)
  = match entries with
    | [] -> ()
    | e::rest -> if e.source = h then () else lookup_member h rest

let unq_entry_update (#n:name) (p:pattern) (m:mapping)
  (h:named_handle n) (honest:bool) (key:secret) (state:log n)
  : Lemma
      (match unq p m h honest key state with
       | Logged target next ->
         next.entries == (put {source=h; target=target; honest=honest; value=key} state).entries
       | Rejected | Won -> True)
  = match find_mapping m (H.level h) honest key (L.mem key state.mapped) state.entries with
    | Some _ -> ()
    | None ->
      match collision_action p (H.level h) honest key state.entries with
      | Allow | Abort | Win -> ()

unfold let dishonest_unique (#n:name) (state:log n) : prop =
  forall (left right:entry n).
    L.mem left state.entries /\ L.mem right state.entries /\
    not left.honest /\ not right.honest /\ left.value == right.value ==>
    left.target == right.target

let put_dishonest_unique (#n:name) (state:log n) (new_entry:entry n)
  : Lemma
      (requires dishonest_unique state /\
        (forall (old:entry n). L.mem old state.entries /\
          not new_entry.honest /\ not old.honest /\ old.value == new_entry.value ==>
          old.target == new_entry.target))
      (ensures dishonest_unique (put new_entry state))
  = let per_pair (left right:entry n) : Lemma
      (L.mem left (put new_entry state).entries /\ L.mem right (put new_entry state).entries /\
        not left.honest /\ not right.honest /\ left.value == right.value ==>
        left.target == right.target)
      = put_membership new_entry left state;
        put_membership new_entry right state in
    FStar.Classical.forall_intro (fun left -> FStar.Classical.forall_intro (per_pair left))

let unq_preserves_dishonest_unique (#n:name) (p:pattern{p == D \/ p == R \/ p == F})
  (m:mapping) (h:named_handle n) (honest:bool) (key:secret) (state:log n)
  : Lemma
      (requires dishonest_unique state)
      (ensures (match unq p m h honest key state with
        | Logged _ next -> dishonest_unique next
        | Rejected | Won -> True))
  = mapping_witness m (H.level h) honest key (L.mem key state.mapped) state.entries;
    match find_mapping m (H.level h) honest key (L.mem key state.mapped) state.entries with
    | Some old ->
      put_dishonest_unique state {source=h; target=old.target; honest=honest; value=key}
    | None ->
      match collision_action p (H.level h) honest key state.entries with
      | Abort | Win -> ()
      | Allow ->
        let no_collision (old:entry n) : Lemma
          (L.mem old state.entries /\ not honest /\ not old.honest /\ old.value == key ==> False)
          = if L.mem old state.entries && not honest && not old.honest && old.value = key then
              collision_action_complete p (H.level h) honest key state.entries old in
        FStar.Classical.forall_intro no_collision;
        put_dishonest_unique state {source=h; target=h; honest=honest; value=key}
