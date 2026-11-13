module TLS.OutputLogRenaming

open TLS.Types
module H = TLS.Handles
module Log = TLS.Log
module Map = TLS.Mapping
module History = TLS.MappingHistory
module Sep = TLS.MappingSeparation
module Direct = TLS.DirectLogs
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let entry (#n:name) (m:Map.table) (left right:Log.entry n) : prop =
  left.source == left.target /\ right.source == right.target /\
  m left.source == Some right.source /\ left.honest == right.honest /\ left.value == right.value

let rec entries (#n:name) (m:Map.table) (left right:list (Log.entry n)) : Tot prop (decreases left) =
  match left,right with
  | [],[] -> True
  | l::ls,r::rs -> entry m l r /\ entries m ls rs
  | _ -> False

let related (#n:name) (m:Map.table) (left right:Log.log n) : prop = entries m left.entries right.entries

let cons (#n:name) (m:Map.table) (l r:Log.entry n) (ls rs:list (Log.entry n))
  : Lemma
      (requires entry m l r /\ entries m ls rs)
      (ensures entries m (l::ls) (r::rs))
  = ()

let self (#n:name) (m:Map.table) (h h':Log.named_handle n) (honest:bool) (value:TLS.Secrets.secret)
  : Lemma
      (requires m h == Some h')
      (ensures entry m {Log.source=h; Log.target=h; Log.honest=honest; Log.value=value}
        {Log.source=h'; Log.target=h'; Log.honest=honest; Log.value=value})
  = assert (entry m {Log.source=h; Log.target=h; Log.honest=honest; Log.value=value}
      {Log.source=h'; Log.target=h'; Log.honest=honest; Log.value=value}) by (
        FStar.Tactics.norm [delta_only [`%entry]; iota; zeta];
        FStar.Tactics.smt ())

let rec frame (#n:name) (before after:Map.table) (left right:list (Log.entry n))
  : Lemma
      (requires History.extends before after /\ entries before left right)
      (ensures entries after left right)
      (decreases left)
  = match left,right with | l::ls,r::rs -> frame before after ls rs | _ -> ()

let rec congruent (#n:name) (before after:Map.table) (left right:list (Log.entry n))
  : Lemma
      (requires (forall (h:Log.named_handle n). before h == after h) /\ entries before left right)
      (ensures entries after left right)
      (decreases left)
  = match left,right with | l::ls,r::rs -> congruent before after ls rs | _ -> ()

let sources (#n:name) (m:Map.table) (left right:Log.entry n) (h h':Log.named_handle n)
  : Lemma
      (requires entry m left right /\ Sep.injective m n /\ m h == Some h')
      (ensures left.source == h <==> right.source == h')
  = if right.source = h' then (
      assert (m left.source == Some h');
      assert (left.source == h)
    )

let rec remove (#n:name) (m:Map.table) (left right:list (Log.entry n)) (h h':Log.named_handle n)
  : Lemma
      (requires entries m left right /\ Sep.injective m n /\ m h == Some h')
      (ensures entries m (Log.remove h left) (Log.remove h' right))
      (decreases left)
  = match left,right with
    | l::ls,r::rs ->
      sources m l r h h';
      remove m ls rs h h'
    | _ -> ()

let put (#n:name) (m:Map.table) (left right:Log.log n) (h h':Log.named_handle n)
  (honest:bool) (value:TLS.Secrets.secret)
  : Lemma
      (requires related m left right /\ Sep.injective m n /\ m h == Some h')
      (ensures related m
        (Log.put {Log.source=h; Log.target=h; Log.honest=honest; Log.value=value} left)
        (Log.put {Log.source=h'; Log.target=h'; Log.honest=honest; Log.value=value} right))
  = remove m left.entries right.entries h h';
    self m h h' honest value;
    cons m {Log.source=h; Log.target=h; Log.honest=honest; Log.value=value}
      {Log.source=h'; Log.target=h'; Log.honest=honest; Log.value=value}
      (Log.remove h left.entries) (Log.remove h' right.entries)

let rec lookup (#n:name) (m:Map.table) (left right:list (Log.entry n)) (h h':Log.named_handle n)
  : Lemma
      (requires entries m left right /\ Sep.injective m n /\ m h == Some h')
      (ensures
        (match Log.lookup h left,Log.lookup h' right with
         | None,None -> True
         | Some l,Some r -> entry m l r
         | _ -> False))
      (decreases left)
  = match left,right with
    | l::ls,r::rs ->
      sources m l r h h';
      if l.Log.source <> h then lookup m ls rs h h'
    | _ -> ()

let rec direct (#n:name) (m:Map.table) (left right:list (Log.entry n))
  : Lemma
      (requires entries m left right)
      (ensures
        (forall e. L.mem e left ==> e.Log.source == e.Log.target) /\
        (forall e. L.mem e right ==> e.Log.source == e.Log.target))
      (decreases left)
  = match left,right with | _::ls,_::rs -> direct m ls rs | _ -> ()

let queries (#n:name) (m:Map.table) (left right:Log.log n) (h h':Log.named_handle n)
  : Lemma
      (requires related m left right /\ Sep.injective m n /\ m h == Some h')
      (ensures
        (Log.query h left == None /\ Log.query h' right == None) \/
        (Log.query h left == Some h /\ Log.query h' right == Some h'))
  = lookup m left.entries right.entries h h';
    Log.lookup_member h left.entries;
    Log.lookup_member h' right.entries;
    match Log.lookup h left.entries,Log.lookup h' right.entries with
    | Some _,Some _ -> ()
    | _ -> ()

let rec collision (#n:name) (m:Map.table) (left right:list (Log.entry n))
  (level level':nat) (honest:bool) (value:TLS.Secrets.secret)
  : Lemma
      (requires entries m left right)
      (ensures Log.collision_action Log.F level honest value left ==
        Log.collision_action Log.F level' honest value right)
      (decreases left)
  = match left,right with | _::ls,_::rs -> collision m ls rs level level' honest value | _ -> ()

let unq (#n:name) (m:Map.table) (left right:Log.log n) (h h':Log.named_handle n)
  (honest:bool) (value:TLS.Secrets.secret)
  : Lemma
      (requires related m left right /\ Sep.injective m n /\ m h == Some h')
      (ensures
        (match Log.unq Log.F Log.NoMap h honest value left,Log.unq Log.F Log.NoMap h' honest value right with
         | Log.Rejected,Log.Rejected -> True
         | Log.Logged target next,Log.Logged target' next' ->
           target == h /\ target' == h' /\ related m next next'
         | _ -> False))
  = Direct.no_mapping (H.level h) honest value (L.mem value left.mapped) left.entries;
    Direct.no_mapping (H.level h') honest value (L.mem value right.mapped) right.entries;
    collision m left.entries right.entries (H.level h) (H.level h') honest value;
    TLS.NoWins.action Log.F (H.level h) honest value left.entries;
    match Log.collision_action Log.F (H.level h) honest value left.entries with
    | Log.Allow -> put m left right h h' honest value
    | Log.Abort | Log.Win -> ()
