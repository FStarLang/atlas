module TLS.Store

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module Log = TLS.Log
module D = SSProve.Distribution
module E = SSProve.Stopped
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type tagged = {
  algorithm:option hash_algorithm;
  value:secret
}

type stored = {value:secret; honest:bool}

noeq type state (n:name) = {
  keys:H.raw -> option stored;
  log:Log.log n
}

let empty (n:name) : state n = {keys=(fun _ -> None); log=Log.empty n}

let acceptable (h:H.raw) (k:tagged) : bool =
  H.algorithm h = k.algorithm &&
  (match k.algorithm with | None -> true | Some a -> L.length k.value = width a)

let install (#n:name) (s:state n) (h target:H.handle) (honest:bool) (key:secret)
  (log:Log.log n) : state n =
  {keys=(if target = h
    then (fun other -> if other = h then Some {value=key; honest=honest} else s.keys other)
    else s.keys);
   log=log}

let install_same (#n:name) (s:state n) (h:H.handle) (honest:bool) (key:secret) (log:Log.log n)
  : Lemma
      (install s h h honest key log ==
       {keys=(fun other -> if other = h then Some {value=key; honest=honest} else s.keys other); log=log})
  = assert (install s h h honest key log ==
       {keys=(fun other -> if other = h then Some {value=key; honest=honest} else s.keys other); log=log})
      by (FStar.Tactics.trefl ())

let commit (#n:name) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (k:secret) (s:state n)
  : D.dist (E.result (H.handle & state n)) =
  match Log.unq p m h honest k s.log with
  | Log.Rejected -> D.Abort
  | Log.Won -> D.Return E.Win
  | Log.Logged target log ->
    D.Return (E.Normal (target,install s h target honest k log))

let set (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (k:tagged) (s:state n)
  : D.dist (E.result (H.handle & state n)) =
  if H.name_of h <> n || not (acceptable h k) ||
     (match level with | None -> false | Some l -> H.level h <> l)
  then D.Abort
  else
    match Log.query h s.log with
    | Some target -> D.Return (E.Normal (target,s))
    | None ->
      if ideal && honest then
        D.bind (uniform (L.length k.value)) (fun fresh -> commit p m h honest fresh s)
      else commit p m h honest k.value s

let get (#n:name) (h:H.handle) (s:state n) : D.dist (tagged & bool) =
  if H.name_of h <> n then D.Abort
  else
    match s.keys h with
    | None -> D.Abort
    | Some k -> D.Return ({algorithm=H.algorithm h; value=k.value},k.honest)

let set_fresh (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:Log.named_handle n) (honest:bool) (k:tagged) (s:state n)
  : Lemma
      (requires ideal /\ honest /\ acceptable h k /\ Log.query h s.log == None /\
        (match level with | None -> True | Some l -> H.level h == l))
      (ensures set ideal p m level h honest k s ==
        D.bind (uniform (L.length k.value)) (fun fresh -> commit p m h honest fresh s))
  = ()

let set_level (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (left right:option nat) (h:H.handle) (honest:bool) (k:tagged) (s:state n)
  : Lemma
      (requires
        (match left with | None -> True | Some l -> H.level h == l) /\
        (match right with | None -> True | Some l -> H.level h == l))
      (ensures set ideal p m left h honest k s == set ideal p m right h honest k s)
  = ()

let repeat_set (#n:name) (ideal:bool) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (honest:bool) (k:tagged) (s:state n)
  (target:H.handle)
  : Lemma
      (requires H.name_of h == n /\ acceptable h k /\
        (match level with | None -> True | Some l -> H.level h == l) /\
        Log.query h s.log == Some target)
      (ensures set ideal p m level h honest k s == D.Return (E.Normal (target,s)))
  = ()

let ideal_ignores_supplied_value (#n:name) (p:Log.pattern) (m:Log.mapping)
  (level:option nat) (h:H.handle) (left right:tagged) (s:state n)
  : Lemma
      (requires acceptable h left /\ acceptable h right /\
        L.length left.value == L.length right.value)
      (ensures set true p m level h true left s == set true p m level h true right s)
  = ()

let commit_get (#n:name) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (k:secret) (s:state n) (log:Log.log n)
  : Lemma
      (requires Log.unq p m h honest k s.log == Log.Logged h log)
      (ensures D.supported (commit p m h honest k s)
        (fun outcome -> match outcome with
         | E.Win -> False
         | E.Normal (target,next) ->
           target == h /\
           get h next == D.Return ({algorithm=H.algorithm h; value=k},honest)))
  = ()

let commit_frame (#n:name) (p:Log.pattern) (m:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (k:secret) (s:state n) (other:H.raw)
  : Lemma
      (requires other <> h)
      (ensures D.supported (commit p m h honest k s)
        (fun outcome -> match outcome with
         | E.Win -> True
         | E.Normal (_,next) -> next.keys other == s.keys other))
  = match Log.unq p m h honest k s.log with
    | Log.Rejected | Log.Won | Log.Logged _ _ -> ()
