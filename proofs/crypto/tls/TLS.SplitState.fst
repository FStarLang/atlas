module TLS.SplitState

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Log = TLS.Log
module F = SSProve.Function

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type layout = {
  shared:name -> bool;
  owned:n:name -> H.raw -> b:bool{b ==> shared n};
  remote_exponents:bool
}

let store (layout:layout) (n:name) (local remote:K.state n) : K.state n =
  if layout.shared n then
    {K.keys=(fun h -> if layout.owned n h then remote.keys h else local.keys h); K.log=remote.log}
  else local

let join (layout:layout) (state:B.state & B.state) : B.state =
  let local,remote = state in
  {B.stores=(fun n -> store layout n (local.stores n) (remote.stores n));
   B.crypto=remote.crypto;
   B.exponents=(if layout.remote_exponents then remote.exponents else local.exponents)}

let stores_eta (layout:layout) (local remote:B.state)
  : Lemma ((join layout (local,remote)).stores == (fun (n:name) -> (join layout (local,remote)).stores n))
  = assert ((join layout (local,remote)).stores == (fun (n:name) -> (join layout (local,remote)).stores n))
      by (FStar.Tactics.trefl ())

let key_lookup (layout:layout) (local remote:B.state) (n:name) (h:H.raw)
  : Lemma
      (((join layout (local,remote)).stores n).keys h ==
       (if layout.owned n h then (remote.stores n).keys h else (local.stores n).keys h))
  = ()

let log_lookup (layout:layout) (local remote:B.state) (n:name)
  : Lemma
      (((join layout (local,remote)).stores n).log ==
       (if layout.shared n then (remote.stores n).log else (local.stores n).log))
  = ()

let initial_lookup (layout:layout) (n:name) (h:H.raw)
  : Lemma (((join layout (B.initial,B.initial)).stores n).keys h == (B.initial.stores n).keys h)
  = key_lookup layout B.initial B.initial n h

let get_lookup (layout:layout) (local remote:B.state) (n:name) (h:H.handle)
  : Lemma
      (K.get h ((join layout (local,remote)).stores n) ==
       K.get h (if layout.owned n h then remote.stores n else local.stores n))
  = key_lookup layout local remote n h

let remote_crypto (layout:layout) (local remote:B.state) (history:C.table)
  : Lemma
      (join layout (local,{remote with crypto=history}) ==
       {join layout (local,remote) with crypto=history})
  = assert_norm (join layout (local,{remote with crypto=history}) ==
       {join layout (local,remote) with crypto=history})

let local_exponents (layout:layout) (local remote:B.state) (exponents:nat -> option nat)
  : Lemma
      (requires not layout.remote_exponents)
      (ensures join layout ({local with exponents=exponents},remote) ==
       {join layout (local,remote) with exponents=exponents})
  = assert_norm (join layout ({local with exponents=exponents},remote) ==
       {join layout (local,remote) with exponents=exponents})

let remote_exponent_update (layout:layout) (local remote:B.state) (exponents:nat -> option nat)
  : Lemma
      (requires layout.remote_exponents)
      (ensures join layout (local,{remote with exponents=exponents}) ==
       {join layout (local,remote) with exponents=exponents})
  = assert_norm (join layout (local,{remote with exponents=exponents}) ==
       {join layout (local,remote) with exponents=exponents})

let replace_remote (layout:layout) (local remote:B.state) (n:name) (next:K.state n)
  : Lemma
      (join layout (local,B.replace remote n next) ==
       B.replace (join layout (local,remote)) n (store layout n (local.stores n) next))
  = let at (other:name) : Lemma
        ((join layout (local,B.replace remote n next)).stores other ==
         (B.replace (join layout (local,remote)) n (store layout n (local.stores n) next)).stores other)
      = if other = n then () else () in
    FStar.Classical.forall_intro at;
    F.abstract_ext (join layout (local,B.replace remote n next)).stores
      (B.replace (join layout (local,remote)) n (store layout n (local.stores n) next)).stores;
    stores_eta layout local (B.replace remote n next);
    B.replace_eta (join layout (local,remote)) n (store layout n (local.stores n) next)

let replace_local (layout:layout) (local remote:B.state) (n:name) (next:K.state n)
  : Lemma
      (join layout (B.replace local n next,remote) ==
       B.replace (join layout (local,remote)) n (store layout n next (remote.stores n)))
  = let at (other:name) : Lemma
        ((join layout (B.replace local n next,remote)).stores other ==
         (B.replace (join layout (local,remote)) n (store layout n next (remote.stores n))).stores other)
      = if other = n then () else () in
    FStar.Classical.forall_intro at;
    F.abstract_ext (join layout (B.replace local n next,remote)).stores
      (B.replace (join layout (local,remote)) n (store layout n next (remote.stores n))).stores;
    stores_eta layout (B.replace local n next) remote;
    B.replace_eta (join layout (local,remote)) n (store layout n next (remote.stores n))

let store_remote_log (layout:layout) (n:name) (local remote:K.state n) (log:Log.log n)
  : Lemma
      (requires layout.shared n)
      (ensures store layout n local {remote with log=log} == {store layout n local remote with log=log})
  = assert (store layout n local {remote with log=log} == {store layout n local remote with log=log})
      by (FStar.Tactics.norm [delta_only [`%store]; iota; zeta]; FStar.Tactics.smt ())

let remote_log (layout:layout) (local remote:B.state) (n:name) (log:Log.log n)
  : Lemma
      (requires layout.shared n)
      (ensures join layout (local,B.replace remote n {(remote.stores n) with log=log}) ==
        B.replace (join layout (local,remote)) n {((join layout (local,remote)).stores n) with log=log})
  = replace_remote layout local remote n {(remote.stores n) with log=log};
    store_remote_log layout n (local.stores n) (remote.stores n) log

let local_log (layout:layout) (local remote:B.state) (n:name) (log:Log.log n)
  : Lemma
      (requires not (layout.shared n))
      (ensures join layout (B.replace local n {(local.stores n) with log=log},remote) ==
        B.replace (join layout (local,remote)) n {((join layout (local,remote)).stores n) with log=log})
  = replace_local layout local remote n {(local.stores n) with log=log}

let store_keys_eta (layout:layout) (n:name) (local remote:K.state n)
  : Lemma
      (requires layout.shared n)
      (ensures (store layout n local remote).keys == (fun (h:H.raw) -> (store layout n local remote).keys h))
  = F.abstract_ext
      (fun h -> if layout.owned n h then remote.keys h else local.keys h)
      (store layout n local remote).keys

let store_remote_write (layout:layout) (n:name) (local remote:K.state n) (h:H.handle) (key:K.stored)
  : Lemma
      (requires layout.owned n h)
      (ensures store layout n local
          {remote with keys=(fun other -> if other = h then Some key else remote.keys other)} ==
        {store layout n local remote with
          keys=(fun other -> if other = h then Some key else (store layout n local remote).keys other)})
  = store_keys_eta layout n local
      {remote with keys=(fun other -> if other = h then Some key else remote.keys other)};
    F.abstract_ext
      (store layout n local {remote with keys=(fun other -> if other = h then Some key else remote.keys other)}).keys
      (fun other -> if other = h then Some key else (store layout n local remote).keys other)

let store_local_write (layout:layout) (n:name) (local remote:K.state n) (h:H.handle) (key:K.stored)
  : Lemma
      (requires not (layout.owned n h))
      (ensures store layout n
          {local with keys=(fun other -> if other = h then Some key else local.keys other)} remote ==
        {store layout n local remote with
          keys=(fun other -> if other = h then Some key else (store layout n local remote).keys other)})
  = if layout.shared n then (
      store_keys_eta layout n {local with keys=(fun other -> if other = h then Some key else local.keys other)} remote;
      F.abstract_ext
        (store layout n {local with keys=(fun other -> if other = h then Some key else local.keys other)} remote).keys
        (fun other -> if other = h then Some key else (store layout n local remote).keys other)
    ) else
      F.abstract_ext (fun other -> if other = h then Some key else local.keys other)
        (fun other -> if other = h then Some key else (store layout n local remote).keys other)

let initial_keys_eta (n:name)
  : Lemma ((B.initial_store n).keys == (fun (h:H.raw) -> (B.initial_store n).keys h))
  = assert ((B.initial_store n).keys == (fun (h:H.raw) -> (B.initial_store n).keys h))
      by (FStar.Tactics.destruct (quote n);
          FStar.Tactics.iterAll (fun () ->
            let equality = FStar.Tactics.intro () in
            FStar.Tactics.grewrite_eq equality;
            FStar.Tactics.norm [delta_only [`%B.initial_store; `%B.seed; `%K.empty]; iota; zeta];
            FStar.Tactics.trefl ()))

let initial_store_join (layout:layout) (n:name)
  : Lemma (store layout n (B.initial_store n) (B.initial_store n) == B.initial_store n)
  = if layout.shared n then (
      initial_keys_eta n;
      store_keys_eta layout n (B.initial_store n) (B.initial_store n);
      F.abstract_ext (store layout n (B.initial_store n) (B.initial_store n)).keys (B.initial_store n).keys
    )

let initial_join (layout:layout) : Lemma (join layout (B.initial,B.initial) == B.initial)
  = FStar.Classical.forall_intro (initial_store_join layout);
    F.abstract_ext (join layout (B.initial,B.initial)).stores B.initial.stores;
    stores_eta layout B.initial B.initial;
    assert (B.initial.stores == (fun (n:name) -> B.initial.stores n)) by (FStar.Tactics.trefl ())

let local_write (layout:layout) (local remote:B.state) (n:name) (h:H.handle) (key:K.stored)
  : Lemma
      (requires not (layout.owned n h))
      (ensures join layout
          (B.replace local n {(local.stores n) with
            keys=(fun other -> if other = h then Some key else (local.stores n).keys other)},remote) ==
        B.replace (join layout (local,remote)) n
          {((join layout (local,remote)).stores n) with
            keys=(fun other -> if other = h then Some key else ((join layout (local,remote)).stores n).keys other)})
  = replace_local layout local remote n
      {(local.stores n) with keys=(fun other -> if other = h then Some key else (local.stores n).keys other)};
    store_local_write layout n (local.stores n) (remote.stores n) h key;
    F.abstract_ext
      (fun other -> if other = h then Some key else (store layout n (local.stores n) (remote.stores n)).keys other)
      (fun other -> if other = h then Some key else ((join layout (local,remote)).stores n).keys other)

let store_remote_install (layout:layout) (n:name) (local remote:K.state n) (h target:H.handle)
  (honest:bool) (key:TLS.Secrets.secret) (log:Log.log n)
  : Lemma
      (requires layout.owned n h)
      (ensures store layout n local (K.install remote h target honest key log) ==
        K.install (store layout n local remote) h target honest key log)
  = if target = h then (
      K.install_same remote h honest key log;
      K.install_same (store layout n local remote) h honest key log;
      store_remote_write layout n local remote h {K.value=key; K.honest=honest};
      store_remote_log layout n local
        {remote with keys=(fun other -> if other = h then Some {K.value=key; K.honest=honest} else remote.keys other)} log
    ) else store_remote_log layout n local remote log

let remote_install (layout:layout) (local remote:B.state) (n:name) (h target:H.handle)
  (honest:bool) (key:TLS.Secrets.secret) (log:Log.log n)
  : Lemma
      (requires layout.owned n h)
      (ensures join layout (local,B.replace remote n (K.install (remote.stores n) h target honest key log)) ==
        B.replace (join layout (local,remote)) n
          (K.install ((join layout (local,remote)).stores n) h target honest key log))
  = replace_remote layout local remote n (K.install (remote.stores n) h target honest key log);
    store_remote_install layout n (local.stores n) (remote.stores n) h target honest key log
