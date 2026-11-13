module TLS.Components

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module C = TLS.Crypto
module D = SSProve.Distribution
module E = SSProve.Stopped
module F = SSProve.Function

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type policy = {
  ideal:name -> nat -> bool;
  pattern:name -> Log.pattern;
  mapping:name -> Log.mapping;
  reject_collision:C.kind -> bool
}

type request =
  | Get : name -> H.handle -> request
  | Set : name -> option nat -> H.handle -> bool -> K.tagged -> request
  | QueryLog : name -> H.handle -> request
  | Unique : n:name -> Log.named_handle n -> bool -> secret -> request
  | Eval : C.input -> request
  | ReadExponent : nat -> request
  | WriteExponent : nat -> nat -> request

unfold let response (q:request) : Type0 =
  match q with
  | Get _ _ -> K.tagged & bool
  | Set _ _ _ _ _ | Unique _ _ _ _ -> H.handle
  | QueryLog _ _ -> option H.handle
  | Eval _ -> secret
  | ReadExponent _ -> option nat
  | WriteExponent _ _ -> unit

noeq type state = {
  stores:n:name -> K.state n;
  crypto:C.table;
  exponents:nat -> option nat
}

let seed (#n:name) (h:Log.named_handle n) (value:secret) (s:K.state n) : K.state n =
  {keys=(fun other -> if other = h then Some {K.value=value; K.honest=false} else s.keys other);
   log=Log.put {Log.source=h; Log.target=h; Log.honest=false; Log.value=value} s.log}

let initial_store (n:name) : K.state n =
  match n with
  | PSK ->
    seed (H.NoPSK SHA256) (zeros 256)
      (seed (H.NoPSK SHA384) (zeros 384)
        (seed (H.NoPSK SHA512) (zeros 512) (K.empty n)))
  | DH ->
    seed (H.NoDH SHA256) (zeros 256)
      (seed (H.NoDH SHA384) (zeros 384)
        (seed (H.NoDH SHA512) (zeros 512) (K.empty n)))
  | ZERO_IKM ->
    seed (H.ZeroIKM SHA256) (zeros 256)
      (seed (H.ZeroIKM SHA384) (zeros 384)
        (seed (H.ZeroIKM SHA512) (zeros 512) (K.empty n)))
  | ZERO_SALT -> seed H.ZeroSalt [false] (K.empty n)
  | _ -> K.empty n

let initial : state =
  {stores=initial_store; crypto=[]; exponents=(fun _ -> None)}

let replace (s:state) (n:name) (next:K.state n) : state =
  {s with stores=(fun other -> if other = n then next else s.stores other)}

unfold let lift_store (s:state) (n:name) (outcome:E.result (H.handle & K.state n))
  : E.result (H.handle & state) =
  match outcome with
  | E.Win -> E.Win
  | E.Normal (h,next) -> E.Normal (h,replace s n next)

let unique_result (s:state) (n:name) (answer:Log.answer n)
  : D.dist (E.result (H.handle & state)) =
  match answer with
  | Log.Rejected -> D.Abort
  | Log.Won -> D.Return E.Win
  | Log.Logged target log ->
    D.Return (E.Normal (target,replace s n {(s.stores n) with log=log}))

let step (p:C.primitives) (policy:policy) (q:request) (s:state)
  : D.dist (E.result (response q & state)) =
  match q as q' returns D.dist (E.result (response q' & state)) with
  | Get n h -> D.map (fun v -> E.Normal (v,s)) (K.get h (s.stores n))
  | Set n level h honest key ->
    D.map (lift_store s n)
      (K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n)
        level h honest key (s.stores n))
  | QueryLog n h -> D.Return (E.Normal (Log.query h (s.stores n).log,s))
  | Unique n h honest key ->
    unique_result s n (Log.unq (policy.pattern n) (policy.mapping n) h honest key (s.stores n).log)
  | Eval x ->
    let value = C.evaluate p x in
    if policy.reject_collision (C.kind_of x) && C.collision x value s.crypto then D.Abort
    else D.Return (E.Normal (value,{s with crypto=C.record x value s.crypto}))
  | ReadExponent x -> D.Return (E.Normal (s.exponents x,s))
  | WriteExponent x e ->
    D.Return (E.Normal ((),{s with exponents=(fun other -> if other = x then Some e else s.exponents other)}))

let replace_frame (s:state) (n other:name) (next:K.state n) (h:H.raw)
  : Lemma
      (requires n <> other)
      (ensures (replace s n next).stores other == s.stores other)
  = ()

let write_exponent_step (p:C.primitives) (policy:policy) (x e:nat) (s:state)
  : Lemma
      (step p policy (WriteExponent x e) s ==
       D.Return (E.Normal ((),{s with exponents=(fun other -> if other = x then Some e else s.exponents other)})))
  = assert (step p policy (WriteExponent x e) s ==
       D.Return (E.Normal ((),{s with exponents=(fun other -> if other = x then Some e else s.exponents other)})))
      by (FStar.Tactics.trefl ())

let replace_eta (s:state) (n:name) (next:K.state n)
  : Lemma ((replace s n next).stores == (fun (other:name) -> (replace s n next).stores other))
  = assert ((replace s n next).stores == (fun (other:name) -> (replace s n next).stores other))
      by (FStar.Tactics.trefl ())

let replace_twice (s:state) (n:name) (first next:K.state n)
  : Lemma (replace (replace s n first) n next == replace s n next)
  = F.abstract_ext (replace (replace s n first) n next).stores (replace s n next).stores;
    replace_eta (replace s n first) n next;
    replace_eta s n next

let replace_self (s:state) (n:name)
  : Lemma
      (requires s.stores == (fun (other:name) -> s.stores other))
      (ensures replace s n (s.stores n) == s)
  = F.abstract_ext (replace s n (s.stores n)).stores s.stores;
    replace_eta s n (s.stores n)

let set_step (p:C.primitives) (policy:policy) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:state)
  : Lemma
      (step p policy (Set n level h honest key) s ==
       D.map (lift_store s n)
         (K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n)
           level h honest key (s.stores n)))
  = assert (step p policy (Set n level h honest key) s ==
       D.map (lift_store s n)
         (K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n)
           level h honest key (s.stores n)))
      by (FStar.Tactics.trefl ())

let set_level (p:C.primitives) (policy:policy) (n:name) (left right:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:state)
  : Lemma
      (requires
        (match left with | None -> True | Some l -> H.level h == l) /\
        (match right with | None -> True | Some l -> H.level h == l))
      (ensures step p policy (Set n left h honest key) s == step p policy (Set n right h honest key) s)
  = K.set_level (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n)
      left right h honest key (s.stores n);
    set_step p policy n left h honest key s;
    set_step p policy n right h honest key s
