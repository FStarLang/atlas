module TLS.CoreSource

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module SE = TLS.StoreExtension
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare
module Prefix = SSProve.HoarePrefix

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let query (n:name) (source:H.raw) (target:H.handle) (s:B.state) : prop =
  Log.query source (s.stores n).log == Some target

let set (p:C.primitives) (policy:B.policy) (n:name) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:B.state)
  : Lemma
      (Hoare.wp (O.invoke (B.Set n level h honest key)) (B.step p policy) (query n h) s)
  = SE.set_query (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n);
    let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
    let per_result (x:E.result (H.handle & K.state n){
        match x with | E.Win -> True | E.Normal (target,next) -> SE.query_update h target (s.stores n) next}) : Lemma
      (Hoare.outcome (query n h) (B.lift_store s n x))
      = match x with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d
      (fun x -> match x with | E.Win -> True | E.Normal (target,next) -> SE.query_update h target (s.stores n) next)
      (fun x -> Hoare.outcome (query n h) (B.lift_store s n x));
    D.supported_map d (B.lift_store s n) (Hoare.outcome (query n h));
    B.set_step p policy n level h honest key s;
    Hoare.invoke (B.Set n level h honest key) (B.step p policy) (query n h) s

let sample_set (p:C.primitives) (policy:B.policy) (n:name) (h:H.handle) (honest:bool)
  (a:hash_algorithm) (sample:D.dist secret) (s:B.state)
  : Lemma
      (Hoare.wp (O.bind #B.request #B.response #secret #H.handle (O.sample sample)
        (fun value -> O.invoke (B.Set n (Some (H.level h)) h honest {K.algorithm=Some a; K.value=value})))
        (B.step p policy) (query n h) s)
  = Prefix.bind #B.request #secret #H.handle #B.state #B.response (O.sample sample)
      (fun value -> O.invoke (B.Set n (Some (H.level h)) h honest {K.algorithm=Some a; K.value=value}))
      (B.step p policy) (query n h)
      (fun value next -> set p policy n (Some (H.level h)) h honest {K.algorithm=Some a; K.value=value} next) s

let extract_eval (p:C.primitives) (policy:B.policy) (randomize:bool) (n:name) (a:hash_algorithm)
  (h:H.handle) (stored1 stored2:K.tagged & bool) (s:B.state)
  : Lemma
      (Hoare.wp
        (O.Call #B.request #B.response #H.handle (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value))
          (fun computed -> O.bind (O.sample (if randomize && snd stored2 then uniform (width a) else D.Return computed))
            (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
              {K.algorithm=Some a; K.value=key}))))
        (B.step p policy) (query n h) s)
  = Prefix.call #B.request #H.handle #B.state #B.response
      (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value))
      (fun computed -> O.bind (O.sample (if randomize && snd stored2 then uniform (width a) else D.Return computed))
        (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
          {K.algorithm=Some a; K.value=key})))
      (B.step p policy) (query n h)
      (fun computed next -> sample_set p policy n h (snd stored1 || snd stored2) a
        (if randomize && snd stored2 then uniform (width a) else D.Return computed) next) s

let extract_body (p:C.primitives) (policy:B.policy) (randomize:bool) (n:name) (a:hash_algorithm)
  (h left right:H.handle) (s:B.state)
  : Lemma
      (Hoare.wp (Core.extract_body_with_randomization randomize n a h left right)
        (B.step p policy) (query n h) s)
  = let eval = fun (stored1 stored2:K.tagged & bool) ->
      O.Call #B.request #B.response #H.handle (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value))
        (fun computed -> O.bind (O.sample (if randomize && snd stored2 then uniform (width a) else D.Return computed))
          (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
            {K.algorithm=Some a; K.value=key}))) in
    let read = fun stored1 -> O.Call (B.Get (H.name_of right) right) (eval stored1) in
    let read_law (stored1:K.tagged & bool) (next:B.state) : Lemma
      (Hoare.wp (read stored1) (B.step p policy) (query n h) next)
      = Prefix.call #B.request #H.handle #B.state #B.response
          (B.Get (H.name_of right) right) (eval stored1) (B.step p policy) (query n h)
          (fun stored2 state -> extract_eval p policy randomize n a h stored1 stored2 state) next in
    Prefix.call #B.request #H.handle #B.state #B.response
      (B.Get (H.name_of left) left) read (B.step p policy) (query n h) read_law s

let expand_eval (p:C.primitives) (policy:B.policy) (n:name) (a:hash_algorithm) (h:H.handle)
  (stored:K.tagged & bool) (label:bytes) (context:C.context) (s:B.state)
  : Lemma
      (Hoare.wp (O.Call #B.request #B.response #H.handle (B.Eval (C.ExpandInput a (fst stored).value label context))
        (fun value -> O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value})))
        (B.step p policy) (query n h) s)
  = Prefix.call #B.request #H.handle #B.state #B.response (B.Eval (C.ExpandInput a (fst stored).value label context))
      (fun value -> O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value}))
      (B.step p policy) (query n h)
      (fun value next -> set p policy n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value} next) s

let expand_body (p:C.primitives) (policy:B.policy) (n:name) (a:hash_algorithm)
  (h parent:H.handle) (label args:bytes) (s:B.state)
  : Lemma (Hoare.wp (Core.expand_body n a h parent label args) (B.step p policy) (query n h) s)
  = let eval = fun (stored:K.tagged & bool) context ->
      O.Call #B.request #B.response #H.handle (B.Eval (C.ExpandInput a (fst stored).value label context))
        (fun value -> O.invoke (B.Set n (Some (H.level h)) h (snd stored) {K.algorithm=Some a; K.value=value})) in
    let context:O.code B.request B.response C.context = if n = PSK then O.Ret (C.Raw args)
      else O.Call #B.request #B.response #C.context (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)) in
    let read = fun stored -> O.bind context (eval stored) in
    let read_law (stored:K.tagged & bool) (next:B.state) : Lemma
      (Hoare.wp (read stored) (B.step p policy) (query n h) next)
      = Prefix.bind #B.request #C.context #H.handle #B.state #B.response context (eval stored)
          (B.step p policy) (query n h)
          (fun ctx state -> expand_eval p policy n a h stored label ctx state) next in
    Prefix.call #B.request #H.handle #B.state #B.response
      (B.Get (H.name_of parent) parent) read (B.step p policy) (query n h) read_law s

let combine (p:C.primitives) (policy:B.policy) (dh:Core.dh) (x y:nat) (s:B.state)
  : Lemma (Hoare.wp (Core.combine dh x y) (B.step p policy) (query DH (H.dh_handle x y)) s)
  = if dh.group x <> dh.group y then ()
    else (
      let second = fun exponent ->
        O.Call #B.request #B.response #H.handle (B.ReadExponent y) (fun other ->
          O.invoke (B.Set DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x))
            {K.algorithm=None; K.value=dh.shared exponent y})) in
      let first = fun exponent -> match exponent with | None -> O.Fail | Some e -> second e in
      let first_law (exponent:option nat) (next:B.state) : Lemma
        (Hoare.wp (first exponent) (B.step p policy) (query DH (H.dh_handle x y)) next)
        = match exponent with
          | None -> ()
          | Some e ->
            Prefix.call #B.request #H.handle #B.state #B.response (B.ReadExponent y)
              (fun other -> O.invoke (B.Set DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x))
                {K.algorithm=None; K.value=dh.shared e y}))
              (B.step p policy) (query DH (H.dh_handle x y))
              (fun other state -> set p policy DH None (H.dh_handle x y) (Some? other && dh.trusted (dh.group x))
                {K.algorithm=None; K.value=dh.shared e y} state) next in
      Prefix.call #B.request #H.handle #B.state #B.response
        (B.ReadExponent x) first (B.step p policy) (query DH (H.dh_handle x y)) first_law s
    )

unfold let post (q:Core.request) : Core.response q -> B.state -> prop =
  match q as request returns Core.response request -> B.state -> prop with
  | Core.Register id a _ _ -> query PSK (H.ApplicationPSK id a)
  | Core.Combine x y -> query DH (H.dh_handle x y)
  | Core.Extract n left right -> query n (H.Extract n left right)
  | Core.Expand n parent resuming args ->
    (fun target s -> match Core.label n resuming with
     | None -> False | Some label -> query n (H.Expand n label parent args) target s)
  | Core.Generate _ | Core.GetOutput _ -> (fun _ _ -> True)

let implementation (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (q:Core.request) (s:B.state)
  : Lemma (Hoare.wp (Core.implementation dh randomize limit q) (B.step p policy) (post q) s)
  = (match q as request returns
      (s:B.state -> Lemma (Hoare.wp (Core.implementation dh randomize limit request)
        (B.step p policy) (post request) s)) with
    | Core.Register id a honest key -> fun s ->
      set p policy PSK (Some 0) (H.ApplicationPSK id a) honest {K.algorithm=Some a; K.value=key} s
    | Core.Combine x y -> fun s -> combine p policy dh x y s
    | Core.Extract n left right -> fun s ->
      let h = H.Extract n left right in
      if not (H.valid h) || H.level h > limit then ()
      else (match H.algorithm h with
        | None -> ()
        | Some a -> extract_body p policy (randomize && n = HS) n a h left right s)
    | Core.Expand n parent resuming args -> fun s ->
      (match Core.label n resuming with
       | None -> ()
       | Some label ->
         let h = H.Expand n label parent args in
         if not (H.valid h) || H.level h > limit then ()
         else (match H.algorithm h with
           | None -> ()
           | Some a ->
             expand_body p policy n a h parent label args s;
             Hoare.consequence (Core.expand_body n a h parent label args) (B.step p policy)
               (query n h) (post (Core.Expand n parent resuming args)) s))
    | Core.Generate group -> fun s -> Prefix.trivial (Core.generate dh group) (B.step p policy) s
    | Core.GetOutput h -> fun s ->
      Prefix.trivial (O.invoke (B.Get (H.name_of h) h)) (B.step p policy) s) s

let core (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (q:Core.request) (s:B.state)
  : Lemma
      (D.supported (E.run (Core.implementation dh randomize limit q) (B.step p policy) s)
        (Hoare.outcome (post q)))
  = implementation p policy dh randomize limit q s;
    Hoare.sound (Core.implementation dh randomize limit q) (B.step p policy) (post q) s
