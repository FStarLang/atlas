module Atlas.KeySchedule.DHExecution

open FStar.Real
module C = TLS13.Crypto.Spec
module P = TLS.Crypto
module Core = TLS.Core
module B = TLS.Components
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Entropy = Atlas.KeySchedule.Entropy

let written (f:X.functions) (seed:C.x25519_private) (s:B.state) : B.state =
  let public = DH.encode (f.public seed) in
  {s with exponents=(fun other ->
    if other = public then Some (DH.encode seed) else s.exponents other)}

val generate (p:P.primitives) (policy:B.policy) (f:X.functions)
  (s:B.state) (test:E.result (nat & B.state) -> Tot real)
  : Lemma
      (D.expect (E.run (Core.generate (DH.completion f) DH.group_id)
        (B.step p policy) s) test ==
       D.expect (Entropy.sample 32) (fun seed ->
         test (E.Normal (DH.encode (f.public seed),written f seed s))))

let pair_after (f:X.functions) (client:nat) : O.code B.request B.response (nat & nat) =
  O.bind (Core.generate (DH.completion f) DH.group_id) (fun server ->
    O.Ret (client,server))

let pair (f:X.functions) : O.code B.request B.response (nat & nat) =
  O.bind (Core.generate (DH.completion f) DH.group_id) (pair_after f)

val generate_pair (p:P.primitives) (policy:B.policy) (f:X.functions)
  (s:B.state) (test:E.result ((nat & nat) & B.state) -> Tot real)
  : Lemma
      (D.expect (E.run (pair f) (B.step p policy) s) test ==
       D.expect (Entropy.independent 32 32) (fun (client,server) ->
         test (E.Normal ((DH.encode (f.public client),DH.encode (f.public server)),
           written f server (written f client s)))))

// Equal public shares may overwrite an exponent. No seed-injectivity
// assumption is needed to preserve the combined key.
val combine_pair (p:P.primitives) (policy:B.policy)
  (f:X.functions{X.realizes f}) (client server:C.x25519_private) (s:B.state)
  : Lemma
      (let x = DH.encode (f.public client) in
       let y = DH.encode (f.public server) in
       let next = written f server (written f client s) in
       E.run (Core.combine (DH.completion f) x y) (B.step p policy) next ==
       B.step p policy
         (B.Set TLS.Types.DH None (H.dh_handle x y) true
           {K.algorithm=None; K.value=DH.shared f (DH.encode client) y}) next)

let combined (f:X.functions) (client server:C.x25519_private) : B.state =
  let x = DH.encode (f.public client) in
  let y = DH.encode (f.public server) in
  let h = H.dh_handle x y in
  let value = DH.shared f (DH.encode client) y in
  let next = written f server (written f client B.initial) in
  B.replace next TLS.Types.DH
    (K.install (next.stores TLS.Types.DH) h h true value
      (Log.put {Log.source=h; Log.target=h; Log.honest=true; Log.value=value}
        (next.stores TLS.Types.DH).log))

val combine_initialized (p:P.primitives) (f:X.functions{X.realizes f})
  (client server:C.x25519_private)
  : Lemma
      (let x = DH.encode (f.public client) in
       let y = DH.encode (f.public server) in
       let next = written f server (written f client B.initial) in
       let h = H.dh_handle x y in
       let value = DH.shared f (DH.encode client) y in
       E.run (Core.combine (DH.completion f) x y) (B.step p Core.real_policy) next ==
         D.Return (E.Normal (h,combined f client server)) /\
       ((combined f client server).stores TLS.Types.DH).keys h ==
         Some {K.value=value; K.honest=true} /\
       Log.lookup h ((combined f client server).stores TLS.Types.DH).log.entries ==
         Some {Log.source=h; Log.target=h; Log.honest=true; Log.value=value})

let combine_shares (f:X.functions) (shares:nat & nat) : O.code B.request B.response H.handle =
  Core.combine (DH.completion f) (fst shares) (snd shares)

let exchange (f:X.functions) : O.code B.request B.response H.handle =
  O.bind (pair f) (combine_shares f)

val exchange_realized (p:P.primitives) (f:X.functions{X.realizes f})
  (test:E.result (H.handle & B.state) -> Tot real)
  : Lemma
      (D.expect (E.run (exchange f) (B.step p Core.real_policy) B.initial) test ==
       D.expect (Entropy.independent 32 32) (fun (client,server) ->
         test (E.Normal
           (H.dh_handle (DH.encode (f.public client)) (DH.encode (f.public server)),
            combined f client server))))
