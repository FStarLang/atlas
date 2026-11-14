module Atlas.KeySchedule.DerivationExecution

module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module P = TLS.Provenance
module M = TLS.MappingEvaluation
module D = SSProve.Distribution
module E = SSProve.Stopped

let installed (p:C.primitives) (s:B.state) (h:H.handle) (key:K.stored) : B.state =
  let next = M.after p s h in
  let n = H.name_of h in
  B.replace next n
    (K.install (next.stores n) h h key.honest key.value
      (Log.put {Log.source=h; Log.target=h; Log.honest=key.honest; Log.value=key.value}
        (next.stores n).log))

val fresh_result (p:C.primitives) (s:B.state) (h:H.handle) (key:K.stored)
  : Lemma
      (requires P.derived h /\ P.expected p s h == Some key /\
        Log.query h (s.stores (H.name_of h)).log == None)
      (ensures M.result p Core.real_policy s h ==
        D.Return (E.Normal (h,installed p s h key)))

val installed_row (p:C.primitives) (s:B.state) (h:H.handle) (key:K.stored)
  : Lemma
      (((installed p s h key).stores (H.name_of h)).keys h == Some key /\
       Log.lookup h ((installed p s h key).stores (H.name_of h)).log.entries ==
         Some {Log.source=h; Log.target=h; Log.honest=key.honest; Log.value=key.value})

val installed_frame (p:C.primitives) (s:B.state) (h:H.handle) (key:K.stored)
  (other:TLS.Types.name{other <> H.name_of h})
  : Lemma ((installed p s h key).stores other == s.stores other)

val extract (p:C.primitives) (limit:nat) (s:B.state)
  (n:TLS.Types.name) (left right:H.handle)
  (h:H.handle{h == H.Extract n left right}) (key:K.stored)
  : Lemma
      (requires H.level h <= limit /\ Some? (H.algorithm h) /\
        P.expected p s h == Some key /\ Log.query h (s.stores n).log == None)
      (ensures E.run (Core.extract false limit n left right) (B.step p Core.real_policy) s ==
        D.Return (E.Normal (h,installed p s h key)))

val expand (p:C.primitives) (limit:nat) (s:B.state)
  (n:TLS.Types.name) (parent:H.handle) (resuming:bool) (label args:TLS.Types.bytes)
  (h:H.handle{h == H.Expand n label parent args}) (key:K.stored)
  : Lemma
      (requires H.level h <= limit /\ Some? (H.algorithm h) /\
        Core.label n resuming == Some label /\
        P.expected p s h == Some key /\ Log.query h (s.stores n).log == None)
      (ensures E.run (Core.expand limit n parent resuming args) (B.step p Core.real_policy) s ==
        D.Return (E.Normal (h,installed p s h key)))
