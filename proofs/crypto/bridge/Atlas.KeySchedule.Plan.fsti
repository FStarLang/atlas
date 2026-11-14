module Atlas.KeySchedule.Plan

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module P = TLS.Provenance
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module L = FStar.List.Tot
module N = Atlas.KeySchedule.Constants
module Encoding = Atlas.KeySchedule.Encoding
module Execution = Atlas.KeySchedule.DerivationExecution

type operation =
  | ExtractNode : n:name{n == ES \/ n == HS \/ n == AS} -> H.handle -> H.handle -> operation
  | ExpandNode : N.derived_name -> H.handle -> bytes -> operation

let target (op:operation) : H.raw =
  match op with
  | ExtractNode n left right -> H.Extract n left right
  | ExpandNode n parent args -> H.Expand n (Encoding.from_bytes (N.label n)) parent args

let valid (op:operation) : bool =
  H.valid (target op) && H.level (target op) = 0 && H.algorithm (target op) = Some SHA256

type legal_operation = op:operation{valid op}

type entry = {
  operation:legal_operation;
  key:K.stored
}

let address (op:legal_operation) : h:H.handle{H.level h == 0 /\ H.algorithm h == Some SHA256} =
  target op

let handle (e:entry) : h:H.handle{H.level h == 0 /\ H.algorithm h == Some SHA256} =
  address e.operation

let advance (p:C.primitives) (s:B.state) (e:entry) : B.state =
  Execution.installed p s (handle e) e.key

let rec ready (p:C.primitives) (s:B.state) (entries:list entry) : Tot prop (decreases entries) =
  match entries with
  | [] -> True
  | e::rest ->
    P.expected p s (handle e) == Some e.key /\
    Log.query (handle e) (s.stores (H.name_of (handle e))).log == None /\
    ready p (advance p s e) rest

let rec finish (p:C.primitives) (s:B.state) (entries:list entry) : Tot B.state (decreases entries) =
  match entries with
  | [] -> s
  | e::rest -> finish p (advance p s e) rest

let operations (entries:list entry) : list legal_operation =
  L.map (fun e -> e.operation) entries

val split (p:C.primitives) (s:B.state) (first second:list entry)
  : Lemma
      (requires ready p s (L.append first second))
      (ensures ready p s first /\ ready p (finish p s first) second /\
        finish p s (L.append first second) == finish p (finish p s first) second)
      (decreases first)

val operation_member (e:entry) (entries:list entry)
  : Lemma
      (requires L.mem e entries)
      (ensures L.mem e.operation (operations entries))
      (decreases entries)

let rec program (ops:list legal_operation) : Tot (O.code Core.request Core.response unit) (decreases ops) =
  match ops with
  | [] -> O.Ret ()
  | op::rest ->
    match op with
    | ExtractNode n left right -> O.Call (Core.Extract n left right) (fun _ -> program rest)
    | ExpandNode n parent args -> O.Call (Core.Expand n parent false args) (fun _ -> program rest)

let handler (p:C.primitives) (dh:Core.dh) : E.handler Core.request Core.response B.state =
  fun q s -> E.run (Core.implementation dh false 0 q) (B.step p Core.real_policy) s

val run (p:C.primitives) (dh:Core.dh) (s:B.state) (entries:list entry)
  : Lemma
      (requires ready p s entries)
      (ensures E.run (program (operations entries)) (handler p dh) s ==
        D.Return (E.Normal ((),finish p s entries)))
      (decreases entries)

val linked (p:C.primitives) (dh:Core.dh) (s:B.state) (entries:list entry)
  (test:E.result (unit & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires ready p s entries)
      (ensures D.expect
        (E.run (O.link (program (operations entries)) (Core.implementation dh false 0))
          (B.step p Core.real_policy) s) test ==
        test (E.Normal ((),finish p s entries)))

val bounded (ops:list legal_operation)
  : Lemma (Q.bounded (program ops) (L.length ops))

let authorized (parse:Check.transcript) (op:legal_operation) : prop =
  match op with
  | ExtractNode _ _ _ -> True
  | ExpandNode n parent args -> Check.check parse n parent false args == O.Ret ()

let checked_handler (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  : E.handler Core.request Core.response B.state =
  fun q s -> E.run (Check.front parse q) (handler p dh) s

val run_checked (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (s:B.state) (entries:list entry)
  : Lemma
      (requires ready p s entries /\
        (forall e. L.mem e entries ==> authorized parse e.operation))
      (ensures E.run (program (operations entries)) (checked_handler p parse dh) s ==
        D.Return (E.Normal ((),finish p s entries)))
      (decreases entries)

val interpret_checked (#a:Type0) (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (s:B.state) (code:O.code Core.request Core.response a)
  (test:E.result (a & B.state) -> Tot FStar.Real.real)
  : Lemma
      (D.expect
        (E.run (O.link code (Check.implementation parse dh false 0)) (B.step p Core.real_policy) s) test ==
       D.expect (E.run code (checked_handler p parse dh) s) test)

val linked_checked (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (s:B.state) (entries:list entry) (test:E.result (unit & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires ready p s entries /\
        (forall e. L.mem e entries ==> authorized parse e.operation))
      (ensures D.expect
        (E.run (O.link (program (operations entries)) (Check.implementation parse dh false 0))
          (B.step p Core.real_policy) s) test ==
        test (E.Normal ((),finish p s entries)))
