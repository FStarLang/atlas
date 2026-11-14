module Atlas.KeySchedule.Plan

module H = TLS.Handles
module B = TLS.Components
module Core = TLS.Core
module Check = TLS.Check
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module N = Atlas.KeySchedule.Constants
module Encoding = Atlas.KeySchedule.Encoding
module Execution = Atlas.KeySchedule.DerivationExecution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec split p s first second =
  match first with
  | [] -> ()
  | e::rest -> split p (advance p s e) rest second

let rec operation_member e entries =
  match entries with
  | [] -> ()
  | first::rest ->
    if e <> first then operation_member e rest

let rec run p dh s entries =
  match entries with
  | [] -> ()
  | e::rest ->
    let h = handle e in
    let next = advance p s e in
    (match e.operation with
     | ExtractNode n left right ->
       Execution.extract p 0 s n left right h e.key;
       E.call_normal (Core.Extract n left right) (fun _ -> program (operations rest))
         (handler p dh) s next h
     | ExpandNode n parent args ->
       N.labels n;
       Execution.expand p 0 s n parent false (Encoding.from_bytes (N.label n)) args h e.key;
       E.call_normal (Core.Expand n parent false args) (fun _ -> program (operations rest))
         (handler p dh) s next h);
    run p dh next rest

let linked p dh s entries test =
  run p dh s entries;
  E.run_link (program (operations entries)) (Core.implementation dh false 0) (B.step p Core.real_policy) s test;
  assert (handler p dh ==
    (fun q state -> E.run (Core.implementation dh false 0 q) (B.step p Core.real_policy) state))
    by (FStar.Tactics.trefl ())

let rec bounded ops =
  match ops with
  | [] -> ()
  | op::rest ->
    bounded rest;
    match op with
    | ExtractNode _ _ _ | ExpandNode _ _ _ -> ()

let rec run_checked p parse dh s entries =
  match entries with
  | [] -> ()
  | e::rest ->
    let h = handle e in
    let next = advance p s e in
    (match e.operation with
     | ExtractNode n left right ->
       Execution.extract p 0 s n left right h e.key;
       E.run_invoke (Core.Extract n left right) (handler p dh) s;
       E.call_normal (Core.Extract n left right) (fun _ -> program (operations rest))
         (checked_handler p parse dh) s next h
     | ExpandNode n parent args ->
       N.labels n;
       Execution.expand p 0 s n parent false (Encoding.from_bytes (N.label n)) args h e.key;
       assert (Check.front parse (Core.Expand n parent false args) ==
         O.invoke (Core.Expand n parent false args));
       E.run_invoke (Core.Expand n parent false args) (handler p dh) s;
       E.call_normal (Core.Expand n parent false args) (fun _ -> program (operations rest))
         (checked_handler p parse dh) s next h);
    run_checked p parse dh next rest

#push-options "--fuel 0 --ifuel 0"
let interpret_checked #a p parse dh s code test =
  E.run_link code (Check.front parse) (handler p dh) s test;
  E.run_link (O.link code (Check.front parse))
    (Core.implementation dh false 0) (B.step p Core.real_policy) s test;
  SSProve.Access.run_link_composition code
    (Check.front parse) (Core.implementation dh false 0) (B.step p Core.real_policy) s test;
  assert (E.run (O.link code (Check.front parse)) (handler p dh) s ==
    E.run (O.link code (Check.front parse))
      (fun q state -> E.run (Core.implementation dh false 0 q) (B.step p Core.real_policy) state) s)
    by (FStar.Tactics.trefl ());
  assert (E.run code (checked_handler p parse dh) s ==
    E.run code
      (fun q state -> E.run (Check.front parse q) (handler p dh) state) s)
    by (FStar.Tactics.trefl ());
  assert (O.link code (Check.implementation parse dh false 0) ==
    O.link code
      (fun q -> O.link (Check.front parse q) (Core.implementation dh false 0)))
    by (FStar.Tactics.trefl ())

let linked_checked p parse dh s entries test =
  run_checked p parse dh s entries;
  interpret_checked p parse dh s (program (operations entries)) test;
  assert (D.expect (D.Return (E.Normal ((),finish p s entries))) test ==
    test (E.Normal ((),finish p s entries))) by (FStar.Tactics.trefl ())
#pop-options
