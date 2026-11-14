module Atlas.KeySchedule.Plan

module H = TLS.Handles
module B = TLS.Components
module Core = TLS.Core
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module N = Atlas.KeySchedule.Constants
module Encoding = Atlas.KeySchedule.Encoding
module Execution = Atlas.KeySchedule.DerivationExecution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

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
