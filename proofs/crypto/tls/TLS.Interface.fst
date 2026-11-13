module TLS.Interface

open TLS.Types
module Dep = TLS.Dependencies
module X = TLS.Derivation
module O = SSProve.Oracle

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type output_handle = h:handle{Dep.is_output h.handle_name}

// This adapter is for the symbolic procedure bodies; it does not implement DH.
type query =
  | Extract : name -> nat -> handle -> handle -> query
  | Expand : name -> nat -> handle -> bool -> nat -> query
  | GetOutput : nat -> output_handle -> query

unfold let response (q:query) : Type0 =
  match q with
  | Extract _ _ _ _ | Expand _ _ _ _ _ -> handle
  | GetOutput _ _ -> key & bool

let implementation (#label:Type0) (ops:X.operations label) (ideal_extract:bool)
  (q:query) : O.code X.request X.response (response q) =
  match q with
  | Extract n level left right ->
    if FStar.List.Tot.mem n Dep.extract_names &&
       left.handle_name = fst (Dep.parents n) &&
       right.handle_name = snd (Dep.parents n) &&
       left.handle_algorithm = right.handle_algorithm
    then X.xtr ops n level ideal_extract left right
    else O.Fail
  | Expand n level parent resuming args ->
    if FStar.List.Tot.mem n Dep.expand_names &&
       parent.handle_name = fst (Dep.parents n)
    then X.xpd ops n level parent resuming args
    else O.Fail
  | GetOutput level h ->
    O.Call #X.request #X.response (X.ReadKey h.handle_name level h) O.Ret

let public_reads_are_leaves (level:nat) (h:output_handle) (child:name)
  : Lemma
      (fst (Dep.parents child) <> h.handle_name /\
       snd (Dep.parents child) <> h.handle_name)
  = Dep.outputs_are_leaves h.handle_name child

let internal_keys_cannot_be_requested (h:handle)
  : Lemma
      (requires FStar.List.Tot.mem h.handle_name Dep.input_names)
      (ensures not (Dep.is_output h.handle_name))
  = Dep.output_internal_disjoint h.handle_name
