module TLS.Derivation

open TLS.Types
module D = SSProve.Distribution
module F = SSProve.Finite
module O = SSProve.Oracle
module Dep = TLS.Dependencies

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

// Names and levels retain the imported procedure identities, separately from handles.
type request =
  | ReadKey : name -> nat -> handle -> request
  | WriteKey : name -> nat -> handle -> bool -> key -> request
  | Hash : nat -> request

unfold let response (q:request) : Type0 =
  match q with
  | ReadKey _ _ _ -> key & bool
  | WriteKey _ _ _ _ _ -> handle
  | Hash _ -> nat

noeq type operations (label:Type0) = {
  labels: name -> bool -> D.dist label;
  extract_handle: name -> handle -> handle -> D.dist handle;
  expand_handle: name -> label -> handle -> nat -> D.dist handle;
  extract: key -> key -> D.dist key;
  expand: key -> label -> nat -> D.dist key
}

unfold let call (#a:Type0) (q:request) (k:response q -> O.code request response a)
  : O.code request response a = O.Call #request #response q k

let xtr (#label:Type0) (ops:operations label) (n:name) (level:nat) (ideal:bool)
  (left right:handle) : O.code request response handle =
  O.bind #request #response #handle #handle (O.sample #request #response (ops.extract_handle n left right)) (fun h ->
    call #handle (ReadKey (fst (Dep.parents n)) level left) (fun kh1 ->
      call #handle (ReadKey (snd (Dep.parents n)) level right) (fun kh2 ->
        O.bind #request #response #key #handle (O.sample #request #response (ops.extract (fst kh1) (fst kh2))) (fun k ->
          O.bind #request #response #key #handle (O.sample #request #response
            (if ideal && snd kh2
             then D.map (tag k.key_algorithm) (F.uniform (BOT::all_names))
             else D.Return k)) (fun derived ->
            call #handle (WriteKey n level h (snd kh1 || snd kh2) derived)
              (fun result -> O.Ret #request #response #handle result))))))

let xpd (#label:Type0) (ops:operations label) (n:name) (level:nat)
  (parent:handle) (resuming:bool) (args:nat) : O.code request response handle =
  O.bind #request #response #label #handle (O.sample #request #response (ops.labels n resuming)) (fun label ->
    O.bind #request #response #handle #handle (O.sample #request #response (ops.expand_handle n label parent args)) (fun h ->
      call #handle (ReadKey (fst (Dep.parents n)) level parent) (fun kh ->
        if n = PSK then
          O.bind #request #response #key #handle (O.sample #request #response (ops.expand (fst kh) label args)) (fun derived ->
            call #handle (WriteKey n (level+1) h (snd kh) derived) (fun result -> O.Ret #request #response #handle result))
        else
          call #handle (Hash args) (fun digest ->
            O.bind #request #response #key #handle (O.sample #request #response (ops.expand (fst kh) label digest)) (fun derived ->
              call #handle (WriteKey n level h (snd kh) derived) (fun result -> O.Ret #request #response #handle result))))))
