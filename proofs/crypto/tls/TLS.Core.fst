module TLS.Core

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module Dep = TLS.Dependencies
module K = TLS.Store
module Log = TLS.Log
module C = TLS.Crypto
module B = TLS.Components
module Labels = TLS.KeySchedule
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let label (n:name) (resuming:bool) : option bytes =
  match n with
  | PSK -> Some [114;101;115;117;109;112;116;105;111;110]
  | EAM -> Some (Labels.label_bytes Labels.Exporter)
  | BOT -> None
  | _ ->
    match Labels.labels (to_tls n) resuming with
    | Labels.Success label -> Some label
    | Labels.Failure _ -> None

(* [group] says which shares may be combined; [origin] is the group a share's
   [Generate] request must have named.  For Diffie-Hellman they coincide; a
   KEM responder's group names the initiator share it encapsulates to.
   [trusted x y] says whether combining two generated shares may count as
   honest: an analysis that does not rely on a group's hardness marks it
   untrusted, and a KEM trusts only an initiator paired with a responder. *)
noeq type dh = {
  group:nat -> nat;
  origin:nat -> nat;
  trusted:nat -> nat -> bool;
  sample_exponent:nat -> D.dist nat;
  public_share:nat -> nat -> nat;
  shared:nat -> nat -> secret
}

type request =
  | Register : nat -> hash_algorithm -> bool -> secret -> request
  | Generate : nat -> request
  | Combine : nat -> nat -> request
  | Extract : name -> H.handle -> H.handle -> request
  | Expand : name -> H.handle -> bool -> bytes -> request
  | GetOutput : H.output_handle -> request

unfold let response (q:request) : Type0 =
  match q with
  | Generate _ -> nat
  | GetOutput _ -> K.tagged & bool
  | _ -> H.handle

let extract_body_with_randomization (randomize:bool) (n:name) (a:hash_algorithm) (h left right:H.handle)
  : O.code B.request B.response H.handle =
  O.Call (B.Get (H.name_of left) left) (fun (stored1:K.tagged & bool) ->
  O.Call (B.Get (H.name_of right) right) (fun (stored2:K.tagged & bool) ->
  O.Call (B.Eval (C.ExtractInput a (fst stored1).value (fst stored2).value)) (fun computed ->
    O.bind #B.request #B.response #secret #H.handle
      (O.sample (if randomize && snd stored2 then uniform (width a) else D.Return computed))
      (fun key -> O.invoke (B.Set n (Some (H.level h)) h (snd stored1 || snd stored2)
        {K.algorithm=Some a; K.value=key})))))

let extract_body (randomize_dh:bool) (n:name) (a:hash_algorithm) (h left right:H.handle)
  : O.code B.request B.response H.handle =
  extract_body_with_randomization (randomize_dh && n = HS) n a h left right

let extract (randomize_dh:bool) (max_level:nat) (n:name) (left right:H.handle)
  : O.code B.request B.response H.handle =
  let h = H.Extract n left right in
  if not (H.valid h) || H.level h > max_level then O.Fail
  else
    match H.algorithm h with
    | None -> O.Fail
    | Some a -> extract_body randomize_dh n a h left right

let extract_randomization (randomize1 randomize2:bool) (max_level:nat)
  (n:name) (left right:H.handle)
  : Lemma
      (requires (randomize1 && n = HS) == (randomize2 && n = HS))
      (ensures extract randomize1 max_level n left right == extract randomize2 max_level n left right)
  = let h = H.Extract n left right in
    if H.valid h && H.level h <= max_level then
      match H.algorithm h with | None | Some _ -> ()

let expand_body (n:name) (a:hash_algorithm) (h parent:H.handle) (label args:bytes)
  : O.code B.request B.response H.handle =
  O.Call (B.Get (H.name_of parent) parent) (fun (stored:K.tagged & bool) ->
    O.bind #B.request #B.response #C.context #H.handle
      (if n = PSK then O.Ret (C.Raw args)
       else O.Call (B.Eval (C.HashInput a args)) (fun digest -> O.Ret (C.Digest digest)))
      (fun context ->
        O.Call (B.Eval (C.ExpandInput a (fst stored).value label context)) (fun value ->
          O.invoke (B.Set n (Some (H.level h)) h (snd stored)
            {K.algorithm=Some a; K.value=value}))))

let expand (max_level:nat) (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  : O.code B.request B.response H.handle =
  match label n resuming with
  | None -> O.Fail
  | Some label ->
    let h = H.Expand n label parent args in
    if not (H.valid h) || H.level h > max_level then O.Fail
    else
      match H.algorithm h with
      | None -> O.Fail
      | Some a -> expand_body n a h parent label args

let generate (dh:dh) (group:nat) : O.code B.request B.response nat =
  O.bind #B.request #B.response #nat #nat (O.sample (dh.sample_exponent group)) (fun exponent ->
    if dh.origin (dh.public_share group exponent) <> group then O.Fail
    else O.Call (B.WriteExponent (dh.public_share group exponent) exponent) (fun _ -> O.Ret (dh.public_share group exponent)))

let combine (dh:dh) (x y:nat) : O.code B.request B.response H.handle =
  if dh.group x <> dh.group y then O.Fail
  else O.Call (B.ReadExponent x) (fun exponent ->
    match exponent with
    | None -> O.Fail
    | Some e ->
      O.Call (B.ReadExponent y) (fun other ->
        O.invoke (B.Set DH None (H.dh_handle x y) (Some? other && dh.trusted x y)
          {K.algorithm=None; K.value=dh.shared e y})))

let implementation (dh:dh) (randomize_dh:bool) (max_level:nat) (q:request)
  : O.code B.request B.response (response q) =
  match q as q' returns O.code B.request B.response (response q') with
  | Register id a honest key ->
    O.invoke (B.Set PSK (Some 0) (H.ApplicationPSK id a) honest {K.algorithm=Some a; K.value=key})
  | Generate group -> generate dh group
  | Combine x y -> combine dh x y
  | Extract n left right -> extract randomize_dh max_level n left right
  | Expand n parent resuming args -> expand max_level n parent resuming args
  | GetOutput h -> O.invoke (B.Get (H.name_of h) h)

let real_policy : B.policy = {
  ideal=(fun n level -> n = PSK && level = 0);
  pattern=(fun n -> if n = PSK then Log.A else Log.Z);
  mapping=(fun _ -> Log.NoMap);
  reject_collision=(fun _ -> false)
}

let output_ideal_policy : B.policy = {
  real_policy with
  ideal=(fun n level -> Dep.is_output n || (n = PSK && level = 0));
  pattern=(fun n -> if Dep.is_output n then Log.F else real_policy.pattern n)
}

let observe (p:C.primitives) (dh:dh) (policy:B.policy)
  (randomize_dh:bool) (max_level:nat) (adversary:O.code request response bool)
  (on_win:bool) : D.dist bool =
  E.observe (O.link adversary (implementation dh randomize_dh max_level))
    (B.step p policy) (D.Return B.initial) on_win
