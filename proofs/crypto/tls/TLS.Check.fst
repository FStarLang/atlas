module TLS.Check

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module Core = TLS.Core
module B = TLS.Components
module Labels = TLS.KeySchedule
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module C = TLS.Crypto
module Access = SSProve.Access

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type handshake_mode = | WithoutPSK : hash_algorithm -> handshake_mode | WithPSK

// Mode describes the selected PSK, not merely whether ClientHello offered one.
noeq type transcript = {
  mode:bytes -> option handshake_mode;
  binder:bytes -> option (bytes & secret);
  shares:bytes -> option (h:H.handle{H.name_of h == DH})
}

let separation (n:name) : bool =
  match n with
  | BIND | CET | EEM | CHT | SHT | CAT | SAT | EAM | RM -> true
  | _ -> false

let early (n:name) : bool =
  match n with | BIND | CET | EEM | BINDER | ESALT -> true | _ -> false

let rec early_secret (h:H.handle)
  : Tot (option (h:H.handle{H.name_of h == ES})) (decreases h) =
  match h with
  | H.Extract n left _ -> if n = ES then Some h else early_secret left
  | H.Expand _ _ parent _ -> early_secret parent
  | _ -> None

let rec dh_handle (h:H.handle)
  : Tot (option (h:H.handle{H.name_of h == DH})) (decreases h) =
  match h with
  | H.Extract n left right -> if n = HS then Some right else dh_handle left
  | H.Expand _ _ parent _ -> dh_handle parent
  | _ -> None

let binder_handle (root:H.handle{H.name_of root == ES}) (prefix:bytes)
  : h:H.output_handle{H.name_of h == BINDER} =
  H.Expand BINDER [] (H.Expand BIND
    (Labels.label_bytes (if H.level root > 0 then Labels.ResumptionBinder else Labels.ExternalBinder))
    root []) prefix

let check_binder (parse:transcript) (parent:H.handle) (args:bytes)
  : O.code Core.request Core.response unit =
  match early_secret parent,parse.binder args with
  | Some root,Some (prefix,binder) ->
    O.Call (Core.GetOutput (binder_handle root prefix)) (fun (stored,_) ->
      if stored.value = binder then O.Ret () else O.Fail)
  | _ -> O.Fail

let no_psk_root (a:hash_algorithm) : h:H.handle{H.name_of h == ES} =
  H.Extract ES H.ZeroSalt (H.NoPSK a)

let uses_psk (parent:H.handle) : bool =
  match early_secret parent with
  | Some (H.Extract _ _ (H.NoPSK _)) | None -> false
  | Some _ -> true

let authenticate (parse:transcript) (parent:H.handle) (args:bytes)
  : O.code Core.request Core.response unit =
  match parse.mode args with
  | Some (WithoutPSK a) ->
    if early_secret parent = Some (no_psk_root a) then O.Ret () else O.Fail
  | Some WithPSK ->
    if uses_psk parent then check_binder parse parent args else O.Fail
  | None -> O.Fail

let check (parse:transcript) (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  : O.code Core.request Core.response unit =
  if n = BIND then
    if resuming = (H.level parent > 0) then O.Ret () else O.Fail
  else if not (separation n) then O.Ret ()
  else if early n then authenticate parse parent args
  else
    match dh_handle parent,parse.shares args with
    | Some expected,Some actual ->
      if actual = expected then authenticate parse parent args else O.Fail
    | _ -> O.Fail

let front (parse:transcript) (q:Core.request)
  : O.code Core.request Core.response (Core.response q) =
  match q as q' returns O.code Core.request Core.response (Core.response q') with
  | Core.Expand n parent resuming args ->
    O.bind #Core.request #Core.response #unit #H.handle (check parse n parent resuming args)
      (fun _ -> O.invoke (Core.Expand n parent resuming args))
  | _ -> O.invoke q

let implementation (parse:transcript) (dh:Core.dh) (randomize_dh:bool)
  (max_level:nat) (q:Core.request)
  : O.code B.request B.response (Core.response q) =
  O.link (front parse q) (Core.implementation dh randomize_dh max_level)

let observe (p:C.primitives) (parse:transcript) (dh:Core.dh) (policy:B.policy)
  (randomize_dh:bool) (max_level:nat) (adversary:O.code Core.request Core.response bool)
  (on_win:bool) : D.dist bool =
  E.observe (O.link adversary (implementation parse dh randomize_dh max_level))
    (B.step p policy) (D.Return B.initial) on_win

let front_sound (parse:transcript) (dh:Core.dh) (randomize_dh:bool) (max_level:nat)
  (a:O.code Core.request Core.response bool) (step:E.handler B.request B.response B.state)
  (state:B.state) (test:E.result (bool & B.state) -> Tot FStar.Real.real)
  : Lemma
      (D.expect (E.run (O.link (O.link a (front parse)) (Core.implementation dh randomize_dh max_level))
        step state) test ==
       D.expect (E.run (O.link a (implementation parse dh randomize_dh max_level)) step state) test)
  = Access.run_link_composition a (front parse) (Core.implementation dh randomize_dh max_level)
      step state test;
    assert (O.link a (fun q -> O.link (front parse q) (Core.implementation dh randomize_dh max_level)) ==
      O.link a (implementation parse dh randomize_dh max_level)) by (FStar.Tactics.trefl ())

let front_probability (p:C.primitives) (policy:B.policy) (parse:transcript)
  (dh:Core.dh) (randomize_dh:bool) (max_level:nat) (a:O.code Core.request Core.response bool) (on_win:bool)
  : Lemma
      (D.probability (Core.observe p dh policy randomize_dh max_level (O.link a (front parse)) on_win) (fun b -> b) ==
       D.probability (observe p parse dh policy randomize_dh max_level a on_win) (fun b -> b))
  = E.observe_return (O.link (O.link a (front parse)) (Core.implementation dh randomize_dh max_level))
      (B.step p policy) B.initial on_win;
    E.observe_return (O.link a (implementation parse dh randomize_dh max_level)) (B.step p policy) B.initial on_win;
    D.expect_map (E.run (O.link (O.link a (front parse)) (Core.implementation dh randomize_dh max_level))
      (B.step p policy) B.initial) (E.resolve on_win) (D.indicator (fun b -> b));
    D.expect_map (E.run (O.link a (implementation parse dh randomize_dh max_level))
      (B.step p policy) B.initial) (E.resolve on_win) (D.indicator (fun b -> b));
    front_sound parse dh randomize_dh max_level a (B.step p policy) B.initial
      (fun x -> D.indicator (fun b -> b) (E.resolve on_win x))

let wrong_resumption_flag (parse:transcript) (parent:H.handle) (args:bytes) (resuming:bool)
  : Lemma
      (requires resuming <> (H.level parent > 0))
      (ensures check parse BIND parent resuming args == O.Fail)
  = ()

let mismatched_shares (parse:transcript) (n:name) (parent:H.handle)
  (args:bytes) (resuming:bool) (expected:H.handle{H.name_of expected == DH})
  (actual:H.handle{H.name_of actual == DH})
  : Lemma
      (requires separation n /\ not (early n) /\ dh_handle parent == Some expected /\
        parse.shares args == Some actual /\ expected <> actual)
      (ensures check parse n parent resuming args == O.Fail)
  = match n with
    | BIND -> ()
    | _ -> ()
