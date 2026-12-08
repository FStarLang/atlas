module TLS.DualPRFGames

(* Multi-key dual-PRF game for HKDF-Extract keyed through the IKM.

   Keys K_i are uniform [key_width]-bit strings (key_width = 256 for an
   ML-KEM shared secret).  [Eval i a salt suffix] returns
     real:  p.extract a salt (K_i ++ suffix)
     ideal: RF(i, a, salt, suffix), a lazily sampled uniform function with
            output width [width a].
   Keys are sampled in both worlds (they are unused in the ideal world). *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module C = TLS.Crypto
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module G = SSProve.Game

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type prf_request =
  | PNewKey : prf_request
  | PEval : nat -> hash_algorithm -> secret -> secret -> prf_request

unfold let prf_response (q:prf_request) : Type0 =
  match q with
  | PNewKey -> nat
  | PEval _ _ _ _ -> secret

type point = nat & hash_algorithm & secret & secret

type prf_state = {
  keys:list secret;
  table:list (point & secret)
}

let prf_initial : prf_state = {keys=[]; table=[]}

let rec lookup (x:point) (t:list (point & secret)) : Tot (option secret) (decreases t) =
  match t with
  | [] -> None
  | (y,v)::rest -> if x = y then Some v else lookup x rest

(* bit = false: real; bit = true: ideal. *)
let prf_step (p:C.primitives) (key_width:nat) (bit:bool)
  : E.handler prf_request prf_response prf_state =
  fun (q:prf_request) (s:prf_state) ->
  match q as q' returns D.dist (E.result (prf_response q' & prf_state)) with
  | PNewKey ->
    D.bind (uniform key_width) (fun key ->
      D.Return (E.Normal (L.length s.keys, {s with keys=L.append s.keys [key]})))
  | PEval i a salt suffix ->
    if i < L.length s.keys then
      if bit then
        match lookup (i,a,salt,suffix) s.table with
        | Some v -> D.Return (E.Normal (v,s))
        | None ->
          D.bind (uniform (width a)) (fun v ->
            D.Return (E.Normal (v,{s with table=((i,a,salt,suffix),v)::s.table})))
      else D.Return (E.Normal ((p.extract a salt (L.append (L.index s.keys i) suffix) <: secret),s))
    else D.Abort

let prf_observe (p:C.primitives) (key_width:nat) (bit:bool)
  (adversary:O.code prf_request prf_response bool) (on_win:bool) : D.dist bool =
  E.observe adversary (prf_step p key_width bit) (D.Return prf_initial) on_win

unfold let dual_prf_secure (p:C.primitives) (key_width:nat)
  (adversary:O.code prf_request prf_response bool) (epsilon:real) : prop =
  G.indistinguishable (prf_observe p key_width false adversary false)
    (prf_observe p key_width true adversary false) (fun b -> b) epsilon

let prf_step_newkey (p:C.primitives) (key_width:nat) (s:prf_state)
  : Lemma (prf_step p key_width false PNewKey s == prf_step p key_width true PNewKey s)
  = ()
