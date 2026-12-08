module TLS.DualPRFCheckGames

(* PREMISE (chosen): the multi-key dual-PRF game of TLS.DualPRFGames extended
   with key-equality checks.  The hybrid SODH reduction assumes
   [dual_prf_check_secure] for this game.

     CCheck i k   real: K_i = k        ideal: false
     CSame i j    real: K_i = K_j      ideal: i = j

   Why the checks are needed: the SODH DH store (pattern Z, mapping
   Unlimited) aliases a new dishonest DH entry to an older dishonest entry
   with an EQUAL value, and the alias is visible in the CombineDH answer.
   After the CCA hop, a dishonest entry Combine(x, y') with y' re-using an
   honest challenge ciphertext holds K* ++ X' with K* the (uniform) challenge
   key, so every later dishonest Combine is an equality test "V = K* ++ X'".
   A dPRF reduction must answer these tests without knowing K*; the check
   queries let it.

   Relation to plain multi-key dPRF: FORMALIZED in
   TLS.DualPRFCheckReduction.check_from_plain.  For a check-game adversary A
   making at most n queries (QB.bounded A n), two explicit plain-dPRF
   reductions r1 A and r2 A give
     dual_prf_secure (r1 A) e1 /\ dual_prf_secure (r2 A) e2
       ==> dual_prf_check_secure A (e1 + e2 + n*n*2^-key_width + n*2^-256)
   (r1 answers CCheck with false and CSame i j with i = j; r2 detects a
   CCheck match by evaluating key i and the candidate key on a fresh point
   under HKDF-Extract(SHA256, salt = [])).  No premise on HMAC is needed.
   TLS.HybridSODHMainPlain restates the end-to-end theorems with these
   plain dPRF premises. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module C = TLS.Crypto
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module G = SSProve.Game
module DP = TLS.DualPRFGames

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type check_request =
  | CNewKey : check_request
  | CEval : nat -> hash_algorithm -> secret -> secret -> check_request
  | CCheck : nat -> secret -> check_request
  | CSame : nat -> nat -> check_request

unfold let check_response (q:check_request) : Type0 =
  match q with
  | CNewKey -> nat
  | CEval _ _ _ _ -> secret
  | CCheck _ _ | CSame _ _ -> bool

(* bit = false: real; bit = true: ideal. *)
let check_step (p:C.primitives) (key_width:nat) (bit:bool)
  : E.handler check_request check_response DP.prf_state =
  fun (q:check_request) (s:DP.prf_state) ->
  match q as q' returns D.dist (E.result (check_response q' & DP.prf_state)) with
  | CNewKey -> DP.prf_step p key_width bit DP.PNewKey s
  | CEval i a salt suffix -> DP.prf_step p key_width bit (DP.PEval i a salt suffix) s
  | CCheck i k ->
    if i < L.length s.DP.keys
    then D.Return (E.Normal ((if bit then false else L.index s.DP.keys i = k), s))
    else D.Abort
  | CSame i j ->
    if i < L.length s.DP.keys && j < L.length s.DP.keys
    then D.Return (E.Normal ((if bit then i = j else L.index s.DP.keys i = L.index s.DP.keys j), s))
    else D.Abort

let check_observe (p:C.primitives) (key_width:nat) (bit:bool)
  (adversary:O.code check_request check_response bool) (on_win:bool) : D.dist bool =
  E.observe adversary (check_step p key_width bit) (D.Return DP.prf_initial) on_win

unfold let dual_prf_check_secure (p:C.primitives) (key_width:nat)
  (adversary:O.code check_request check_response bool) (epsilon:real) : prop =
  G.indistinguishable (check_observe p key_width false adversary false)
    (check_observe p key_width true adversary false) (fun b -> b) epsilon

(* Conservative extension: on NewKey/Eval the step is the plain dPRF step. *)
let check_step_plain (p:C.primitives) (key_width:nat) (bit:bool) (i:nat) (a:hash_algorithm)
  (salt suffix:secret) (s:DP.prf_state)
  : Lemma (check_step p key_width bit CNewKey s == DP.prf_step p key_width bit DP.PNewKey s /\
           check_step p key_width bit (CEval i a salt suffix) s ==
             DP.prf_step p key_width bit (DP.PEval i a salt suffix) s)
  = ()
