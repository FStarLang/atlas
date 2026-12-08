module TLS.HybridTransferMain

(* [TLS.HybridSODHMainPlain.hybrid_tls_secure_plain] transferred to any DH
   record [db] that corresponds (in the sense of [TLS.HybridTransfer]) to a
   generic hybrid record [R.record h] under a gate [gt].  The premises are
   those of the generic theorem for the filtered adversary
   [O.link a (T.filter gt)]; the conclusion is about [db] and [a]. *)

open FStar.Real
module D = SSProve.Distribution
module O = SSProve.Oracle
module G = SSProve.Game
module C = TLS.Crypto
module KG = TLS.KEMGames
module R = TLS.HybridSODHRecord
module MP = TLS.HybridSODHMainPlain
module T = TLS.HybridTransfer

#set-options "--fuel 0 --ifuel 0 --z3rlimit 10"

let hybrid_tls_secure_transfer (p:C.primitives) (background:TLS.Components.policy)
  (parse:TLS.Check.transcript) (db:TLS.Core.dh) (h:R.hybrid) (gt:T.gate) (good:nat -> nat -> prop)
  (ml:nat) (a:O.code TLS.Core.request TLS.Core.response bool) (on_win:bool)
  (delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21:real) (n n_check:nat)
  : Lemma
      (requires
        T.correspond db (R.record h) gt good /\
        MP.premises_plain p h ml
          (TLS.SODHReduction.adversary p background parse (R.record h) ml (O.link a (T.filter gt)) on_win) on_win
          delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check)
      (ensures G.indistinguishable
        (TLS.Check.observe p parse db (TLS.SODHReduction.hybrid_policy background) false ml a on_win)
        (TLS.Check.observe p parse db (TLS.SODHReduction.hybrid_policy background) true ml a on_win)
        (fun b -> b)
        (MP.eps_total h.R.kem.KG.key_width delta guess eps_cca0 eps_cca1
          eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check))
  = let policy = TLS.SODHReduction.hybrid_policy background in
    MP.hybrid_tls_secure_plain p background parse h ml (O.link a (T.filter gt)) on_win
      delta guess eps_cca0 eps_cca1 eps_prf10 eps_prf20 eps_prf11 eps_prf21 n n_check;
    T.check_transfer p parse policy db (R.record h) false ml gt good a on_win;
    T.check_transfer p parse policy db (R.record h) true ml gt good a on_win
