module TLS.Negative.ExposedParent

module D = SSProve.Distribution
module O = SSProve.Oracle
module G = SSProve.Game
module W = SSProve.Word
module E = TLS.Exposure

let false_security_claim () : Lemma
  (G.indistinguishable
    (O.observe (E.adversary (fun (x:W.word 1) -> x)) E.read
      (E.real_state (W.uniform 1) (fun x -> x)))
    (O.observe (E.adversary (fun (x:W.word 1) -> x)) E.read
      (E.ideal_state (W.uniform 1) (W.uniform 1)))
    (fun b -> b) 0.25R)
  = W.uniform_mass 1;
    E.exposed_parent_attack (W.uniform 1) (fun x -> x)
