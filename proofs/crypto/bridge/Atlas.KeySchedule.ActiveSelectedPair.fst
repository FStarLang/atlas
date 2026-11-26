module Atlas.KeySchedule.ActiveSelectedPair

module G = Atlas.KeySchedule.ActiveAgreement
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module Core = TLS.Core
module Store = TLS.Components
module Crypto = TLS.Crypto
module K = TLS.Store
module H = TLS.Handles
module Run = SSProve.Stopped
module Wire = Atlas.KeySchedule.X25519Wire

// For the guessed *matching-prefix* case only. Off-pair stops are reduction
// exits, not endpoint rejection or a test of whether a wire share is valid.
let command (own expected:C.x25519_public) (wire:B.bytes) : option Core.request =
  if wire = expected then Some (Core.Combine (DH.encode own) (DH.encode expected)) else None

let selected (c s:G.local) : prop =
  G.client c /\ G.server s /\ G.prefix c.messages == G.prefix s.messages

let selected_commands (c s:G.local)
  : Lemma (requires selected c s)
    (ensures (
      let x = C.x25519_public_from_private c.seed in
      let y = C.x25519_public_from_private s.seed in
      command x y c.messages.server_public == Some (Core.Combine (DH.encode x) (DH.encode y)) /\
      command y x s.messages.client_public == Some (Core.Combine (DH.encode y) (DH.encode x)) /\
      c.shared == s.shared)) =
  G.key_agreement c s

// In a shared exponent table the slot can have been replaced by *another*
// seed for the same public key. Equality of seeds is unnecessary here:
// both targeted inputs have a generated peer, so DH commutativity suffices.
let combine (p:Crypto.primitives) (policy:Store.policy) (f:X.functions{X.realizes f})
  (own other replacement peer_replacement:C.x25519_private) (st:Store.state)
  : Lemma (requires (
      let x = DH.encode (f.public own) in let y = DH.encode (f.public other) in
      st.exponents x == Some (DH.encode replacement) /\ st.exponents y == Some (DH.encode peer_replacement) /\
      DH.encode (f.public replacement) == x /\ DH.encode (f.public peer_replacement) == y))
    (ensures (
      let x = DH.encode (f.public own) in let y = DH.encode (f.public other) in
      Some? (f.shared own (f.public other)) /\
      (let secret = Some?.v (f.shared own (f.public other)) in
      Run.run (Core.combine (DH.completion f) x y) (Store.step p policy) st ==
        Store.step p policy (Store.Set TLS.Types.DH None (H.dh_handle x y) true
          {K.algorithm=None; K.value=Atlas.KeySchedule.Encoding.encode secret}) st))) =
  X.accepts f own other;
  DH.public_collision_consistent f own replacement other;
  DH.public_realizes f own;
  DH.public_realizes f other;
  DH.roundtrip replacement;
  DH.roundtrip (f.public other);
  let x = DH.encode (f.public own) in let y = DH.encode (f.public other) in
  let value = Atlas.KeySchedule.Encoding.encode (Some?.v (f.shared own (f.public other))) in
  assert ((DH.completion f).shared (DH.encode replacement) y == value);
  let wire = f.public other in
  Atlas.KeySchedule.ActiveDH.combine p policy f replacement wire st;
  assert (Atlas.KeySchedule.ActiveDH.guarded f replacement wire ==
    Some (Core.combine (DH.completion f) x y))

// This is about addressing the DH store, not about selecting a transcript
// partner: a field-equivalent encoding can occur in a different transcript.
let combine_wire (p:Crypto.primitives) (policy:Store.policy) (f:X.functions{X.realizes f})
  (own other replacement peer_replacement:C.x25519_private) (wire:C.x25519_public)
  (st:Store.state)
  : Lemma (requires (
      let x = DH.encode (f.public own) in let y = DH.encode (Wire.canonical wire) in
      Wire.canonical wire == f.public other /\
      st.exponents x == Some (DH.encode replacement) /\ st.exponents y == Some (DH.encode peer_replacement) /\
      DH.encode (f.public replacement) == x /\ DH.encode (f.public peer_replacement) == y))
    (ensures (
      let x = DH.encode (f.public own) in let y = DH.encode (Wire.canonical wire) in
      Some? (f.shared own wire) /\
      (let secret = Some?.v (f.shared own wire) in
      Run.run (Core.combine (DH.completion f) x y) (Store.step p policy) st ==
        Store.step p policy (Store.Set TLS.Types.DH None (H.dh_handle x y) true
          {K.algorithm=None; K.value=Atlas.KeySchedule.Encoding.encode secret}) st))) =
  Wire.shared own wire;
  combine p policy f own other replacement peer_replacement st

module Cofactor = Atlas.KeySchedule.X25519Cofactor
module Guard = Atlas.KeySchedule.X25519CurveGuard

// The address is public and independent of the store. No comparison of
// secret DH outputs or guess of the peer's discrete logarithm is required.
let curve_command (f:X.functions) (own:C.x25519_public) (wire:B.bytes) : option Core.request =
  if B.length wire <> 32 then None else
  match Cofactor.address f wire with
  | None -> None
  | Some peer -> Some (Core.Combine (DH.encode own) (DH.encode peer))

// Here the peer need not have been generated, or even be in the exponent
// table. Honesty is read at the reduced address, never at the raw wire bytes.
let chosen_curve (p:Crypto.primitives) (policy:Store.policy) (f:X.functions{X.realizes f})
  (own:C.x25519_private) (wire:C.x25519_public{Guard.classified wire}) (st:Store.state)
  : Lemma (requires st.exponents (DH.encode (f.public own)) == Some (DH.encode own))
    (ensures (let x = DH.encode (f.public own) in
      match Cofactor.address f wire, f.shared own wire, curve_command f (f.public own) wire with
      | None,None,None -> True
      | Some peer,Some secret,Some (Core.Combine l r) -> l == x /\ r == DH.encode peer /\
        Run.run (Core.combine (DH.completion f) l r) (Store.step p policy) st ==
          Store.step p policy (Store.Set TLS.Types.DH None (H.dh_handle l r) (Some? (st.exponents r))
            {K.algorithm=None; K.value=Atlas.KeySchedule.Encoding.encode secret}) st
      | _,_,_ -> False)) =
  Cofactor.preserves f own wire;
  match Cofactor.address f wire with
  | None -> ()
  | Some peer ->
    Atlas.KeySchedule.ActiveDH.combine p policy f own peer st;
    assert (Atlas.KeySchedule.ActiveDH.guarded f own peer ==
      Some (Core.combine (DH.completion f) (DH.encode (f.public own)) (DH.encode peer)))

let same_command (f:X.functions{X.realizes f}) (own:C.x25519_private)
  (x y:C.x25519_public{Guard.classified x /\ Guard.classified y})
  : Lemma (curve_command f (f.public own) x == curve_command f (f.public own) y <==>
    f.shared own x == f.shared own y) =
  Cofactor.exact f own x y;
  match Cofactor.address f x,Cofactor.address f y with
  | Some a,Some b -> DH.roundtrip a; DH.roundtrip b
  | _,_ -> ()

let chosen_overwrite (p:Crypto.primitives) (policy:Store.policy) (f:X.functions{X.realizes f})
  (own replacement:C.x25519_private) (wire:C.x25519_public{Guard.classified wire}) (st:Store.state)
  : Lemma (requires f.public own == f.public replacement /\
      st.exponents (DH.encode (f.public own)) == Some (DH.encode replacement) /\
      (match Cofactor.address f wire with | Some u -> Cofactor.base_span u | None -> True))
    (ensures (let x = DH.encode (f.public own) in
      match curve_command f (f.public own) wire, f.shared own wire with
      | None,None -> True
      | Some (Core.Combine l r),Some secret -> l == x /\
        Run.run (Core.combine (DH.completion f) l r) (Store.step p policy) st ==
          Store.step p policy (Store.Set TLS.Types.DH None (H.dh_handle l r) (Some? (st.exponents r))
            {K.algorithm=None; K.value=Atlas.KeySchedule.Encoding.encode secret}) st
      | _,_ -> False)) =
  Cofactor.preserves f own wire; Cofactor.preserves f replacement wire;
  chosen_curve p policy f replacement wire st;
  match Cofactor.address f wire with | Some u -> Cofactor.overwrite f own replacement u | None -> ()

let combine_cofactor (p:Crypto.primitives) (policy:Store.policy) (f:X.functions{X.realizes f})
  (own other replacement peer_replacement:C.x25519_private) (wire:C.x25519_public{Guard.classified wire})
  (st:Store.state)
  : Lemma (requires (
      let x = DH.encode (f.public own) in let y = DH.encode (f.public other) in
      Cofactor.address f wire == Some (f.public other) /\
      st.exponents x == Some (DH.encode replacement) /\ st.exponents y == Some (DH.encode peer_replacement) /\
      DH.encode (f.public replacement) == x /\ DH.encode (f.public peer_replacement) == y))
    (ensures (
      let x = DH.encode (f.public own) in let y = DH.encode (f.public other) in
      curve_command f (f.public own) wire == Some (Core.Combine x y) /\
      Some? (f.shared own wire) /\
      (let secret = Some?.v (f.shared own wire) in
      Run.run (Core.combine (DH.completion f) x y) (Store.step p policy) st ==
        Store.step p policy (Store.Set TLS.Types.DH None (H.dh_handle x y) true
          {K.algorithm=None; K.value=Atlas.KeySchedule.Encoding.encode secret}) st))) =
  Cofactor.preserves f own wire;
  combine p policy f own other replacement peer_replacement st
