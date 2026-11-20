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
