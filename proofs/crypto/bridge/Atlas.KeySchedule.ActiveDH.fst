module Atlas.KeySchedule.ActiveDH

module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module E = Atlas.KeySchedule.Encoding
module Core = TLS.Core
module H = TLS.Handles
module P = TLS.Crypto
module K = TLS.Store
module Backend = TLS.Components
module O = SSProve.Oracle
module Run = SSProve.Stopped

// Local REAL adapter only. It can access this endpoint's sampled secret;
// an SODH adversary with only a Generate handle cannot implement this guard.
type code = O.code Backend.request Backend.response H.handle
let guarded (f:X.functions) (sk:C.x25519_private) (wire:B.bytes) : option code =
  if B.length wire <> 32 then None
  else match f.shared sk wire with
    | None -> None
    | Some _ -> Some (Core.combine (DH.completion f) (DH.encode (f.public sk)) (DH.encode wire))

let accepted (f:X.functions{X.realizes f}) (sk:C.x25519_private) (wire:B.bytes)
  : Lemma (Some? (guarded f sk wire) <==>
      B.length wire == 32 /\ Some? (C.x25519_shared sk wire)) =
  if B.length wire = 32 then (match f.shared sk wire with | None | Some _ -> ())

let combine (p:P.primitives) (policy:Backend.policy) (f:X.functions{X.realizes f})
  (sk:C.x25519_private) (peer:C.x25519_public) (s:Backend.state)
  : Lemma (requires s.exponents (DH.encode (f.public sk)) == Some (DH.encode sk))
    (ensures (
      let x = DH.encode (f.public sk) in
      let y = DH.encode peer in
      match guarded f sk peer, C.x25519_shared sk peer with
      | None, None -> True
      | Some program, Some secret ->
        Run.run program (Backend.step p policy) s ==
          Backend.step p policy (Backend.Set TLS.Types.DH None (H.dh_handle x y)
            (Some? (s.exponents y)) {K.algorithm=None; K.value=E.encode secret}) s
      | _,_ -> False)) =
  DH.public_realizes f sk;
  DH.roundtrip sk;
  DH.roundtrip peer;
  match f.shared sk peer with
  | None -> ()
  | Some v ->
    let x = DH.encode (f.public sk) in
    let y = DH.encode peer in
    assert ((DH.completion f).group x == (DH.completion f).group y);
    assert ((DH.completion f).shared (DH.encode sk) y == E.encode v);
    assert (guarded f sk peer == Some (Core.combine (DH.completion f) x y));
    Run.run_invoke (Backend.Set TLS.Types.DH None (H.dh_handle x y) (Some? (s.exponents y))
      {K.algorithm=None; K.value=E.encode v}) (Backend.step p policy) s
