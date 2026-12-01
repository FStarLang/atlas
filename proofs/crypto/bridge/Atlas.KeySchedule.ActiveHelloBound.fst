module Atlas.KeySchedule.ActiveHelloBound

friend TLS13.Wire.Spec
module A = Atlas.KeySchedule.ActiveAgreement
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module G = TLS13.Wire.Generated.Handshake
module LP = LowParse.Spec
module B = TLS13.Bytes

private let generated (x:G.handshake) : Lemma (B.length (LP.serialize G.handshake_serializer x) <= TB.frame) =
  LP.parse_serialize G.handshake_serializer x

let hellos m = generated (G.Body_client_hello m.A.ch); generated (G.Body_server_hello m.A.sh)
