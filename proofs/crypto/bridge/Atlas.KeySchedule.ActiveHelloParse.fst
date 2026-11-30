module Atlas.KeySchedule.ActiveHelloParse

friend TLS13.Wire.Spec
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module G = TLS13.Wire.Generated.Handshake
module Cert = TLS13.Wire.Generated.Certificate
module LP = LowParse.Spec

let handshake_type ct fragment msg = ()

private let generated (x:G.handshake) : Lemma (B.length (LP.serialize G.handshake_serializer x) <= Bound.frame) =
  LP.parse_serialize G.handshake_serializer x

let message m =
  match m with
  | M.ClientHello ch -> generated (G.Body_client_hello ch)
  | M.ServerHello sh -> generated (G.Body_server_hello sh)
  | M.EncryptedExtensions ee -> generated (G.Body_encrypted_extensions ee)
  | M.Certificate c -> if Cert.certificate_bytesize c <= 16777215 then generated (G.Body_certificate c)
  | M.CertificateVerify cv -> generated (G.Body_certificate_verify cv)
  | M.Finished tag -> generated (G.Body_finished tag)
  | M.HelloRetryRequest -> ()

let hello_length hs =
  match hs.CS.hs_client_hello,hs.CS.hs_server_hello with
  | Some ch,Some sh -> message (M.ClientHello ch); message (M.ServerHello sh)
  | _ -> ()
