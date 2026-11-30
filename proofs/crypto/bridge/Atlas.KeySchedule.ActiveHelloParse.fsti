module Atlas.KeySchedule.ActiveHelloParse

// Wire facts about hellos used by the client coverage proof: a parsed
// handshake message came from a handshake record, and the ServerHello
// checkpoint fits the transcript bound of the private-generate route.

module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds

val handshake_type (ct:TLS13.Types.content_type) (fragment:B.bytes) (msg:M.handshake_msg)
  : Lemma (requires W.parse_tls_message ct fragment == Some (M.TlsHandshake msg))
    (ensures ct == TLS13.Types.Handshake)

val message (m:M.handshake_msg) : Lemma (B.length (W.serialize_handshake m) <= Bound.frame)

val hello_length (hs:CS.handshake_state)
  : Lemma (match Corr.transcript_checkpoint_bytes Id.TH_SH hs with
    | None -> True | Some t -> B.length t <= Bound.limit)
