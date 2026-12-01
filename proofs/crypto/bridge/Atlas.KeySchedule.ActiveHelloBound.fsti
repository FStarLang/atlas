module Atlas.KeySchedule.ActiveHelloBound

// The serialized ClientHello and ServerHello of a flight fit the transcript
// bound of `ActiveTranscriptBounds`.

val hellos (m:Atlas.KeySchedule.ActiveAgreement.flight) :
  Lemma (TLS13.Bytes.length (Atlas.KeySchedule.ActiveAgreement.hellos m) <= Atlas.KeySchedule.ActiveTranscriptBounds.limit)
