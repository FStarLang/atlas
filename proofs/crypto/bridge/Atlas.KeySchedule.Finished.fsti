module Atlas.KeySchedule.Finished

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module E = Atlas.KeySchedule.Encoding
module CP = Atlas.KeySchedule.Checkpoints
module T = Atlas.KeySchedule.Transcript
module CH = TLS13.Wire.Generated.ClientHello
module SH = TLS13.Wire.Generated.ServerHello

let append (before:B.bytes) (key:B.bytes) : GTot B.bytes =
  B.append before (W.serialize_handshake (M.Finished (K.finished_verify_data key (C.sha256 before))))

type builder = TLS.Types.bytes -> TLS.Secrets.secret -> TLS.Types.bytes

let result (f:builder) (before:B.bytes) (key:SSProve.Word.word 256) : B.bytes =
  E.to_bytes (f (E.from_bytes before) key)

let realizes (limit:nat) (f:builder) : prop =
  forall (before:TLS.Types.bytes) (key:SSProve.Word.word 256).
    FStar.List.Tot.length before <= limit ==>
      E.to_bytes (f before key) == append (E.to_bytes before) (E.decode key)

val concrete (limit:nat) : GTot (f:builder{realizes limit f})

val length (before:B.bytes) (key:B.bytes)
  : Lemma (B.length (append before key) == B.length before + 36)

val correspondence (limit:nat) (f:builder{realizes limit f})
  (before:B.bytes{B.length before <= limit}) (key:C.secret)
  : Lemma (E.to_bytes (f (E.from_bytes before) (E.encode key)) == append before key)

val serialized_correspondence (limit:nat) (f:builder{realizes limit f})
  (before:B.bytes{B.length before <= limit}) (key:SSProve.Word.word 256) (wire:B.bytes)
  : Lemma
      (requires wire == W.serialize_handshake
        (M.Finished (K.finished_verify_data (E.decode key) (C.sha256 before))))
      (ensures B.append before wire == result f before key)

// Quantifies over every 256-bit game output, not just the real handshake key.
val preserves_hellos (limit:nat) (f:builder{realizes limit f})
  (ch:CH.clientHello) (sh:SH.serverHello) (suffix:B.bytes) (key:SSProve.Word.word 256)
  : Lemma
      (requires CP.parseback (M.ClientHello ch) /\ CP.parseback (M.ServerHello sh) /\
        B.length (B.append (B.append (W.serialize_handshake (M.ClientHello ch))
          (W.serialize_handshake (M.ServerHello sh))) suffix) <= limit)
      (ensures
        (let before = B.append (B.append (W.serialize_handshake (M.ClientHello ch))
          (W.serialize_handshake (M.ServerHello sh))) suffix in
        T.hellos (E.to_bytes (f (E.from_bytes before) key)) == Some (ch,sh) /\
        FStar.List.Tot.length (f (E.from_bytes before) key) == B.length before + 36))
