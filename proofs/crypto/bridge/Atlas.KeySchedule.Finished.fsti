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
module D = Atlas.KeySchedule.Derivations
module P = TLS.Crypto
module H = TLS13.Handshake.Spec
module GFin = TLS13.Wire.Generated.Finished
module Seq = FStar.Seq

let append (before:B.bytes) (key:B.bytes) : GTot B.bytes =
  B.append before (W.serialize_handshake (M.Finished (K.finished_verify_data key (C.sha256 before))))

type builder = TLS.Types.bytes -> TLS.Secrets.secret -> TLS.Types.bytes

let wire (fin:GFin.finished) : TLS.Types.bytes =
  E.from_bytes (B.append (B.of_list [20uy; 0uy; 0uy; 32uy]) fin)

val wire_realizes (fin:GFin.finished)
  : Lemma (wire fin == E.from_bytes (W.serialize_handshake (M.Finished fin)))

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

let check (f:builder) (before:TLS.Types.bytes) (key:TLS.Secrets.secret)
  (message:TLS.Types.bytes) : bool =
  f before key =
    E.from_bytes (B.append (E.to_bytes before) (E.to_bytes message))

val check_wire (limit:nat) (f:builder{realizes limit f})
  (before:B.bytes{B.length before <= limit}) (key:C.secret) (message:B.bytes)
  : Lemma
      (check f (E.from_bytes before) (E.encode key) (E.from_bytes message) <==>
        Seq.equal message
          (W.serialize_handshake (M.Finished (K.finished_verify_data key (C.sha256 before)))))

val check_finished (limit:nat) (f:builder{realizes limit f})
  (before:B.bytes{B.length before <= limit}) (key:C.secret) (fin:GFin.finished)
  : Lemma
      (check f (E.from_bytes before) (E.encode key)
          (E.from_bytes (W.serialize_handshake (M.Finished fin))) <==>
        H.verify_finished key (C.sha256 before) fin)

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

let handshake_key (p:P.primitives) (shared:SSProve.Word.word 256) (hello:TLS.Types.bytes) =
  (D.no_psk p shared hello []).server_handshake

let material (p:P.primitives) (f:builder) (shared:SSProve.Word.word 256)
  (hello before:TLS.Types.bytes) : D.material =
  D.no_psk p shared hello (f before (handshake_key p shared hello))

val material_inputs (limit:nat) (p:P.primitives) (f:builder{realizes limit f})
  (shared:SSProve.Word.word 256) (hello:TLS.Types.bytes)
  (before:B.bytes{B.length before <= limit})
  : Lemma
      (let key = handshake_key p shared hello in
       let fin = result f before key in
       let m = material p f shared hello (E.from_bytes before) in
       B.length fin == B.length before + 36 /\
       m.server_handshake == key /\
       m == D.no_psk p shared hello (E.from_bytes fin))
