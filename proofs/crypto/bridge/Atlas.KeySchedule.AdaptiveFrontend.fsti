module Atlas.KeySchedule.AdaptiveFrontend

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module E = Atlas.KeySchedule.Encoding
module H = Atlas.KeySchedule.Hellos
module F = Atlas.KeySchedule.Finished
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module T = Atlas.KeySchedule.Transcript
module A = Atlas.KeySchedule.Adaptive
module Run = Atlas.KeySchedule.AdaptiveDHExecution
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Check = TLS.Check
module L = FStar.List.Tot

type flight (limit:nat) =
  TLS.Types.bytes -> (tail:TLS.Types.bytes{L.length tail <= limit})

type observer =
  nat -> nat -> TLS.Types.bytes -> TLS.Types.bytes ->
  TLS.Secrets.secret -> TLS.Secrets.secret -> TLS.Secrets.secret -> TLS.Secrets.secret -> bool

let before_finished (#limit:nat) (tail:flight limit) (hello:TLS.Types.bytes) : TLS.Types.bytes =
  E.from_bytes (B.append (E.to_bytes hello) (E.to_bytes (tail hello)))

let driver (tail_limit:nat) (hello:H.builder) (tail:flight tail_limit)
  (finish:F.builder) (observe:observer) : A.driver = {
  A.hello = hello;
  A.finish_transcript = (fun bytes key -> finish (before_finished tail bytes) key);
  A.observe = observe
}

// The suffix is supplied by a bounded public flight builder, not by a real
// execution's key-dependent transcript. Finished uses the current game's key.
val compatible_output
  (tail_limit:nat) (parse:Check.transcript{T.agrees (16798 + tail_limit) parse})
  (input:H.public_inputs) (hello:H.builder{H.realizes input hello})
  (tail:flight tail_limit) (finish:F.builder{F.realizes (16762 + tail_limit) finish})
  (observe:observer) (client server:C.x25519_public) (key:SSProve.Word.word 256)
  : Lemma
      (let d = driver tail_limit hello tail finish observe in
       let x = DH.encode client in
       let y = DH.encode server in
       Schedule.compatible parse x y (d.hello x y) (d.finish_transcript (d.hello x y) key))

val compatible
  (p:TLS.Crypto.primitives) (exchange:X.functions)
  (tail_limit:nat) (parse:Check.transcript{T.agrees (16798 + tail_limit) parse})
  (input:H.public_inputs) (hello:H.builder{H.realizes input hello})
  (tail:flight tail_limit) (finish:F.builder{F.realizes (16762 + tail_limit) finish})
  (observe:observer)
  : Lemma (Run.compatible p parse exchange (driver tail_limit hello tail finish observe))
