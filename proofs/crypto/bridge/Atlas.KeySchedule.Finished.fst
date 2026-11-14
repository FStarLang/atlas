module Atlas.KeySchedule.Finished

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Seq = FStar.Seq
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module CP = Atlas.KeySchedule.Checkpoints
module G = TLS13.Wire.Generated.Handshake
module R = TLS13.Wire.Spec.Reveal.Handshake

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let concrete limit =
  let table = F.tabulate2 limit 32
    (fun before key -> E.from_bytes (append (E.to_bytes before) (E.to_bytes key))) [] in
  let f (before:TLS.Types.bytes) (key:TLS.Secrets.secret) : TLS.Types.bytes =
    table before (E.unbits key) in
  let law (before:TLS.Types.bytes) (key:SSProve.Word.word 256)
    : Lemma (FStar.List.Tot.length before <= limit ==>
        E.to_bytes (f before key) == append (E.to_bytes before) (E.decode key)) =
    if FStar.List.Tot.length before <= limit then
      E.bytes_inverse (append (E.to_bytes before) (E.decode key)) in
  FStar.Classical.forall_intro (fun before -> FStar.Classical.forall_intro (law before));
  f

let length before key =
  let fin = K.finished_verify_data key (C.sha256 before) in
  R.lemma_serialize_handshake_finished fin;
  Seq.lemma_eq_elim (W.serialize_handshake (M.Finished fin))
    (LowParse.Spec.serialize G.handshake_serializer (G.Body_finished fin));
  G.handshake_bytesize_eqn_finished fin;
  G.handshake_body_finished_bytesize_eqn fin;
  TLS13.Wire.Generated.Finished.finished_bytesize_eqn fin

let correspondence limit f before key =
  E.bytes_inverse before;
  E.decode_encode key

let serialized_correspondence limit f before key wire =
  E.bytes_inverse before

let preserves_hellos limit f ch sh suffix key =
  let prefix = B.append (W.serialize_handshake (M.ClientHello ch))
    (W.serialize_handshake (M.ServerHello sh)) in
  let before = B.append prefix suffix in
  let fin = W.serialize_handshake (M.Finished
    (K.finished_verify_data (E.decode key) (C.sha256 before))) in
  E.bytes_inverse before;
  length before (E.decode key);
  Seq.append_assoc prefix suffix fin;
  CP.hello_prefix ch sh (B.append suffix fin)

let material_inputs limit p f shared hello before =
  let key = handshake_key p shared hello in
  E.bytes_inverse before;
  length before (E.decode key);
  E.bytes_roundtrip (f (E.from_bytes before) key);
  assert ((material p f shared hello (E.from_bytes before)).server_handshake ==
    handshake_key p shared hello) by (FStar.Tactics.trefl ())
