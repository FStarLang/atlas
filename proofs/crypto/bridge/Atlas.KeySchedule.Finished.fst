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
module RF = TLS13.Wire.Spec.Reveal.Finished
module SP = FStar.Seq.Properties

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let wire_realizes fin =
  RF.lemma_serialize_finished_reveal fin;
  Seq.lemma_eq_elim (W.serialize_handshake (M.Finished fin))
    (B.append (B.of_list [20uy; 0uy; 0uy; 32uy]) fin)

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

let check_wire limit f before key message =
  correspondence limit f before key;
  E.bytes_inverse before;
  E.bytes_inverse message;
  E.bytes_roundtrip (f (E.from_bytes before) (E.encode key));
  E.bytes_inverse (B.append before message);
  let expected = W.serialize_handshake (M.Finished (K.finished_verify_data key (C.sha256 before))) in
  if check f (E.from_bytes before) (E.encode key) (E.from_bytes message) then
    SP.lemma_append_inj before expected before message;
  if Seq.equal message expected then Seq.lemma_eq_elim message expected

let check_finished limit f before key fin =
  check_wire limit f before key (W.serialize_handshake (M.Finished fin));
  let expected = K.finished_verify_data key (C.sha256 before) in
  let header = B.of_list [20uy; 0uy; 0uy; 32uy] in
  RF.lemma_serialize_finished_reveal fin;
  RF.lemma_serialize_finished_reveal expected;
  Seq.lemma_eq_elim (W.serialize_handshake (M.Finished fin)) (B.append header fin);
  Seq.lemma_eq_elim (W.serialize_handshake (M.Finished expected)) (B.append header expected);
  if Seq.equal (B.append header fin) (B.append header expected) then
    SP.lemma_append_inj header fin header expected;
  if Seq.equal fin expected then Seq.lemma_eq_elim fin expected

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
