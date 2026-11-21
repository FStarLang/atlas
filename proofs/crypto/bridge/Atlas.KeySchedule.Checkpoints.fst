module Atlas.KeySchedule.Checkpoints

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Seq = FStar.Seq
module SP = FStar.Seq.Properties
module T = Atlas.KeySchedule.Transcript
module Encoding = Atlas.KeySchedule.Encoding
module Sem = TLS13.Wire.Semantics
module SH = TLS13.Wire.Generated.ServerHello
module SHB = TLS13.Wire.Generated.ServerHello_body
module G = TLS13.Wire.Generated.Handshake
module R = TLS13.Wire.Spec.Reveal.Handshake
module LP = LowParse.Spec

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let parsed fragment msg =
  W.lemma_parse_tls_message_handshake_some fragment msg;
  W.lemma_parse_handshake_stream_def fragment;
  W.lemma_parse_handshake_stream_bounds fragment (M.TlsHandshake msg) (B.length fragment);
  W.lemma_parse_tls_message_round_trip TLS13.Types.Handshake fragment;
  match msg with
  | M.ClientHello _ | M.ServerHello _ ->
    Seq.lemma_eq_elim fragment (W.serialize_handshake msg)

let received_client raw ch =
  eliminate exists (fragment:B.bytes).
    W.parse_record_wire raw == Some (TLS13.Types.Handshake,fragment,B.length raw) /\
    W.parse_tls_message TLS13.Types.Handshake fragment == Some (M.TlsHandshake (M.ClientHello ch))
  with (parsed fragment (M.ClientHello ch))

let representable_server sh =
  match sh.SH.body with
  | SHB.HelloRetryRequest _ -> ()
  | SHB.ServerHello_body_false body ->
    assert (W.serverHello_representable sh);
    W.lemma_synth_handshake_msg_server_hello_sh sh body;
    R.lemma_serialize_handshake_server_hello sh;
    let wire = W.serialize_handshake (M.ServerHello sh) in
    Seq.lemma_eq_elim wire (LP.serialize G.handshake_serializer (G.Body_server_hello sh));
    LP.parse_serialize G.handshake_serializer (G.Body_server_hello sh);
    R.lemma_ptm_handshake_some wire (G.Body_server_hello sh) (M.ServerHello sh);
    parsed wire (M.ServerHello sh)

let supported_server sh share =
  W.lemma_serverHello_representable sh;
  assert (Some? (Sem.serverHello_kex_share sh));
  representable_server sh

let hello_prefix ch sh tail =
  let first = W.serialize_handshake (M.ClientHello ch) in
  let second = W.serialize_handshake (M.ServerHello sh) in
  let suffix = B.append second tail in
  let full = B.append first suffix in
  Seq.append_assoc first second tail;
  SP.append_slices first suffix;
  SP.append_slices second tail;
  W.lemma_parse_handshake_strong_prefix first full (M.ClientHello ch) (B.length first);
  W.lemma_parse_handshake_strong_prefix second suffix (M.ServerHello sh) (B.length second);
  Seq.lemma_eq_elim suffix (B.drop (B.length first) full)

let checkpoint_hellos hs ch sh hello finished =
  let first = W.serialize_handshake (M.ClientHello ch) in
  let second = W.serialize_handshake (M.ServerHello sh) in
  let prefix = B.append first second in
  assert (hello == prefix)
    by (FStar.Tactics.norm [delta_only [`%Corr.transcript_checkpoint_bytes;
          `%Corr.append_handshake_bytes]; iota; zeta]; FStar.Tactics.smt ());
  hello_prefix ch sh Seq.empty;
  Seq.append_empty_r prefix;
  assert (T.hellos hello == Some (ch,sh));
  match hs.CS.hs_encrypted_extensions, hs.CS.hs_certificate,
        hs.CS.hs_certificate_verify, hs.CS.hs_server_finished with
  | Some ee, Some cert, Some cv, Some sf ->
    let ee_raw = W.serialize_handshake (M.EncryptedExtensions ee) in
    let cert_raw = W.serialize_handshake (M.Certificate cert) in
    let cv_raw = W.serialize_handshake (M.CertificateVerify cv) in
    let sf_raw = W.serialize_handshake (M.Finished sf) in
    let tail = B.append (B.append (B.append ee_raw cert_raw) cv_raw) sf_raw in
    assert (finished ==
      B.append (B.append (B.append (B.append prefix ee_raw) cert_raw) cv_raw) sf_raw)
      by (FStar.Tactics.norm [delta_only [`%Corr.transcript_checkpoint_bytes;
            `%Corr.append_handshake_bytes]; iota; zeta]; FStar.Tactics.smt ());
    Seq.append_assoc prefix ee_raw cert_raw;
    Seq.append_assoc prefix (B.append ee_raw cert_raw) cv_raw;
    Seq.append_assoc prefix (B.append (B.append ee_raw cert_raw) cv_raw) sf_raw;
    hello_prefix ch sh tail
  | _, _, _, _ ->
    assert False
      by (FStar.Tactics.norm [delta_only [`%Corr.transcript_checkpoint_bytes];
            iota; zeta]; FStar.Tactics.smt ())

let compatible limit parse hs ch sh client server hello finished =
  supported_server sh server;
  checkpoint_hellos hs ch sh hello finished;
  Encoding.bytes_inverse hello;
  Encoding.bytes_inverse finished
