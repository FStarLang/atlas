module Atlas.KeySchedule.ActiveFlightEncoding

friend TLS13.Wire.Spec

module CS = TLS13.Spec.StateMachine
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Corr = TLS13.Spec.StateMachine.Correspondence
module M = TLS13.Messages
module B = TLS13.Bytes
module W = TLS13.Wire.Spec
module G = TLS13.Wire.Generated.Handshake
module Cert = TLS13.Wire.Generated.Certificate
module RH = TLS13.Wire.Spec.Reveal.Handshake
module LP = LowParse.Spec
module Seq = FStar.Seq
module SP = FStar.Seq.Properties

let rec encode (msgs:list M.handshake_msg) : GTot B.bytes =
  match msgs with | [] -> B.empty | m::tl -> B.append (W.serialize_handshake m) (encode tl)

let raw (m:G.handshake) = LP.serialize G.handshake_serializer m
let rec wire (ms:list G.handshake) : GTot B.bytes =
  match ms with | [] -> B.empty | m::tl -> B.append (raw m) (wire tl)

private let head (m:G.handshake) (tl:list G.handshake) : Lemma (
  let n = B.length (raw m) in LP.parse G.handshake_parser (wire (m::tl)) == Some (m,n) /\
  B.drop n (wire (m::tl)) == wire tl) =
  let raw = raw m in let tail = wire tl in
  SP.append_slices raw tail;
  Seq.lemma_eq_elim tail (B.drop (B.length raw) (B.append raw tail));
  LP.parse_serialize G.handshake_serializer m;
  LP.parse_strong_prefix G.handshake_parser raw (wire (m::tl))

let rec unique (xs ys:list G.handshake)
  : Lemma (requires wire xs == wire ys)
    (ensures xs == ys) (decreases xs) =
  match xs,ys with
  | [],[] -> ()
  | x::tl,[] -> head x tl; G.handshake_bytesize_eq x; (match x with
    | G.Body_client_hello _ | G.Body_server_hello _ | G.Body_encrypted_extensions _ | G.Body_certificate _
    | G.Body_certificate_verify _ | G.Body_finished _ | G.Body_key_update _ -> ())
  | [],y::tl -> head y tl; G.handshake_bytesize_eq y; (match y with
    | G.Body_client_hello _ | G.Body_server_hello _ | G.Body_encrypted_extensions _ | G.Body_certificate _
    | G.Body_certificate_verify _ | G.Body_finished _ | G.Body_key_update _ -> ())
  | x::tl,y::rest -> head x tl; head y rest; unique tl rest

let messages (h:CS.handshake_state) : GTot (option (list M.handshake_msg)) =
  match h.hs_client_hello,h.hs_server_hello,h.hs_encrypted_extensions,h.hs_certificate,h.hs_certificate_verify with
  | Some ch,Some sh,Some ee,Some cert,Some cv ->
    Some [M.ClientHello ch;M.ServerHello sh;M.EncryptedExtensions ee;M.Certificate cert;M.CertificateVerify cv]
  | _,_,_,_,_ -> None

let checkpoint (h:CS.handshake_state) : Lemma (
    Corr.transcript_checkpoint_bytes Id.TH_before_SF h == (match messages h with | None -> None | Some ms -> Some (encode ms))) =
  match h.hs_client_hello,h.hs_server_hello,h.hs_encrypted_extensions,h.hs_certificate,h.hs_certificate_verify with
  | Some ch,Some sh,Some ee,Some cert,Some cv ->
    let a = W.serialize_handshake (M.ClientHello ch) in let b = W.serialize_handshake (M.ServerHello sh) in
    let c = W.serialize_handshake (M.EncryptedExtensions ee) in let d = W.serialize_handshake (M.Certificate cert) in
    let e = W.serialize_handshake (M.CertificateVerify cv) in
    assert (Corr.transcript_checkpoint_bytes Id.TH_before_SF h ==
      Some (B.append (B.append (B.append (B.append a b) c) d) e))
      by (FStar.Tactics.norm [delta_only [`%Corr.transcript_checkpoint_bytes;`%Corr.append_handshake_bytes]; iota; zeta];
        FStar.Tactics.smt ());
    assert (encode [M.ClientHello ch;M.ServerHello sh;M.EncryptedExtensions ee;M.Certificate cert;M.CertificateVerify cv]
      == B.append a (B.append b (B.append c (B.append d (B.append e B.empty)))))
      by (FStar.Tactics.norm [delta_only [`%encode]; iota; zeta]; FStar.Tactics.smt ());
    Seq.lemma_eq_elim (B.append e B.empty) e;
    Seq.append_assoc (B.append (B.append a b) c) d e;
    Seq.append_assoc (B.append a b) c (B.append d e);
    Seq.append_assoc a b (B.append c (B.append d e))
  | _,_,_,_,_ -> ()

let packet_list (h:CS.handshake_state) : GTot (list G.handshake) =
  match h.hs_client_hello,h.hs_server_hello,h.hs_encrypted_extensions,h.hs_certificate,h.hs_certificate_verify with
  | Some ch,Some sh,Some ee,Some cert,Some cv ->
    G.Body_client_hello ch::G.Body_server_hello sh::G.Body_encrypted_extensions ee::
      (if Cert.certificate_bytesize cert <= 16777215 then [G.Body_certificate cert;G.Body_certificate_verify cv]
       else [G.Body_certificate_verify cv])
  | _,_,_,_,_ -> []

private let packed (h:CS.handshake_state{Some? (messages h)}) : Lemma
  (wire (packet_list h) == encode (Some?.v (messages h))) =
  match h.hs_client_hello,h.hs_server_hello,h.hs_encrypted_extensions,h.hs_certificate,h.hs_certificate_verify with
  | Some ch,Some sh,Some ee,Some cert,Some cv ->
    RH.lemma_serialize_handshake_client_hello ch; RH.lemma_serialize_handshake_server_hello sh;
    RH.lemma_serialize_handshake_encrypted_extensions ee; RH.lemma_serialize_handshake_certificate_verify cv;
    if Cert.certificate_bytesize cert <= 16777215 then RH.lemma_serialize_handshake_certificate cert
    else (assert (W.serialize_handshake (M.Certificate cert) == B.empty);
      let tail = encode [M.CertificateVerify cv] in
      Seq.lemma_eq_elim (B.append B.empty tail) tail)
  | _,_,_,_,_ -> false_elim ()

let agrees x y =
  checkpoint x; checkpoint y;
  packed x; packed y; unique (packet_list x) (packet_list y)
