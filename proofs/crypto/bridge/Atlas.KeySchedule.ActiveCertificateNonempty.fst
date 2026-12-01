module Atlas.KeySchedule.ActiveCertificateNonempty

// The empty byte string does not parse as an X.509 certificate, so every
// registered alias leaf, and every directory identity, is nonempty.
module B = TLS13.Bytes
module XG = TLS13.Wire.Generated.X509
open LowParse.Spec.Base
open LowParse.Spec.Combinators
open ASN1.Base
open ASN1.Spec.ILC
open ASN1.Spec.IdentifierU32
module I = ASN1.Spec.Interpreter
module Seq = FStar.Seq
module Int = LowParse.Spec.Int

private let ident_empty () : Lemma (parse parse_asn1_identifier_U32 Seq.empty == None) =
  lemma_parse_asn1_identifier_first_inj ();
  parser_kind_prop_equiv Int.parse_u8_kind Int.parse_u8;
  and_then_eq #_ #_ Int.parse_u8 #parse_asn1_identifier_first_kind parse_asn1_identifier_first Seq.empty

module TC = LowParse.Tot.Combinators
private let ilc_empty (id:asn1_id_t) (#ack:asn1_content_k) (p:asn1_weak_parser (asn1_content_t ack)) :
  Lemma (parse (parse_asn1_ILC id p) Seq.empty == None) =
  ident_empty ();
  TC.parse_filter_eq #asn1_strong_parser_kind parse_asn1_identifier_U32 (fun id' -> id' = id) Seq.empty;
  let pf = TC.parse_filter #asn1_strong_parser_kind parse_asn1_identifier_U32 (fun id' -> id' = id) in
  TC.nondep_then_eq #_ #_ pf #asn1_strong_parser_kind (parse_asn1_LC p) Seq.empty;
  let pn = TC.nondep_then #_ #_ pf #asn1_strong_parser_kind (parse_asn1_LC p) in
  TC.parse_synth_eq #_ #_ #(asn1_content_t ack) pn snd Seq.empty

let empty_key () : Lemma (TLS13.Crypto.Spec.certificate_raw_public_key B.empty == None) =
  TLS13.X509.KeySpec.Def.certificate_raw_public_key_def B.empty;
  assert (I.asn1_as_parser XG.k_Certificate == parse_asn1_ILC XG.id_Certificate (I.asn1_content_as_parser XG.c_Certificate)) by
    (FStar.Tactics.norm [delta_only [`%XG.k_Certificate; `%I.asn1_as_parser]; zeta; iota]; FStar.Tactics.trefl ());
  ilc_empty XG.id_Certificate (I.asn1_content_as_parser XG.c_Certificate);
  Seq.lemma_empty B.empty;
  assert (TLS13.X509.Profile.parse_full XG.k_Certificate B.empty == None);
  assert (TLS13.X509.KeySpec.certificate_key B.empty == None)

let nonempty (b:B.bytes) : Lemma (requires Some? (TLS13.Crypto.Spec.certificate_raw_public_key b)) (ensures B.length b > 0) =
  if B.length b = 0 then (Seq.lemma_empty b; Seq.lemma_empty B.empty; empty_key ())

module N = Atlas.KeySchedule.ActiveHandshake
module Alias = Atlas.KeySchedule.ActiveAliases

let rec directory (#count:pos) (#keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count)
  (bs:list (Alias.binding keys)) (name:TLS13.Types.hostname) :
  Lemma (ensures (match N.lookup name (Alias.directory bs) with | None -> True | Some cred -> B.length cred.N.identity > 0))
    (decreases bs) =
  match bs with | [] -> () | b::tl -> if name = b.Alias.name then nonempty b.Alias.leaf else directory tl name

// An ECDSA-P256 credential (every registered refresh leaf) is nonempty.
let ecdsa (b:B.bytes) :
  Lemma (requires TLS13.Crypto.Spec.credential_signature_scheme b == TLS13.Types.Ecdsa_secp256r1_sha256)
    (ensures B.length b > 0) =
  TLS13.Crypto.Spec.lemma_credential_signature_scheme_def b; nonempty b
