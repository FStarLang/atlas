module Atlas.KeySchedule.ClientHello

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Sem = TLS13.Wire.Semantics
module Seq = FStar.Seq
module CH = TLS13.Wire.Generated.ClientHello
module Ext = TLS13.Wire.Generated.ExtensionClientHello
module Group = TLS13.Wire.Generated.NamedGroup
module Version = TLS13.Wire.Generated.OfferedVersion
module Sig = TLS13.Wire.Generated.SignatureScheme
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module G = TLS13.Wire.Generated.Handshake
module R = TLS13.Wire.Spec.Reveal.Handshake
module CP = Atlas.KeySchedule.Checkpoints
module LP = LowParse.Spec
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let constructed input key =
  let start = skeleton input key in
  CM.lemma_client_hello_of_start_matches start;
  (match Sem.clientHello_key_share_x25519 (message input key) with
   | None -> ()
   | Some share -> Seq.lemma_eq_elim share key)

let actual start =
  if Some? start.CS.start_client_hybrid_private then () else ()

let rec signatures_length (schemes:list Sig.signatureScheme)
  : Lemma (ensures L.length (W.synth_sig_schemes schemes) == L.length schemes)
      (decreases schemes) =
  match schemes with
  | [] -> W.lemma_synth_sig_schemes_nil ()
  | head::tail ->
    W.lemma_synth_sig_schemes_cons head tail;
    signatures_length tail

let representable (input:public_inputs) (key:C.x25519_public)
  : Lemma (W.clientHello_representable (message input key)) =
  constructed input key;
  let sn = CM.cho_sn_ext input.server_name in
  let sg = CM.cho_sg_ext_g input.hybrid_offered in
  let sa = CM.cho_sa_data input.signature_schemes in
  let se = CM.cho_sa_ext sa in
  let ke = CM.cho_ks_ext_g input.hybrid_offered input.hybrid_public key input.p256_public in
  let sv = CM.cho_sv_ext in
  let ss = W.synth_sig_schemes sa in
  signatures_length sa;
  match sn, sg, ke with
  | Ext.Extension_data_server_name names,
    Ext.Extension_data_supported_groups groups,
    Ext.Extension_data_key_share shares ->
    assert (Sem.kse_list_find_x25519 shares == Some key);
    assert (W.ch_key_share_pick shares == Some (Group.X25519, key));
    W.lemma_ch_server_name_host input.server_name [];
    W.lemma_ch_extensions_cons_sn names [sg; se; ke; sv] None None false [];
    W.lemma_ch_extensions_cons_sg groups [se; ke; sv] (Some input.server_name) None false [];
    W.lemma_ch_extensions_cons_sa sa [ke; sv] (Some input.server_name) None false [];
    W.lemma_ch_extensions_cons_ks shares [sv] (Some input.server_name) None false ss;
    W.lemma_ch_extensions_cons_sv [Version.Offered_TLS_1p3] []
      (Some input.server_name) (Some (Group.X25519, key)) false ss;
    W.lemma_ch_extensions_nil (Some input.server_name) (Some (Group.X25519, key)) true ss;
    W.lemma_clientHello_representable_scan (message input key)
  | _, _, _ -> ()

let parseback input key =
  representable input key;
  let ch = message input key in
  W.lemma_synth_handshake_msg_client_hello ch;
  R.lemma_serialize_handshake_client_hello ch;
  let wire = W.serialize_handshake (M.ClientHello ch) in
  Seq.lemma_eq_elim wire (LP.serialize G.handshake_serializer (G.Body_client_hello ch));
  LP.parse_serialize G.handshake_serializer (G.Body_client_hello ch);
  R.lemma_ptm_handshake_some wire (G.Body_client_hello ch) (M.ClientHello ch);
  CP.parsed wire (M.ClientHello ch)

let sent_state before after start raw =
  actual start;
  constructed (of_start start) start.CS.start_client_key_share_public
