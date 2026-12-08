module Atlas.KeySchedule.ActivePairHybridCheckpoint

(* The hybrid twin of [ActivePairCheckpoint.authorizes]: the transcript of
   the server's hybrid ServerHello is a no-PSK transcript whose shares are
   the Core hybrid pair (client share, response), so the checked Core
   handler authorizes the handshake schedule rooted at Combine. *)

module Lem = TLS13.ConnectionState.Lemmas
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module H = Atlas.KeySchedule.ActivePairHello
module HG = Atlas.KeySchedule.ActivePairHybridHelloGame
module CP = Atlas.KeySchedule.Checkpoints
module T = Atlas.KeySchedule.Transcript
module Plan = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH
module K = Atlas.KeySchedule.HybridKEX
module Enc = Atlas.KeySchedule.Encoding
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Sem = TLS13.Wire.Semantics
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module SerH = TLS13.Impl.Serializer.Handshake
module GNG = TLS13.Wire.Generated.NamedGroup
module Suite = TLS13.Wire.Generated.CipherSuite
module SHB = TLS13.Wire.Generated.ServerHello_body
module Check = TLS.Check
module Bound = TLS13.Impl.ConnectionState.Bounds

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let hconstructed (random:C.secret) (share:K.server_share) (session:B.bytes) (suite:Suite.cipherSuite) :
  Lemma (requires random <> SHB.serverHello_body_cst /\ B.length session <= 32 /\
      (suite == Suite.TLS_AES_128_GCM_SHA256 \/ suite == Suite.TLS_CHACHA20_POLY1305_SHA256))
    (ensures (let sh = SerH.poc_canonical_sh random share session GNG.X25519mlkem768 suite in
      T.server_mode sh == Some (Check.WithoutPSK TLS.Types.SHA256) /\
      CS.server_hello_kex sh == None /\
      CS.server_hello_hybrid_share sh == Some share /\
      CP.parseback (M.ServerHello sh) /\
      B.length (W.serialize_handshake (M.ServerHello sh)) == 1178 + B.length session)) =
  SerH.lemma_poc_canonical_sh_hybrid random share session suite;
  T.canonical_no_psk random share session GNG.X25519mlkem768 suite;
  let sh = SerH.poc_canonical_sh random share session GNG.X25519mlkem768 suite in
  (match Sem.serverHello_hybrid_share sh with
   | None -> ()
   | Some k -> FStar.Seq.lemma_eq_elim k share);
  W.lemma_serverHello_representable sh;
  assert (Some? (Sem.serverHello_hybrid_share sh));
  CP.representable_server sh

module Write = Atlas.KeySchedule.ActiveServerHelloWrite
module Check0 = Atlas.KeySchedule.ActivePairCheckpoint

let hauthorizes (st:CS.connection_state) (client:K.client_share) (random:C.secret) (share:K.server_share)
  (parse:TLS.Check.transcript{T.agrees Bound.max_transcript_len parse}) :
  Lemma (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\
    (match st.cs_model.model_handshake.hs_client_hello with
     | Some ch -> CS.client_hello_hybrid_key_share ch == Some client | None -> False) /\
    HG.hroom st /\ random <> SHB.serverHello_body_cst)
    (ensures (let raw = (HG.hproduce (H.header_of st) random share).H.transcript in
      let bytes = Enc.from_bytes raw in B.length raw <= Bound.max_transcript_len /\
      HG.hvalid (H.header_of st) random /\
      Plan.compatible parse (DH.encode_bytes client) (DH.response_encode client share) bytes bytes)) =
  Check0.before st;
  Atlas.KeySchedule.ActiveServerOffer.reachable st;
  let hdr = H.header_of st in let ch = Some?.v st.cs_model.model_handshake.hs_client_hello in
  TLS13.Impl.ConnectionState.Model.lemma_server_selected_suite_supported st;
  assert (hdr.H.prior == W.serialize_handshake (M.ClientHello ch));
  assert (HG.hvalid hdr random);
  let sh = HG.hmessage hdr random share in
  hconstructed random share hdr.H.session_id hdr.H.suite;
  let raw = (HG.hproduce hdr random share).H.transcript in
  assert (raw == B.append hdr.H.prior (W.serialize_handshake (M.ServerHello sh)));
  CP.hello_prefix ch sh B.empty; FStar.Seq.lemma_eq_elim B.empty FStar.Seq.empty; FStar.Seq.append_empty_r raw;
  assert (B.append raw B.empty == raw);
  assert (T.hellos raw == Some (ch,sh));
  Enc.bytes_inverse raw;
  assert (B.length raw <= Bound.max_transcript_len);
  assert (T.shares raw == Some (TLS.Handles.dh_handle (DH.encode_bytes client) (DH.response_encode client share)))
