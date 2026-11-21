module Atlas.KeySchedule.ActiveClientHellos

open TLS13.Spec.StateMachine
module CP = Atlas.KeySchedule.Checkpoints
module Origin = Atlas.KeySchedule.ActiveClientOrigin
module Tr = Atlas.KeySchedule.Transcript
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module R = TLS13.Spec.StateMachine.Reachability
module Lem = TLS13.ConnectionState.Lemmas
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module B = TLS13.Bytes
module SH = TLS13.Wire.Generated.ServerHello
module CH = TLS13.Wire.Generated.ClientHello
module ID = FStar.IndefiniteDescription
module RTC = FStar.ReflexiveTransitiveClosure
module Sem = TLS13.Wire.Semantics
module SHB = TLS13.Wire.Generated.ServerHello_body

let supported (sh:SH.serverHello) : prop =
  match Sem.serverHello_cipher_suite sh with
  | Some cs -> TLS13.Handshake.Spec.is_supported_cipher_suite cs
  | None -> False

module G = TLS13.Wire.Generated.Handshake
module RV = TLS13.Wire.Spec.Reveal.Handshake
module LP = LowParse.Spec
module Seq = FStar.Seq
module SP = FStar.Seq.Properties

private let retry (ch:CH.clientHello) (sh:SH.serverHello{SHB.HelloRetryRequest? sh.body}) (tail:B.bytes)
  : Lemma (requires CP.parseback (M.ClientHello ch))
    (ensures Tr.hellos (B.append (B.append (W.serialize_handshake (M.ClientHello ch))
      (W.serialize_handshake (M.ServerHello sh))) tail) == None) =
  let first = W.serialize_handshake (M.ClientHello ch) in
  let second = W.serialize_handshake (M.ServerHello sh) in
  let suffix = B.append second tail in let full = B.append first suffix in
  Seq.append_assoc first second tail;
  SP.append_slices first suffix;
  SP.append_slices second tail;
  W.lemma_parse_handshake_strong_prefix first full (M.ClientHello ch) (B.length first);
  Seq.lemma_eq_elim suffix (B.drop (B.length first) full);
  let wire = G.Body_server_hello sh in
  RV.lemma_serialize_handshake_server_hello sh;
  Seq.lemma_eq_elim second (LP.serialize G.handshake_serializer wire);
  LP.parse_serialize G.handshake_serializer wire;
  (match sh.body with | SHB.HelloRetryRequest b -> W.lemma_synth_handshake_msg_server_hello_hrr sh b);
  RV.lemma_ptm_handshake_some second wire M.HelloRetryRequest;
  W.lemma_parse_handshake_validated_prefix second wire (B.length second);
  SP.append_slices second B.empty;
  Seq.lemma_eq_elim second (Seq.slice second 0 (B.length second));
  W.lemma_parse_handshake_strong_prefix second suffix M.HelloRetryRequest (B.length second)

let shape (m:connection_model) : prop =
  m.model_config.config_role == ClientEndpoint ==>
    (match m.model_handshake.hs_server_hello with
     | None -> True | Some sh -> supported sh)

private let delta (st next:connection_state) (d:connection_delta)
  : Lemma (requires legal_connection_delta st d next /\ shape st.cs_model)
    (ensures shape next.cs_model) =
  let m = st.cs_model in
  Lem.lemma_step_model_preserves_config m d.delta_event next.cs_model;
  if m.model_config.config_role = ClientEndpoint then
    match d.delta_event with
    | ConnProtectedHandshake s ->
      if s.protected_handshake_buffering then () else
      (match s.protected_handshake_message with
       | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ -> ()
       | _ -> false_elim ())
    | ConnLocalEvent e -> (match e with | LocalStartHandshake _ | LocalFail _ | _ -> ())
    | ConnNetworkEvent msg ->
      match msg.message_direction,msg.message_value with
      | CL.Received,M.TlsHandshake (M.ServerHello sh) -> assert (supported sh)
      | CL.Sent,M.TlsHandshake (M.ServerHello _) -> false_elim ()
      | _,_ -> assert (next.cs_model.model_handshake.hs_server_hello == m.model_handshake.hs_server_hello)

let reachable (st:connection_state) : Lemma (requires R.connection_state_consistent st) (ensures shape st.cs_model) =
  let p (x:connection_state) = shape x.cs_model in
  let one (x y:connection_state) : Lemma (p x /\ R.connection_state_single_step x y ==> p y) =
    if p x /\ R.connection_state_single_step x y then (
      let d = ID.indefinite_description_ghost connection_delta (fun d -> legal_connection_delta x d y) in
      delta x y d) in
  FStar.Classical.forall_intro_2 one;
  RTC.stable_on_closure R.connection_state_single_step p ()

// The received ServerHello need not already be known to select the target profile.
let checkpoint (st:connection_state) (t:B.bytes) (ch:CH.clientHello) (sh:SH.serverHello)
  : Lemma (requires (
      let m = st.cs_model in let h = m.model_handshake in
      R.connection_state_consistent st /\ m.model_config.config_role == ClientEndpoint /\
      m.model_control == ControlHandshaking HsServerFinishedVerified /\
      h.hs_client_hello == Some ch /\ h.hs_server_hello == Some sh /\ CP.parseback (M.ClientHello ch) /\
      Corr.transcript_checkpoint_bytes Id.TH_before_CV h == Some t /\ Some? (Tr.hellos t)))
    (ensures Tr.hellos t == Some (ch,sh)) =
  reachable st;
  Origin.reachable st;
  Lem.lemma_consistent_master_has_shared st;
  Lem.lemma_consistent_shared_secret_stable_client_x25519_projection st;
  assert (Corr.client_x25519_key_share_projection st);
  W.lemma_serverHello_representable sh;
  (match server_hello_kex sh with | Some _ -> () | None -> assert (Some? (server_hello_hybrid_share sh)));
  assert (W.serverHello_representable sh);
  (match sh.body with | SHB.HelloRetryRequest _ ->
    let h = st.cs_model.model_handshake in
    let e = W.serialize_handshake (M.EncryptedExtensions (Some?.v h.hs_encrypted_extensions)) in
    let c = W.serialize_handshake (M.Certificate (Some?.v h.hs_certificate)) in
    Seq.append_assoc (B.append (W.serialize_handshake (M.ClientHello ch)) (W.serialize_handshake (M.ServerHello sh))) e c;
    retry ch sh (B.append e c)
   | _ -> ());
  CP.representable_server sh;
  Origin.checkpoint_hellos st t ch sh
