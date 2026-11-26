module Atlas.KeySchedule.ClientCertificate

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module CM = TLS13.Impl.ConnectionState.Model
module Bounds = TLS13.Impl.ConnectionState.Bounds
module HT = TLS13.Impl.Client.HandshakeTrace
module X = TLS13.X509.Spec
module XV = TLS13.Impl.X509.Validate
module Cert = TLS13.Wire.Generated.Certificate
module Sem = TLS13.Wire.Semantics
module E = Atlas.KeySchedule.Encoding
module Input = Atlas.KeySchedule.ClientInput
module Receive = Atlas.KeySchedule.ClientReceive
module L = FStar.List.Tot

type verifier = list TLS.Types.bytes -> Tot bool

let wire_bound : nat = 16777215

val bounds (cert:Cert.certificate)
  : Lemma
      (L.length (Sem.certificate_entries cert) <= wire_bound /\
       L.for_all (fun item -> B.length item <= wire_bound) (Sem.certificate_entries cert))

let encode_chain (chain:list B.bytes) : list TLS.Types.bytes = L.map E.from_bytes chain

let decision (hostname anchors:B.bytes) (time capacity:nat) (chain:list B.bytes) : GTot bool =
  match chain with
  | [] -> false
  | leaf::_ ->
    B.length leaf <= capacity &&
    XV.validate_into_checked hostname time anchors chain (B.length leaf)

let realizes (count_limit item_limit:nat) (hostname anchors:B.bytes) (time capacity:nat)
  (verify:verifier) : prop =
  forall chain.
    L.length chain <= count_limit /\ L.for_all (fun item -> L.length item <= item_limit) chain ==>
      verify chain == decision hostname anchors time capacity (L.map E.to_bytes chain)

val concrete (count_limit item_limit:nat) (hostname anchors:B.bytes) (time capacity:nat)
  : GTot (verify:verifier{realizes count_limit item_limit hostname anchors time capacity verify})

val correspondence (count_limit item_limit:nat) (hostname anchors:B.bytes) (time capacity:nat)
  (verify:verifier{realizes count_limit item_limit hostname anchors time capacity verify})
  (chain:list B.bytes)
  : Lemma
      (requires L.length chain <= count_limit /\
        L.for_all (fun item -> B.length item <= item_limit) chain)
      (ensures verify (encode_chain chain) == decision hostname anchors time capacity chain)

let peer (hostname leaf:B.bytes) : X.peer_identity =
  {X.validated_hostname=hostname; X.leaf_public_key=leaf; X.permitted_signature_schemes=[]}

let advance (before:Receive.state) (accepted:bool) : Receive.state =
  if accepted then
    {before with Receive.metadata={before.Receive.metadata with
      Input.control=CS.ControlHandshaking CS.HsCertificateValidated;
      Input.peer_validated=true}}
  else before

val zero_write (written requested:FStar.SizeT.t)
  : Lemma (requires requested == 0sz /\ FStar.SizeT.v written <= FStar.SizeT.v requested)
    (ensures written == 0sz)

val selected (count_limit item_limit:nat) (hostname anchors:B.bytes)
  (time:nat) (capacity:nat{capacity <= Bounds.max_public_key_len})
  (verify:verifier{realizes count_limit item_limit hostname anchors time capacity verify})
  (cert:Cert.certificate) (leaf:B.bytes) (step:HT.step)
  : Lemma
      (requires HT.valid step /\ HT.certificate_checks capacity [step] /\
        (match step.action with
         | HT.Local result _ _ ->
           result.ready_local_action.next_local_kind == CT.LocalValidateCertificate
         | _ -> False) /\
        step.before.cs_model.model_handshake.hs_certificate == Some cert /\
        step.before.cs_model.model_handshake.hs_buffers.hb_certificate_leaf_der == Some leaf /\
        step.before.cs_model.model_config.config_server_name == hostname /\
        step.before.cs_model.model_config.config_trust_store.X.anchors == anchors /\
        step.before.cs_model.model_config.config_validation_time.X.seconds_since_epoch == time /\
        (match Sem.certificate_entries cert with | first::_ -> first == leaf | [] -> False) /\
        L.length (Sem.certificate_entries cert) <= count_limit /\
        L.for_all (fun item -> B.length item <= item_limit) (Sem.certificate_entries cert))
      (ensures (
        let accepted = verify (encode_chain (Sem.certificate_entries cert)) in
        step.final_history == step.history /\
        HT.continuing step.action == accepted /\
        step.after ==
          (if accepted then CM.validated_certificate_state step.before (peer hostname leaf)
           else step.before) /\
        Receive.project step.after == advance (Receive.project step.before) accepted /\
        HT.step_sent step.before.cs_wire_log.raw_sent step.action == step.before.cs_wire_log.raw_sent /\
        (match step.action with
         | HT.Local result _ _ -> result.ready_local_processed == accepted
         | _ -> False)))
