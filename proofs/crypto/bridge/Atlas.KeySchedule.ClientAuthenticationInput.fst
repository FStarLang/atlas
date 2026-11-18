module Atlas.KeySchedule.ClientAuthenticationInput

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module HH = TLS13.Impl.Handle.Handshake
module DW = TLS13.Impl.Parser.DecoderWF
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module H = TLS13.Handshake.Spec
module Tr = TLS13.Transcript
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Seq = FStar.Seq
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module DR = TLS13.Impl.Client.DrainReplay
module Client = TLS13.Impl.Client
module Flight = Atlas.KeySchedule.ClientFlight
module DS = TLS13.Impl.Client.Driver.State
module ID = FStar.IndefiniteDescription
module Signature = Atlas.KeySchedule.ClientSignature
module HT = TLS13.Impl.Client.HandshakeTrace
module X = TLS13.X509.Spec
module Sem = TLS13.Wire.Semantics
module Certificate = Atlas.KeySchedule.ClientCertificate
module Read = Atlas.KeySchedule.ReadReplay

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let concrete limit =
  F.tabulate limit
    (fun transcript -> E.from_bytes (H.certificate_verify_input (Tr.hash (E.to_bytes transcript))))
    []

private let handler (limit:nat) (build:builder{realizes limit build})
  (before after:CS.connection_state) (response:CT.client_response)
  (msg:M.handshake_msg) (consumed:nat) (raw:B.bytes)
  : Lemma
      (requires HH.protected_receive_result before after response msg consumed raw /\
        B.length before.cs_model.model_handshake.hs_transcript <= limit /\
        (M.EncryptedExtensions? msg \/ M.Certificate? msg \/ M.CertificateVerify? msg \/ M.Finished? msg))
      (ensures project after ==
        (if response.status = CT.StepOk
         then accepted build (Receive.project before).transcript (project before) msg
         else project before))
  =
  E.bytes_inverse before.cs_model.model_handshake.hs_transcript;
  match msg with
  | M.EncryptedExtensions _ -> ()
  | M.Certificate cert ->
    (match TLS13.Wire.Semantics.certificate_entries cert with | [] -> () | _::_ -> ())
  | M.CertificateVerify _ -> ()
  | M.Finished _ ->
    (match before.cs_model.model_handshake.hs_keys.ks_master_secret with | None -> () | Some _ -> ())
  | _ -> false_elim ()

let correspondence input_limit transcript_limit alg sequence decode finished build traffic
  before after response input =
  E.bytes_inverse input;
  E.decode_encode traffic;
  Receive.messages_realize input_limit alg sequence decode;
  Input.correspondence input_limit transcript_limit alg sequence (Receive.messages decode) finished traffic
    before after response input;
  match DW.buffered_plaintext before.cs_model.model_record.record_read input with
  | None -> ()
  | Some (count,_,pt) ->
    (match W.parse_tls_message pt.M.content_type pt.M.fragment with
     | Some (M.TlsHandshake msg) ->
       (match msg with
        | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _ ->
          handler transcript_limit build before after response.response msg
            (B.length pt.M.fragment) (Seq.slice input 0 count)
        | _ -> false_elim ())
     | _ -> false_elim ())

let actual input_limit transcript_limit alg sequence more read index decode finished build traffic
  before after received pending old_network network old_app app execution =
  Receive.messages_realize input_limit alg sequence decode;
  Input.actual input_limit transcript_limit alg sequence more read index (Receive.messages decode) finished traffic
    before after received pending old_network network old_app app execution;
  match execution.BN.completed_drive_outcome with
  | BS.DriveYield received_input _ _ _ | BS.DriveReject received_input _ _ ->
    let response = received_input.DS.buffered_network_read.DS.network_read_buffer_resp in
    let input = BN.result_input received_input in
    let middle = ID.indefinite_description_ghost CS.connection_state
      (fun middle -> Client.coalesced_execution before middle response input old_network network old_app app /\
        DR.completed middle after) in
    (match DW.buffered_plaintext before.cs_model.model_record.record_read input with
     | None -> ()
     | Some _ -> ());
    assert (Client.direct_execution before middle response input);
    Flight.direct_empty before middle response input;
    Flight.empty_drain middle after;
    Seq.lemma_eq_elim input
      (BS.received_after (E.to_bytes pending) (Ghost.reveal execution.completed_drive_read_chunks));
    correspondence input_limit transcript_limit alg sequence decode finished build traffic before middle response input
  | _ -> ()

let selected key_limit input_limit signature_limit verify step =
  match step.before.cs_model.model_handshake.hs_validated_peer,
    step.before.cs_model.model_handshake.hs_certificate_verify,
    step.before.cs_model.model_handshake.hs_buffers.hb_certificate_verify_input with
  | Some peer, Some cv, Some input ->
    Signature.selected key_limit input_limit signature_limit verify peer.X.leaf_public_key input
      (Sem.certificateVerify_signature_bytes cv) step;
    (match step.HT.action with
     | HT.Local result _ _ -> if result.ready_local_processed then () else ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let selected_certificate count_limit item_limit hostname anchors time capacity verify step =
  match step.before.cs_model.model_handshake.hs_certificate,
    step.before.cs_model.model_handshake.hs_buffers.hb_certificate_leaf_der with
  | Some cert, Some leaf ->
    E.bytes_inverse leaf;
    Atlas.KeySchedule.ClientCertificate.selected count_limit item_limit hostname anchors time capacity
      verify cert leaf step;
    (match step.HT.action with
     | HT.Local result _ _ -> if result.ready_local_processed then () else ()
     | _ -> false_elim ())
  | _ -> false_elim ()

let consistent_accepted build transcript before msg =
  match msg with
  | M.Certificate cert ->
    (match Sem.certificate_entries cert with | [] -> () | _::_ -> ())
  | _ -> ()

let consistent_advance decode finished build public before traffic input =
  match decode input traffic with
  | None -> ()
  | Some (_,_,msg,_) -> consistent_accepted build public.Receive.transcript before msg

let consistent_run fuel more read index decode finished build public before traffic received pending =
  let result = Receive.run fuel more read index decode finished public traffic received pending in
  consistent_advance decode finished build public before traffic result.receive.Input.input.Read.pending

let consistent_certificate hostname before accepted =
  match before.leaf with | None -> () | Some _ -> ()

let consistent_signature before accepted = ()

let certificate_scope_from_consistent before =
  match before.certificate with
  | None -> false_elim ()
  | Some cert ->
    Certificate.bounds cert;
    (match Sem.certificate_entries cert with
     | [] -> false_elim ()
     | leaf::_ ->
       assert (before.leaf == Some (E.from_bytes leaf));
       E.bytes_inverse leaf;
       assert (certificate_scope Certificate.wire_bound Certificate.wire_bound before)
         by (FStar.Tactics.norm [delta_only [`%certificate_scope]; iota; zeta];
             FStar.Tactics.smt ()))

let certificate_scope_selected step =
  match step.HT.action with
  | HT.Local result network _ ->
    assert (Client.local_action_enabled step.before (B.length network) 0 CT.LocalValidateCertificate);
    certificate_scope_from_consistent (project step.before)
  | _ -> false_elim ()
