module TLS13.Impl.Server.LocalTrace

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module S = TLS13.Impl.Server
module ST = TLS13.Impl.Server.Types
module RT = TLS13.Crypto.RandomTrace
module L = FStar.List.Tot
module SP = TLS13.Impl.Server.SignaturePreservation
module SZ = FStar.SizeT
module CPI = Common.ProtocolImplementation
module CL = TLS13.ConnectionLog

noeq type step = {
  before: CS.connection_state;
  after: CS.connection_state;
  kind: ST.local_event_kind;
  response: ST.server_response;
  entropy: RT.trace;
  network: B.bytes;
  application: B.bytes;
  written: SZ.t;
}

let flight_send (kind:ST.local_event_kind) : bool =
  match kind with
  | ST.LocalSendEncryptedExtensions | ST.LocalSendCertificate
  | ST.LocalSendCertificateVerify | ST.LocalSendServerFinished -> true
  | _ -> false

let sized (s:step) : prop =
  flight_send s.kind ==> S.exact_flight_capacity s.before s.kind (B.length s.network)

let ready (identity:B.bytes) (s:step) : prop =
  exists (certificate_chain:B.bytes).
    ST.server_local_event_input_ready_with_credentials
      s.before s.kind B.empty certificate_chain identity

let valid (identity secret:B.bytes) (s:step) : prop =
  ready identity s /\ sized s /\
  TLS13.Impl.Server.Schedule.flight_gate s.before s.kind /\
  S.flight_send_result s.before s.kind (B.length s.network) s.response /\
  S.local_transition_draws s.before s.after identity secret s.kind s.response s.entropy /\
  ST.server_local_event_end_to_end_correct
    s.before s.after s.response s.kind B.empty s.network s.application /\
  SZ.v s.written <= SZ.v s.response.ST.network_out_len

let rec follows (identity secret:B.bytes) (before after:CS.connection_state)
  (steps:list step) : Tot prop (decreases steps) =
  match steps with
  | [] -> before == after
  | s::rest ->
    before == s.before /\ valid identity secret s /\
    follows identity secret s.after after rest

let rec draws (steps:list step) : RT.trace =
  match steps with
  | [] -> []
  | s::rest -> L.append s.entropy (draws rest)

let rec successful (steps:list step) : Tot prop =
  match steps with
  | [] -> True
  | s::rest ->
    s.response.ST.status == ST.StepOk /\
    SZ.eq s.written s.response.ST.network_out_len /\ successful rest

let rec complete (steps:list step) : Tot prop =
  match steps with
  | [] -> True
  | s::rest -> SZ.eq s.written s.response.ST.network_out_len /\ complete rest

let rec ordered (steps:list step) : Tot prop =
  match steps with
  | [] -> True
  | s::rest ->
    ((s.response.ST.status == ST.StepOk /\
      SZ.eq s.written s.response.ST.network_out_len) \/ rest == []) /\ ordered rest

let rec sent (initial:B.bytes) (steps:list step) : Tot B.bytes (decreases steps) =
  match steps with
  | [] -> initial
  | s::rest -> sent (B.append initial (CPI.output_prefix s.network s.written)) rest

val single (identity secret:B.bytes) (s:step)
  : Lemma
      (requires valid identity secret s)
      (ensures follows identity secret s.before s.after [s] /\
        draws [s] == s.entropy /\ ordered [s] /\
        (s.response.ST.status == ST.StepOk /\
         SZ.eq s.written s.response.ST.network_out_len ==> successful [s]) /\
        (complete [s] <==> SZ.eq s.written s.response.ST.network_out_len))

val flight_sent (identity secret:B.bytes) (s:step)
  : Lemma
      (requires valid identity secret s /\ flight_send s.kind)
      (ensures s.response.ST.status == ST.StepOk)

val unsigned_step (identity secret:B.bytes) (s:step)
  : Lemma
      (requires valid identity secret s /\ s.kind <> ST.LocalSignCertificateVerify /\
        s.before.CS.cs_model.CS.model_config.CS.config_role == CS.ServerEndpoint)
      (ensures SP.same s.before s.after)

val unchanged_step (identity secret:B.bytes) (s:step)
  : Lemma
      (requires valid identity secret s /\
        (s.kind <> ST.LocalSignCertificateVerify \/ s.response.ST.status <> ST.StepOk))
      (ensures SP.same s.before s.after)

let signature_source (identity secret:B.bytes) (before after:CS.connection_state)
  (steps:list step) : prop =
  SP.same before after \/
  (exists s. L.memP s steps /\ valid identity secret s /\
    s.kind == ST.LocalSignCertificateVerify /\ s.response.ST.status == ST.StepOk /\
    SP.same s.after after)

val signature_source_follows (identity secret:B.bytes) (before after:CS.connection_state)
  (steps:list step)
  : Lemma
      (requires follows identity secret before after steps)
      (ensures signature_source identity secret before after steps)
      (decreases steps)

val append (identity secret:B.bytes) (before middle after:CS.connection_state)
  (left right:list step)
  : Lemma
      (requires follows identity secret before middle left /\
        follows identity secret middle after right /\
        ordered left /\ ordered right /\ successful left)
      (ensures follows identity secret before after (L.append left right) /\
        ordered (L.append left right) /\
        draws (L.append left right) == L.append (draws left) (draws right) /\
        L.length (L.append left right) == L.length left + L.length right /\
        (successful right <==> successful (L.append left right)) /\
        (complete (L.append left right) <==> complete left /\ complete right))
      (decreases left)

val sent_append (initial:B.bytes) (left right:list step)
  : Lemma (sent initial (L.append left right) == sent (sent initial left) right)
      (decreases left)

val sent_complete (identity secret:B.bytes) (before after:CS.connection_state)
  (steps:list step)
  : Lemma
      (requires follows identity secret before after steps /\ complete steps)
      (ensures sent before.CS.cs_wire_log.CL.raw_sent steps == after.CS.cs_wire_log.CL.raw_sent)
      (decreases steps)

val partial_is_last (prefix:list step) (s:step) (suffix:list step)
  : Lemma
      (requires ordered (L.append prefix (s::suffix)) /\
        SZ.v s.written < SZ.v s.response.ST.network_out_len)
      (ensures suffix == [])
      (decreases prefix)
