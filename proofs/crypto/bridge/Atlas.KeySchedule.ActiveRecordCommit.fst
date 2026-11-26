module Atlas.KeySchedule.ActiveRecordCommit

module M = TLS13.Impl.ConnectionState.Model
module S = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module R = TLS13.Record.Spec
module B = TLS13.Bytes
module N = Atlas.KeySchedule.ActiveRecordNonce
module U = FStar.UInt64
module K = Atlas.KeySchedule.ActiveRecordKeys
module T = Atlas.KeySchedule.ActiveTrafficFinished
module Fin = TLS13.Wire.Generated.Finished
module Canon = TLS13.Spec.StateMachine.Canonical
module Msg = TLS13.Messages
module Ty = TLS13.Types
module W = TLS13.Wire.Spec
module CL = TLS13.ConnectionLog

let writer (st:S.connection_state) = st.cs_model.model_record.record_write
let initial (#a:C.aead_alg) (x:T.expand a) (secret:C.secret) (v:R.direction_state) =
  let key,iv = K.derived x secret in v.epoch == R.Application /\ v.alg == a /\
    v.seq == 0 /\ v.key == Some key /\ v.static_iv == Some iv

let install (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l})
  (st:S.connection_state) (secret:C.secret)
  (ev:S.role_traffic_key_install{ev.install_payload.install_epoch == S.TrafficApplication /\
    ev.install_payload.install_material == S.traffic_key_material_for_secret a secret}) :
  Lemma (let before = st.cs_model.model_record in
    let after = (M.installed_traffic_keys_for_role_state st ev).cs_model.model_record in
    match ev.install_payload.install_direction with
    | S.TrafficRead -> initial x secret after.record_read /\ after.record_write == before.record_write
    | S.TrafficWrite -> after.record_read == before.record_read /\
      (if ev.install_role = S.ClientEndpoint then after.record_write == before.record_write
       else initial x secret after.record_write)) =
  match ev.install_role,ev.install_payload.install_direction with
  | S.ClientEndpoint,S.TrafficWrite | S.ServerEndpoint,S.TrafficWrite
  | S.ClientEndpoint,S.TrafficRead | S.ServerEndpoint,S.TrafficRead -> ()

let client_finished (a:C.aead_alg) (x:T.expand a{forall s l. x s l == T.native a s l}) (secret:C.secret)
  (st:S.connection_state{st.cs_model.model_handshake.hs_keys.ks_client_application_traffic ==
    Some (S.traffic_key_material_for_secret a secret)}) (fin:Fin.finished) (wire:B.bytes) :
  Lemma (let after = (M.sent_client_finished_state st fin wire).cs_model.model_record in
    initial x secret after.record_write /\ after.record_read == st.cs_model.model_record.record_read) = ()

type attempt = | Refused | Data : payload:B.bytes -> wire:B.bytes -> attempt | Close of B.bytes

let allowed (st:S.connection_state) (op:attempt) : GTot prop = match op with
  | Refused -> True
  | Data bytes wire -> M.can_send_application_data st bytes wire
  | Close wire -> M.can_send_close_notify st wire

let committed (st:S.connection_state) (op:attempt) = match op with
  | Refused -> st
  | Data bytes wire -> M.sent_application_data_state st bytes wire
  | Close wire -> M.sent_close_notify_state st wire

let sealed (st:S.connection_state) (msg:Msg.tls_message) (wire:B.bytes) : prop =
  let w = writer st in exists key iv ct. w.key == Some key /\ w.static_iv == Some iv /\
    W.parse_record wire == Some (Ty.Application_data,ct,B.length wire) /\
    ct == C.aead_seal w.alg key (C.tls13_record_nonce iv w.seq) (Canon.record_header_aad wire)
      (Canon.sent_tls_inner_plaintext_fragment msg)

private let ciphertext (st:S.connection_state) (msg:Msg.tls_message) (wire:B.bytes) :
  Lemma (requires Canon.sent_single_protected_message_seal_from (writer st) msg wire)
    (ensures sealed st msg wire) =
  let w = writer st in
  match w.key,w.static_iv with | Some _,Some _ | None,_ | _,None -> ()

let wire_image (st:S.connection_state) (op:attempt{allowed st op}) :
  Lemma (match op with | Refused -> True | Data bytes wire -> sealed st (Msg.TlsApplicationData bytes) wire
    | Close wire -> sealed st (Msg.TlsAlert Ty.Close_notify) wire) =
  match op with | Refused -> ()
  | Data bytes wire ->
    let msg = Msg.TlsApplicationData bytes in
    assert (Canon.sent_event_seal_projection st.cs_model
      (S.ConnNetworkEvent {CL.message_direction=CL.Sent;message_value=msg}) wire);
    assert (Canon.sent_application_data_records_seal_from (writer st) bytes wire);
    ciphertext st msg wire
  | Close wire -> ciphertext st (Msg.TlsAlert Ty.Close_notify) wire

let rec execute (st:S.connection_state) (ops:list attempt) : Tot S.connection_state (decreases ops) =
  match ops with | [] -> st | op::tl -> execute (committed st op) tl
let rec valid (st:S.connection_state) (ops:list attempt) : GTot prop (decreases ops) =
  match ops with | [] -> True | op::tl -> allowed st op /\ valid (committed st op) tl
let rec count (ops:list attempt) : Tot nat (decreases ops) =
  match ops with | [] -> 0 | op::tl -> (if Refused? op then 0 else 1) + count tl

let rec advances (st:S.connection_state) (ops:list attempt) :
  Lemma (requires valid st ops)
    (ensures (let w = writer st in let v = writer (execute st ops) in
      v.seq == w.seq + count ops /\ v.key == w.key /\ v.static_iv == w.static_iv /\ v.epoch == w.epoch /\
      (count ops > 0 ==> U.fits v.seq))) (decreases ops) =
  match ops with | [] -> () | op::tl ->
    advances (committed st op) tl;
    match op with | Refused | Data _ _ | Close _ -> ()

let next_nonce (st:S.connection_state) (ops:list attempt{valid st ops}) (op:attempt{not (Refused? op)})
  (iv:C.aead_nonce{(writer st).static_iv == Some iv}) (previous:N.sequence) :
  Lemma (requires allowed (execute st ops) op /\ previous < (writer st).seq + count ops)
    (ensures (let w = writer (execute st ops) in w.static_iv == Some iv /\
      C.tls13_record_nonce iv previous <> C.tls13_record_nonce iv w.seq)) =
  advances st ops;
  let w = writer (execute st ops) in
  (match op with | Data _ _ | Close _ -> assert (U.fits (w.seq + 1)));
  if C.tls13_record_nonce iv previous = C.tls13_record_nonce iv w.seq then N.injective iv previous w.seq
