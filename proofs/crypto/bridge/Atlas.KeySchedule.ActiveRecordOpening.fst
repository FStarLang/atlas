module Atlas.KeySchedule.ActiveRecordOpening

module S = TLS13.Spec.StateMachine
module Canon = TLS13.Spec.StateMachine.Canonical
module C = TLS13.Crypto.Spec
module R = TLS13.Record.Spec
module B = TLS13.Bytes
module W = TLS13.Wire.Spec
module Ty = TLS13.Types
module Msg = TLS13.Messages
module N = Atlas.KeySchedule.ActiveRecordNonce
module M = TLS13.Impl.ConnectionState.Model
module L = FStar.List.Tot

type packet = {nonce:C.aead_nonce; aad:B.bytes; ciphertext:B.bytes}
type entry = {packet:packet; inner:B.bytes}
let reader (st:S.connection_state) = st.cs_model.model_record.record_read
let decoded (m:Msg.tls_message) (inner:B.bytes) = match W.parse_plaintext inner with
  | None -> False | Some pt -> W.parse_tls_message pt.content_type pt.fragment == Some m

let packet_at (iv:C.aead_nonce) (seq:nat) (wire ct:B.bytes) : GTot packet =
  {nonce=C.tls13_record_nonce iv seq;aad=Canon.record_header_aad wire;ciphertext=ct}
let opened (alg:C.aead_alg) (key:C.aead_key alg) (p:packet) (msg:Msg.tls_message) =
  match C.aead_open alg key p.nonce p.aad p.ciphertext with | None -> False | Some inner -> decoded msg inner

let acceptance (st:S.connection_state) (msg:Msg.tls_message) (wire ct:B.bytes)
  (key:C.aead_key (reader st).alg{(reader st).key == Some key}) (iv:C.aead_nonce{(reader st).static_iv == Some iv}) :
  Lemma (requires Canon.received_single_protected_message_decode st.cs_model msg wire /\
    W.parse_record_wire wire == Some (Ty.Application_data,ct,B.length wire))
    (ensures opened (reader st).alg key (packet_at iv (reader st).seq wire ct) msg) =
  let w = reader st in let p = packet_at iv w.seq wire ct in
  match C.aead_open w.alg key p.nonce p.aad ct with
  | None -> ()
  | Some inner -> (match W.parse_plaintext inner with | None | Some _ -> ())

let authentic (a:C.aead_alg) (k:C.aead_key a) (e:entry) =
  let p = e.packet in B.length p.aad <= C.aead_max_len /\ B.length e.inner <= C.aead_max_len /\
    p.ciphertext == C.aead_seal a k p.nonce p.aad e.inner
let rec lookup (p:packet) (log:list entry) : Tot (option entry) (decreases log) =
  match log with | [] -> None | e::tl -> if e.packet = p then Some e else lookup p tl
let rec found (p:packet) (log:list entry) : Lemma
  (match lookup p log with | Some e -> e.packet == p /\ L.mem e log | None -> forall e. L.mem e log ==> e.packet <> p)
  (decreases log) =
  match log with | [] -> () | e::tl -> if e.packet <> p then found p tl

// The log is for one direction and epoch. Membership includes the nonce
// and the received header; matching just the ciphertext is not sufficient.
let origin (st:S.connection_state) (msg:Msg.tls_message) (wire ct:B.bytes)
  (key:C.aead_key (reader st).alg{(reader st).key == Some key}) (iv:C.aead_nonce{(reader st).static_iv == Some iv})
  (log:list entry{forall e. L.mem e log ==> authentic (reader st).alg key e}) :
  Lemma (requires Canon.received_single_protected_message_decode st.cs_model msg wire /\
    W.parse_record_wire wire == Some (Ty.Application_data,ct,B.length wire))
    (ensures (let w = reader st in let p = packet_at iv w.seq wire ct in match lookup p log with
      | Some e -> L.mem e log /\ e.packet == p /\ decoded msg e.inner
      | None -> (forall e. L.mem e log ==> e.packet <> p) /\ Some? (C.aead_open w.alg key p.nonce p.aad ct))) =
  let w = reader st in let p = packet_at iv w.seq wire ct in
  acceptance st msg wire ct key iv; found p log;
  match lookup p log with | None -> () | Some e ->
    C.lemma_aead_open_seal w.alg key p.nonce p.aad e.inner

let consumed (st:S.connection_state) (bytes wire:B.bytes) (iv:C.aead_nonce{(reader st).static_iv == Some iv})
  (seq:N.sequence{(reader st).seq == seq /\ seq+1 < 18446744073709551616}) :
  Lemma (let d = reader (M.received_application_data_state st bytes wire) in let c = reader (M.received_close_notify_state st wire) in
    d == R.next_seq (reader st) /\ c == d /\ d.static_iv == Some iv /\
    C.tls13_record_nonce iv seq <> C.tls13_record_nonce iv d.seq) =
  if C.tls13_record_nonce iv seq = C.tls13_record_nonce iv (seq+1) then N.injective iv seq (seq+1)
