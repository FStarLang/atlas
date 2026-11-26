module Atlas.KeySchedule.ActiveSiblingRecords

module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module R = TLS13.Record.Spec
module CS = TLS13.Spec.StateMachine
module Canon = TLS13.Spec.StateMachine.Canonical
module W = TLS13.Wire.Spec
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module T = Atlas.KeySchedule.ActiveTrafficFinished
module Reader = Atlas.KeySchedule.ActiveClientRecord
module Writer = Atlas.KeySchedule.ActiveTrafficWriter
module Step = Atlas.KeySchedule.ActiveServerFlightStep
module Write = Atlas.KeySchedule.ActiveFlightWrite
module L = FStar.List.Tot

// A suffix receives the two record siblings, never the handshake traffic
// secret. The same functions must work on every pair of oracle replies.
type operation (a:C.aead_alg) (v:Type0) = C.aead_key a -> C.aead_nonce -> TLS.Types.bytes -> Tot v

private let table (#v:Type0) (a:C.aead_alg) (limit:nat)
  (spec:C.aead_key a -> C.aead_nonce -> B.bytes -> GTot v) (fallback:v)
  : GTot (op:operation a v{forall k iv b. L.length b <= limit ==> op k iv b == spec k iv (E.to_bytes b)}) =
  let tab = F.tabulate3 (C.aead_key_len a) 12 limit (fun kb ib wire ->
    let k = E.to_bytes kb in let iv = E.to_bytes ib in
    if B.length k = C.aead_key_len a && B.length iv = 12 then spec k iv (E.to_bytes wire) else fallback) fallback in
  let op (k:C.aead_key a) (iv:C.aead_nonce) b = tab (E.from_bytes k) (E.from_bytes iv) b in
  let law (k:C.aead_key a) (iv:C.aead_nonce) b : Lemma (L.length b <= limit ==> op k iv b == spec k iv (E.to_bytes b)) =
    E.bytes_inverse k; E.bytes_inverse iv in
  FStar.Classical.forall_intro (fun k -> FStar.Classical.forall_intro (fun iv -> FStar.Classical.forall_intro (law k iv)));
  op

let open_record (a:C.aead_alg) (seq limit:nat)
  : GTot (op:operation a (option Reader.opened){forall k iv. Reader.opens limit (Writer.writer a seq k iv) (op k iv)}) =
  table a limit (fun k iv b -> Reader.opening (Writer.writer a seq k iv) b) None

// Provision once, before an adaptive reader knows which sequence it will
// reach. The out-of-budget branch is total but has no native interpretation.
let readers (a:C.aead_alg) (max_seq limit:nat) :
  GTot (ops:(nat -> operation a (option Reader.opened)){forall seq. seq <= max_seq ==>
    ops seq == open_record a seq limit}) =
  let at (seq:nat{seq < max_seq+1}) = open_record a seq limit in
  let t = FStar.Seq.init_ghost (max_seq+1) at in
  let ops (seq:nat) = FStar.Seq.index t (min seq max_seq) in
  let law (seq:nat) : Lemma (seq <= max_seq ==> ops seq == open_record a seq limit) =
    if seq <= max_seq then FStar.Seq.init_ghost_index_ (max_seq+1) at seq in
  FStar.Classical.forall_intro law;
  ops

module Reach = TLS13.Spec.StateMachine.Reachability
module CSL = TLS13.ConnectionState.Lemmas

let client_reader (st:CS.connection_state)
  : Lemma (requires Reach.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ClientEndpoint /\
    not (CS.ControlFailed? st.cs_model.model_control) /\ st.cs_model.model_record.record_read.epoch == R.Handshake)
    (ensures (let rd = st.cs_model.model_record.record_read in let s = st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic in
      Some? s /\ rd == Writer.writer rd.alg rd.seq (T.native rd.alg (Some?.v s).traffic_secret T.RecordKey)
        (T.native rd.alg (Some?.v s).traffic_secret T.RecordIV))) =
  let rd = st.cs_model.model_record.record_read in
  CSL.lemma_connection_state_consistent_record_keys_consistent_for_config_role st;
  CSL.lemma_handshake_record_direction_material_matches_key_schedule_for_role CS.ClientEndpoint CS.TrafficRead st.cs_model;
  CSL.lemma_connection_state_consistent_first_epoch_handshake_traffic_material_slots_match_expected st;
  let s = (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  FStar.Seq.lemma_eq_elim (Some?.v rd.key) (TLS13.Keys.derive_aead_key rd.alg s);
  FStar.Seq.lemma_eq_elim (Some?.v rd.static_iv) (TLS13.Keys.derive_aead_iv s)

let seal (a:C.aead_alg) (seq:nat) (k:C.aead_key a) (iv:C.aead_nonce) (fragment:B.bytes) =
  let aad = Canon.application_data_record_header (B.length fragment + 17) in
  let pt = W.serialize_plaintext {TLS13.Messages.content_type=TLS13.Types.Handshake;fragment} in
  W.serialize_record TLS13.Types.Application_data (C.aead_seal a k (C.tls13_record_nonce iv seq) aad pt)

let seal_record (a:C.aead_alg) (seq limit:nat)
  : GTot (op:operation a B.bytes{forall k iv b. L.length b <= limit ==> op k iv b == seal a seq k iv (E.to_bytes b)}) =
  table a limit (seal a seq) B.empty

let server_write (p:Write.phase) (st:CS.connection_state{Step.enabled p st}) (fuel:pos) (available cap:nat)
  : Lemma (let w = st.cs_model.model_record.record_write in let s = Step.traffic #p st in
    let frag = W.serialize_handshake (Step.msg p st) in
    let op = seal_record w.alg w.seq 16640 in
    let wire = op (T.native w.alg s T.RecordKey) (T.native w.alg s T.RecordIV) (E.from_bytes frag) in
    wire == Step.wire p st /\ (snd (Step.issue p st fuel available cap)).emitted == B.take (min cap (B.length wire)) wire) =
  let m = Step.msg p st in let frag = W.serialize_handshake m in
  E.bytes_inverse frag;
  Step.handshake_writer p st;
  let w = st.cs_model.model_record.record_write in let s = Step.traffic #p st in
  let k = T.native w.alg s T.RecordKey in let iv = T.native w.alg s T.RecordIV in
  let op = seal_record w.alg w.seq 16640 in
  assert (op k iv (E.from_bytes frag) == seal w.alg w.seq k iv frag);
  W.lemma_serialize_tls_message_handshake m;
  let raw = Step.wire p st in
  assert (raw == Atlas.KeySchedule.ActiveFlightPacket.encode w m)
