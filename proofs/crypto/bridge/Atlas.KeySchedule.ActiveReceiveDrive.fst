module Atlas.KeySchedule.ActiveReceiveDrive

module A = Atlas.KeySchedule.ActiveReceiveCheck
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module I = Atlas.KeySchedule.ClientInput
module Direct = Atlas.KeySchedule.ActiveDirect
module E = Atlas.KeySchedule.Encoding
module Ingress = Atlas.KeySchedule.ActiveClientIngress
module FIFO = Atlas.KeySchedule.ActiveIngress
module Read = Atlas.KeySchedule.ReadReplay
module MAC = Atlas.KeySchedule.ActiveFinished
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module DS = TLS13.Impl.Client.Driver.State
module Side = TLS13.Impl.Client.HandshakeSideInput
module DR = TLS13.Impl.Client.DrainReplay
module CT = TLS13.Impl.Client.Types
module CS = TLS13.Spec.StateMachine
module BS = Common.BufferedStream
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module SZ = FStar.SizeT
module M = TLS13.Messages
module Client = TLS13.Impl.Client
module W = TLS13.Wire.Spec

// Real interpretation only: neither the projected secret nor the receipt is
// an input to the query decision.
let test (hash:Hash.hash) (mac:MAC.mac) (st:CS.connection_state) : GTot (MAC.word -> bool) =
  let hs = st.cs_model.model_handshake in
  let s = match hs.hs_keys.ks_server_handshake_traffic with | None -> B.zeros 32 | Some t -> t.traffic_secret in
  A.verified mac (TLS13.Keys.finished_key s) (Hash.digest hash hs.hs_transcript)

private let law (hash:Hash.hash{Hash.realizes hash}) (mac:MAC.mac{MAC.realizes mac}) (st:CS.connection_state)
  : Lemma (G.agrees st (A.state_gate st (test hash mac st))) =
  match st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic with
  | None -> A.total_agreement st hash mac (B.zeros 32)
  | Some t -> A.total_agreement st hash mac t.traffic_secret

let native (hash:Hash.hash{Hash.realizes hash}) (mac:MAC.mac{MAC.realizes mac})
  (p:G.parser{G.parses 16640 p}) (before after:CS.connection_state)
  (f:Rd.opener{Rd.opens Ingress.capacity before.cs_model.model_record.record_read f})
  (offered:B.bytes) (pending:B.bytes{B.length pending <= Ingress.capacity}) (onw nw oa app:B.bytes)
  (op:BN.completed_drive)
  : Lemma (requires (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      Side.active before /\ BN.completed_drive_correct before after onw nw oa app op /\
      BN.completed_drive_input pending op /\ B.length (BS.received_after pending chunks) <= Ingress.capacity /\
      (exists tail. offered == B.append (BS.received_after B.empty chunks) tail)))
    (ensures (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      let r = FIFO.receive offered (Ghost.reveal op.completed_drive_read_start) pending Ingress.capacity
        (FIFO.widths chunks) (SZ.v (Ghost.reveal op.completed_drive_read_fuel)) in
      let meta = I.structural before in let seq = before.cs_model.model_record.record_read.seq in
      let len = B.length before.cs_model.model_handshake.hs_transcript in
      let how = Rd.choose f (I.structurally_ready meta seq len) meta seq (G.project before.cs_model) r.pending in
      let d = A.receive meta seq len (Direct.hello before) how in
      match op.completed_drive_outcome with
      | BS.DriveExhausted -> r.status == Read.ReadExhausted /\ after == before
      | BS.DriveYield v _ _ _ | BS.DriveReject v _ _ ->
        let input = BN.result_input v in let resp = v.DS.buffered_network_read.DS.network_read_buffer_resp in
        r.status <> Read.ReadExhausted /\ E.to_bytes r.pending == input /\
        A.eval d (test hash mac before) == (resp.response.status,SZ.v resp.consumed_len) /\
        (exists (mid:CS.connection_state) calls quiet result.
          Rd.advance before (A.state_gate before (test hash mac before)) input how == Some mid /\
          DR.receipt calls mid after quiet result /\
          G.drained p (A.state_gate mid (test hash mac mid)) mid == Some after /\
          G.project after.cs_model == G.residual (G.project mid.cs_model) (A.eval (A.pending p mid) (test hash mac mid)) /\
          A.charge d + A.charge (A.pending p mid) + (if calls = 2 then A.charge (A.pending p after) else 0) <= 2)
      | _ -> False)) =
  let chunks = Ghost.reveal op.completed_drive_read_chunks in
  let r = FIFO.receive offered (Ghost.reveal op.completed_drive_read_start) pending Ingress.capacity
    (FIFO.widths chunks) (SZ.v (Ghost.reveal op.completed_drive_read_fuel)) in
  law hash mac before;
  Rd.native Ingress.capacity before after f (A.state_gate before (test hash mac before)) offered pending onw nw oa app op;
  match op.completed_drive_outcome with
  | BS.DriveYield v _ _ _ | BS.DriveReject v _ _ ->
    let input = BN.result_input v in let resp = v.DS.buffered_network_read.DS.network_read_buffer_resp in
    E.bytes_roundtrip r.pending;
    eliminate exists mid. TLS13.Impl.Client.coalesced_execution before mid resp input onw nw oa app /\
      DR.completed mid after with (
      A.native_receive Ingress.capacity before mid f resp input onw nw oa app (test hash mac before);
      law hash mac mid;
      G.completed p mid after (A.state_gate mid (test hash mac mid));
      A.drain_exact p (I.structural mid) mid.cs_model.model_record.record_read.seq
        (B.length mid.cs_model.model_handshake.hs_transcript) (G.project mid.cs_model) (test hash mac mid);
      eliminate exists quiet. DR.completion mid after quiet with (
        eliminate exists calls result. DR.receipt calls mid after quiet result with (
          A.receipt_cost p calls mid after quiet result)))
  | BS.DriveExhausted -> ()
  | _ -> false_elim ()

let accepts_drain (hash:Hash.hash{Hash.realizes hash}) (mac:MAC.mac{MAC.realizes mac})
  (p:G.parser{G.parses 16640 p}) (before after:CS.connection_state)
  : Lemma (requires DR.completed before after /\
      before.cs_model.model_control <> CS.ControlHandshaking CS.HsServerFinishedVerified /\
      after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified)
    (ensures (let d = A.pending p before in let t = before.cs_model.model_handshake.hs_transcript in
      exists tag n. Client.pending_prefix before == Some (M.Finished tag,n) /\
        A.eval d (test hash mac before) == G.Deliver (M.Finished tag) n /\
        A.asked d == Some tag /\ B.length t + 36 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len /\
        after.cs_model.model_handshake.hs_transcript == B.append t (W.serialize_handshake (M.Finished tag)))) =
  let t = before.cs_model.model_handshake.hs_transcript in let meta = I.structural before in
  let seq = before.cs_model.model_record.record_read.seq in let b = G.project before.cs_model in
  let check = test hash mac before in
  Atlas.KeySchedule.ActiveDrain.finished_tail before after;
  law hash mac before;
  assert (DR.accepted before after);
  eliminate exists r. DR.operation before after (Some r) /\ r.CT.status == CT.StepOk with (
    A.native_drain p before after (Some r) check;
    let a = A.eval (A.pending p before) check in
    match a with
    | G.Deliver m n ->
      assert (b.parsed < B.length b.bytes /\ B.length (G.leftover b) <= 16640 /\
        (p (G.leftover b)).prefix == Some (m,n));
      assert (Client.pending_prefix before == Some (m,n));
      (match m with
       | M.Finished tag ->
         A.drained_finished p meta seq (B.length t) b tag n check;
         A.query_lengths p meta seq (B.length t) (Direct.hello before) Rd.Short b
       | _ -> false_elim ())
    | _ -> false_elim ())

let accepts_direct (hash:Hash.hash{Hash.realizes hash}) (mac:MAC.mac{MAC.realizes mac})
  (before mid:CS.connection_state) (input:B.bytes) (count:nat) (pt:M.plaintext) (parsed:option M.tls_message)
  : Lemma (requires before.cs_model.model_control <> CS.ControlHandshaking CS.HsServerFinishedVerified /\
         mid.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
         Rd.advance before (A.state_gate before (test hash mac before)) input (Rd.Direct count pt parsed) == Some mid)
       (ensures (let t = before.cs_model.model_handshake.hs_transcript in
         let d = A.receive (I.structural before) before.cs_model.model_record.record_read.seq (B.length t)
           (Direct.hello before) (Rd.Direct count pt parsed) in
         exists tag. parsed == Some (M.TlsHandshake (M.Finished tag)) /\ A.asked d == Some tag /\
           A.eval d (test hash mac before) == (CT.StepOk,count) /\
           B.length t + 36 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len /\
           mid.cs_model.model_handshake.hs_transcript == B.append t (W.serialize_handshake (M.Finished tag)))) =
  let t = before.cs_model.model_handshake.hs_transcript in
  let meta = I.structural before in let seq = before.cs_model.model_record.record_read.seq in
  let sh = Direct.hello before in let how = Rd.Direct count pt parsed in let check = test hash mac before in
  A.receive_exact meta seq (B.length t) sh how check;
  match parsed with
  | Some (M.TlsHandshake (M.Finished tag)) ->
       A.direct_finished meta seq (B.length t) sh count pt tag check;
       A.query_lengths (G.concrete 16640) meta seq (B.length t) sh how (G.project before.cs_model);
       let hs = before.cs_model.model_handshake in
       (match hs.hs_keys.ks_master_secret,hs.hs_keys.ks_server_handshake_traffic with
        | Some _,Some _ | _,_ -> ())
  | Some (M.TlsHandshake m) -> (match m with | M.Finished _ | M.Certificate _ | M.CertificateVerify _
         | M.EncryptedExtensions _ | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest -> ())
  | Some m -> (match m with | M.TlsHandshake _ | M.TlsChangeCipherSpec | M.TlsAlert _ | _ -> ())
  | None -> ()
