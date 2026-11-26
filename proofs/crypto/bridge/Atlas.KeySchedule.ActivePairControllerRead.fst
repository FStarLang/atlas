module Atlas.KeySchedule.ActivePairControllerRead

open FStar.Real
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module H = Atlas.KeySchedule.ActiveFinishedInstall
module W = Atlas.KeySchedule.ActiveWaitingFinished
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Steps = Atlas.KeySchedule.ActiveTargetSteps
module G = Atlas.KeySchedule.ActiveFragment
module I = Atlas.KeySchedule.ActiveClientIngress
module F = Atlas.KeySchedule.ActiveIngress
module Read = Atlas.KeySchedule.ReadReplay
module Rd = Atlas.KeySchedule.ActiveClientRecord
module CI = Atlas.KeySchedule.ClientInput
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Enc = Atlas.KeySchedule.Encoding
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module DS = TLS13.Impl.Client.Driver.State
module BS = Common.BufferedStream
module L = FStar.List.Tot
module Reach = TLS13.Spec.StateMachine.Reachability
module J = Atlas.KeySchedule.ActiveClientReadJournal

#set-options "--z3rlimit 10"

let turn (#h:H.handle) (#alg:C.aead_alg) (t:Hash.input) (m:CI.metadata{m.control == W.waiting})
  (seq:nat) (b:G.buffer) (p:G.parser) (op:S.operation alg (option Rd.opened)) (fifo:Read.result)
  : T.turn h alg W.reply =
  match fifo.status with
  | Read.ReadExhausted -> T.Stop
  | Read.InputReady -> T.Receive t m seq b p op fifo.pending (fun r -> r)

let scheduled (#h:H.handle) (#alg:C.aead_alg) (m:CI.metadata) (msg:Hash.input) (seq:nat) (b:G.buffer)
  (p:G.parser) (open_:S.operation alg (option Rd.opened)) (left:nat) (wire:TLS.Types.bytes) : T.turn h alg W.reply =
  match Atlas.KeySchedule.ActivePairReceiptInput.waiting m with
  | Some m ->
    if left > 0 then T.Receive msg m seq b p open_ wire (fun v -> v) else T.Stop
  | None -> T.Stop

let buffered (#h:H.handle) (#s:Type0) (before:CS.connection_state{before.cs_model.model_control == W.waiting /\
    Reach.connection_state_consistent before /\ before.cs_model.model_config.config_role == CS.ClientEndpoint /\
    before.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (after:CS.connection_state) (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (t:Hash.input{t == before.cs_model.model_handshake.hs_transcript}) (p:G.parser{G.parses 16640 p})
  (offered:B.bytes) (pending:B.bytes{B.length pending <= I.capacity}) (onw nw oa app:B.bytes) (op:BN.completed_drive)
  (go:W.reply -> R.program h) (handler:R.handler h s) (store:s) (seen:list Mac.word) :
  Lemma (requires (let chunks = Ghost.reveal op.completed_drive_read_chunks in
    BN.completed_drive_correct before after onw nw oa app op /\ BN.completed_drive_input pending op /\
    B.length (BS.received_after pending chunks) <= I.capacity /\ (exists tail. offered == B.append (BS.received_after B.empty chunks) tail)))
    (ensures (let rd = before.cs_model.model_record.record_read in let hs = before.cs_model.model_handshake in
      Some? hs.hs_keys.ks_server_handshake_traffic /\
      (let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
       let k,iv,fin = keys Tr.RecordKey,keys Tr.RecordIV,keys Tr.Finished in
       let chunks = Ghost.reveal op.completed_drive_read_chunks in
       let fifo = F.receive offered (Ghost.reveal op.completed_drive_read_start) pending I.capacity (F.widths chunks)
         (FStar.SizeT.v (Ghost.reveal op.completed_drive_read_fuel)) in
       let open_ = S.open_record rd.alg rd.seq I.capacity in let m = CI.structural before in let b = G.project before.cs_model in
       let score = R.run (T.advance hash k iv (turn #h t m rd.seq b p open_ fifo) go) handler store (mac fin) seen in
       (J.new_receipt before after /\ not (L.mem (hash t) seen) ==> score == 1.0R) /\
       (match op.completed_drive_outcome with
       | BS.DriveExhausted -> after == before /\ score == 0.0R
       | BS.DriveYield v _ _ _ | BS.DriveReject v _ _ ->
         let resp = v.DS.buffered_network_read.DS.network_read_buffer_resp in
         let d = W.open_input p m rd.seq (B.length t) b (open_ k iv) fifo.pending in
         let reply = Atlas.KeySchedule.ActiveReceiveCheck.eval d (Atlas.KeySchedule.ActiveReceiveDrive.test hash mac before) in
         let r,_,tag = reply in r == (resp.response.status,FStar.SizeT.v resp.consumed_len) /\
         (Some? tag <==> after.cs_model.model_control == W.accepted) /\
         score == (if Some? tag && not (L.mem (hash t) seen) then 1.0R else R.run (go reply) handler store (mac fin) seen)
       | _ -> False)))) =
  I.exact before after offered pending onw nw oa app op;
  S.client_reader before;
  let chunks = Ghost.reveal op.completed_drive_read_chunks in
  let fifo = F.receive offered (Ghost.reveal op.completed_drive_read_start) pending I.capacity (F.widths chunks)
    (FStar.SizeT.v (Ghost.reveal op.completed_drive_read_fuel)) in
  match op.completed_drive_outcome with
  | BS.DriveExhausted -> ()
  | BS.DriveYield v _ _ _ | BS.DriveReject v _ _ ->
    Enc.bytes_roundtrip fifo.pending;
    (if J.new_receipt before after then
      J.network before after v.DS.buffered_network_read.DS.network_read_buffer_resp (BN.result_input v) onw nw oa app);
    Steps.read before after hash mac p I.capacity (BN.result_input v) v.DS.buffered_network_read.DS.network_read_buffer_resp
      onw nw oa app (fun r -> r) go handler store seen
  | _ -> false_elim ()
