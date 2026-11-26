module Atlas.KeySchedule.ActivePairReceiptScore

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Cut = Atlas.KeySchedule.ActiveCut
module C = Atlas.KeySchedule.ActiveChronology
module P = Atlas.KeySchedule.ActiveTraceProjection
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Input = Atlas.KeySchedule.ActivePairReceiptInput
module CJ = Atlas.KeySchedule.ActiveClientSession
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module T = Atlas.KeySchedule.ActiveTargetInteraction
module Router = Atlas.KeySchedule.ActiveFinishedRouter
module Clock = Atlas.KeySchedule.ActiveClientClock
module Drain = Atlas.KeySchedule.ActivePairControllerDrain
module V = Atlas.KeySchedule.ActivePairControllerVerify
module G = Atlas.KeySchedule.ActiveFragment
module H = Atlas.KeySchedule.ActiveFinishedInstall
module CI = Atlas.KeySchedule.ClientInput
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module CT = TLS13.Impl.Client.Types
module Reach = TLS13.Spec.StateMachine.Reachability

#set-options "--z3rlimit 10"

let verify (#h:H.handle) (#alg:Cr.aead_alg) (#s:Type0) (st:C.state E.local) (raw:Cut.cut E.local)
  (x:E.local{E.synchronized x /\ Reach.connection_state_consistent x.conn /\
    (match x.pc with | E.Client (Clock.Tick _) -> True | _ -> False)})
  (network:B.bytes{TLS13.Impl.Client.local_action_enabled x.conn (B.length network) 0 CT.LocalVerifyFinished})
  (history:TLS13.Crypto.RandomTrace.trace) (av cap:nat) (hash:Hash.hash{Hash.realizes hash})
  (mac:Mac.mac{Mac.realizes mac}) (msg:Hash.input{msg == x.conn.cs_model.model_handshake.hs_transcript})
  (key:Cr.aead_key alg) (iv:Cr.aead_nonce) (go:bool -> Router.program h) (handler:Router.handler h s) (store:s) (seen:list Mac.word) :
  Lemma (requires Hist.selected st raw h hash seen /\ (let q = E.client_finished x history network av cap in
    q.local' == raw.after /\ q.milestones <> []))
    (ensures (let hs = x.conn.cs_model.model_handshake in let fin = TLS13.Keys.finished_key
      (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
      Router.run (T.advance hash key iv (T.Verify msg (Some?.v hs.hs_server_finished) (fun v -> v)) go)
        handler store (mac fin) seen == 1.0R)) =
  let q = E.client_finished x history network av cap in
  CJ.first_journal x.conn (P.quantum E.project q);
  Input.local_verify x.conn network;
  Hist.fresh st raw h hash seen msg;
  V.exact x network history av cap hash mac msg key iv go handler store seen

let drain (#h:H.handle) (#alg:Cr.aead_alg) (#s:Type0) (st:C.state E.local) (raw:Cut.cut E.local)
  (x:E.local{E.synchronized x /\ Reach.connection_state_consistent x.conn})
  (ticks:pos{x.pc == E.Client (Clock.Drain ticks)}) (history:TLS13.Crypto.RandomTrace.trace) (av cap:nat)
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (p:G.parser{G.parses 16640 p})
  (msg:Hash.input{msg == x.conn.cs_model.model_handshake.hs_transcript}) (go:G.attempt -> Router.program h)
  (handler:Router.handler h s) (store:s) (seen:list Mac.word) (key:Cr.aead_key alg) (iv:Cr.aead_nonce) :
  Lemma (requires Hist.selected st raw h hash seen /\ (let q = E.client_drain x history av cap in
    q.local' == raw.after /\ q.milestones <> []))
    (ensures (let cs = x.conn in let hs = cs.cs_model.model_handshake in Some? hs.hs_keys.ks_server_handshake_traffic /\
      (let fin = TLS13.Keys.finished_key (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
      let op = Drain.turn #h #alg msg (CI.structural cs) cs.cs_model.model_record.record_read.seq (G.project cs.cs_model) p in
      Router.run (T.advance hash key iv op go) handler store (mac fin) seen == 1.0R))) =
  let q = E.client_drain x history av cap in
  CJ.first_journal x.conn (P.quantum E.project q);
  Input.drain x.conn;
  Atlas.KeySchedule.ActiveClientDrain.first x.conn;
  Atlas.KeySchedule.ActiveClientDrain.generates x.conn history ticks;
  Atlas.KeySchedule.ActiveDrain.finished_tail x.conn q.local'.conn;
  Hist.fresh st raw h hash seen msg;
  Drain.accepted x ticks history av cap hash mac p msg go handler store seen key iv

module Read = Atlas.KeySchedule.ActivePairControllerRead
module Wait = Atlas.KeySchedule.ActiveWaitingFinished
module I = Atlas.KeySchedule.ActiveClientIngress
module FIFO = Atlas.KeySchedule.ActiveIngress
module J = Atlas.KeySchedule.ActiveClientReadJournal
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module DS = TLS13.Impl.Client.Driver.State
module BS = Common.BufferedStream
module CS = TLS13.Spec.StateMachine

let read (#h:H.handle) (#s:Type0) (st:C.state E.local) (raw:Cut.cut E.local)
  (before:CS.connection_state{before.cs_model.model_control == Wait.waiting /\ Reach.connection_state_consistent before /\
    before.cs_model.model_config.config_role == CS.ClientEndpoint /\ before.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (msg:Hash.input{msg == before.cs_model.model_handshake.hs_transcript})
  (p:G.parser{G.parses 16640 p}) (offered:B.bytes) (pending:B.bytes{B.length pending <= I.capacity})
  (onw nw oa app:B.bytes) (op:BN.completed_drive) (go:Wait.reply -> Router.program h) (handler:Router.handler h s)
  (store:s) (seen:list Mac.word) :
  Lemma (requires Hist.selected st raw h hash seen /\ J.new_receipt before raw.after.conn /\
    (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      BN.completed_drive_correct before raw.after.conn onw nw oa app op /\ BN.completed_drive_input pending op /\
      B.length (BS.received_after pending chunks) <= I.capacity /\ (exists tail. offered == B.append (BS.received_after B.empty chunks) tail)))
    (ensures (let rd = before.cs_model.model_record.record_read in let hs = before.cs_model.model_handshake in
      Some? hs.hs_keys.ks_server_handshake_traffic /\
      (let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
       let chunks = Ghost.reveal op.completed_drive_read_chunks in
       let fifo = FIFO.receive offered (Ghost.reveal op.completed_drive_read_start) pending I.capacity (FIFO.widths chunks)
         (FStar.SizeT.v (Ghost.reveal op.completed_drive_read_fuel)) in
       let op = Read.turn #h msg (CI.structural before) rd.seq (G.project before.cs_model) p (S.open_record rd.alg rd.seq I.capacity) fifo in
       Router.run (T.advance hash (keys Tr.RecordKey) (keys Tr.RecordIV) op go) handler store (mac (keys Tr.Finished)) seen == 1.0R))) =
  let post = raw.after.conn in let rd = before.cs_model.model_record.record_read in
  Read.buffered before post hash mac msg p offered pending onw nw oa app op go handler store seen;
  match op.completed_drive_outcome with
  | BS.DriveYield v _ _ _ | BS.DriveReject v _ _ ->
    let hs = before.cs_model.model_handshake in let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
    S.client_reader before;
    Input.read before post hash mac p I.capacity (S.open_record rd.alg rd.seq I.capacity (keys Tr.RecordKey) (keys Tr.RecordIV))
      v.DS.buffered_network_read.DS.network_read_buffer_resp (BN.result_input v) onw nw oa app;
    Hist.fresh st raw h hash seen msg
  | _ -> false_elim ()
