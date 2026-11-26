module Atlas.KeySchedule.ActivePairNativeReadScore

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
module H = Atlas.KeySchedule.ActiveFinishedInstall
module G = Atlas.KeySchedule.ActiveFragment
module W = Atlas.KeySchedule.ActiveWaitingFinished
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module I = Atlas.KeySchedule.ActiveClientIngress
module FIFO = Atlas.KeySchedule.ActiveReadSchedule
module CR = Atlas.KeySchedule.ActiveClientReadStep
module CI = Atlas.KeySchedule.ClientInput
module B = TLS13.Bytes
module Cr = TLS13.Crypto.Spec
module CT = TLS13.Impl.Client.Types
module CS = TLS13.Spec.StateMachine
module DR = TLS13.Impl.Client.DrainReplay
module SZ = FStar.SizeT
module Enc = Atlas.KeySchedule.Encoding

#set-options "--z3rlimit 10"

module Read = Atlas.KeySchedule.ActivePairControllerRead

let receipt (#h:H.handle) (#s:Type0)
  (x:E.local{E.reads x /\ x.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    x.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (ticks:pos{x.pc == E.Client (Clock.Read ticks)}) (history:TLS13.Crypto.RandomTrace.trace)
  (offered:B.bytes) (cap:nat) (width:nat -> nat) (server_fuel:SZ.t{SZ.v server_fuel > 0}) (net app:B.bytes)
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (msg:Hash.input{msg == x.conn.cs_model.model_handshake.hs_transcript})
  (p:G.parser{G.parses 16640 p}) (go:W.reply -> Router.program h) (handler:Router.handler h s) (store:s) (seen:list Mac.word) :
  Lemma (requires (E.read x history offered cap width server_fuel net app).milestones <> [])
    (ensures (let cs = x.conn in let rd = cs.cs_model.model_record.record_read in let hs = cs.cs_model.model_handshake in
      Input.recorded (E.read x history offered cap width server_fuel net app).local'.conn msg /\
      cs.cs_model.model_control == W.waiting /\ Some? hs.hs_keys.ks_server_handshake_traffic /\ (not (FStar.List.Tot.mem (hash msg) seen) ==>
      (let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
       let r = FIFO.receive offered x.physical x.ahead I.capacity ticks width in
       let op = Read.scheduled #h (CI.structural cs) msg rd.seq (G.project cs.cs_model) p (S.open_record rd.alg rd.seq I.capacity)
         r.left (Enc.from_bytes r.buffered) in
       Router.run (T.advance hash (keys Tr.RecordKey) (keys Tr.RecordIV) op go) handler store (mac (keys Tr.Finished)) seen == 1.0R)))) =
  let cs = x.conn in let rd = cs.cs_model.model_record.record_read in
  let q = E.read x history offered cap width server_fuel net app in
  let fuel = SZ.uint_to_t ticks in
  let r = FIFO.receive offered x.physical x.ahead I.capacity ticks width in
  (match cs.cs_model.model_control with | CS.ControlNew | CS.ControlHandshaking _ -> () | _ -> false_elim ());
  CR.receipt cs history offered x.ahead width fuel net app cap;
  CJ.first_journal cs (P.quantum E.project q);
  let _,left,a = CR.client_quantum cs history offered x.ahead width fuel net app cap in
  assert (a == P.quantum E.project q);
  assert (r.left > 0);
  S.client_reader cs;
  let keys = Tr.native rd.alg (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let f = S.open_record rd.alg rd.seq I.capacity (keys Tr.RecordKey) (keys Tr.RecordIV) in
  eliminate exists (resp:CT.client_buffer_response). DR.network cs a.local' resp r.buffered net net app app /\
    SZ.v resp.consumed_len <= B.length r.buffered /\ a.consumed == r.used /\ left == B.drop (SZ.v resp.consumed_len) r.buffered with (
    Input.read_phase cs q.local'.conn I.capacity f resp r.buffered net net app app;
    Input.read cs q.local'.conn hash mac p I.capacity f resp r.buffered net net app app;
    if not (FStar.List.Tot.mem (hash msg) seen) then
      Atlas.KeySchedule.ActiveTargetSteps.read cs q.local'.conn hash mac p I.capacity r.buffered resp net net app app (fun v -> v) go handler store seen)

let accepted (#h:H.handle) (#s:Type0) (st:C.state E.local) (raw:Cut.cut E.local)
  (x:E.local{E.reads x /\ x.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    x.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (ticks:pos{x.pc == E.Client (Clock.Read ticks)}) (history:TLS13.Crypto.RandomTrace.trace)
  (offered:B.bytes) (cap:nat) (width:nat -> nat) (server_fuel:SZ.t{SZ.v server_fuel > 0}) (net app:B.bytes)
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (msg:Hash.input{msg == x.conn.cs_model.model_handshake.hs_transcript})
  (p:G.parser{G.parses 16640 p}) (go:W.reply -> Router.program h) (handler:Router.handler h s) (store:s) (seen:list Mac.word) :
  Lemma (requires Hist.selected st raw h hash seen /\ (let q = E.read x history offered cap width server_fuel net app in
    q.local' == raw.after /\ q.milestones <> []))
    (ensures (let cs = x.conn in let rd = cs.cs_model.model_record.record_read in let hs = cs.cs_model.model_handshake in
      cs.cs_model.model_control == W.waiting /\ Some? hs.hs_keys.ks_server_handshake_traffic /\
      (let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
       let r = FIFO.receive offered x.physical x.ahead I.capacity ticks width in
       let op = Read.scheduled #h (CI.structural cs) msg rd.seq (G.project cs.cs_model) p (S.open_record rd.alg rd.seq I.capacity)
         r.left (Enc.from_bytes r.buffered) in
       Router.run (T.advance hash (keys Tr.RecordKey) (keys Tr.RecordIV) op go) handler store (mac (keys Tr.Finished)) seen == 1.0R))) =
  receipt x ticks history offered cap width server_fuel net app hash mac msg p go handler store seen;
  Hist.fresh st raw h hash seen msg
