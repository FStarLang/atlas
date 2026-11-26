module Atlas.KeySchedule.ActivePairRecordTurn

module H = Atlas.KeySchedule.ActiveFinishedInstall
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module I = Atlas.KeySchedule.ClientInput
module Stage = Atlas.KeySchedule.ActiveReceiveStage
module Wait = Atlas.KeySchedule.ActiveWaitingFinished
module D = Atlas.KeySchedule.ActiveDirect
module E = Atlas.KeySchedule.Encoding
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DR = TLS13.Impl.Client.DrainReplay
module Side = TLS13.Impl.Client.HandshakeSideInput
module A = Atlas.KeySchedule.ActiveReceiveCheck

#set-options "--z3rlimit 10"

type result = Rd.decision & (CT.client_status & nat)

let dispatch (m:I.metadata) (seq len:nat) (buf:G.buffer) (sh:nat -> bool) (wire:TLS.Types.bytes)
  (opened:option Rd.opened) : result =
  let gate = I.structurally_ready m seq len in
  let how = Rd.choose (fun _ -> opened) gate m seq buf wire in
  how,Rd.outcome m gate sh how

let turn (#h:H.handle) (#alg:C.aead_alg) (m:I.metadata) (seq len:nat) (buf:G.buffer) (sh:nat -> bool)
  (wire:TLS.Types.bytes) (op:S.operation alg (option Rd.opened)) : T.turn h alg result =
  T.OpenRecord op wire (dispatch m seq len buf sh wire)

let exact (#h:H.handle) (#alg:C.aead_alg) (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (m:I.metadata) (seq len:nat) (buf:G.buffer) (sh:nat -> bool) (wire:TLS.Types.bytes)
  (op:S.operation alg (option Rd.opened)) (go:result -> R.program h) :
  Lemma (let gate = I.structurally_ready m seq len in
    let how = Rd.choose (op key iv) gate m seq buf wire in
    T.advance hash key iv (turn m seq len buf sh wire op) go == go (how,Rd.outcome m gate sh how)) =
  let d = op key iv wire in
  match d with | None | Some _ -> ()

let native (#h:H.handle) (#alg:C.aead_alg) (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (st:CS.connection_state{Side.active st /\ Stage.phase st <> Wait.waiting}) (post:CS.connection_state)
  (limit:nat) (wire:B.bytes{B.length wire <= limit}) (net app:B.bytes) (resp:CT.client_buffer_response)
  (p:G.parser{G.parses 16640 p}) (op:S.operation alg (option Rd.opened){Rd.opens limit st.cs_model.model_record.record_read (op key iv)})
  (go:result -> R.program h) :
  Lemma (requires DR.network st post resp wire net net app app)
    (ensures (let m = I.structural st in let seq = st.cs_model.model_record.record_read.seq in
      let len = B.length st.cs_model.model_handshake.hs_transcript in let buf = G.project st.cs_model in
      let bytes = E.from_bytes wire in let gate = Stage.structural_gate st in
      let how = Rd.choose (op key iv) gate m seq buf bytes in
      T.advance hash key iv (turn m seq len buf (D.hello st) bytes op) go ==
        go (how,(resp.response.status,FStar.SizeT.v resp.consumed_len)) /\
      (exists mid. Rd.advance st gate wire how == Some mid /\ Stage.phase mid <> Wait.waiting /\
        A.asked (A.pending p mid) == None /\ G.drained p (Stage.structural_gate mid) mid == Some post))) =
  Stage.network st post limit wire (op key iv) p resp net net app app;
  exact hash key iv (I.structural st) st.cs_model.model_record.record_read.seq (B.length st.cs_model.model_handshake.hs_transcript)
    (G.project st.cs_model) (D.hello st) (E.from_bytes wire) op go

module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module Clock = Atlas.KeySchedule.ActiveClientClock
module FIFO = Atlas.KeySchedule.ActiveReadSchedule
module CR = Atlas.KeySchedule.ActiveClientReadStep
module Ingress = Atlas.KeySchedule.ActiveClientIngress
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module N = Atlas.KeySchedule.ActiveHandshake
module P = Atlas.KeySchedule.ActiveTraceProjection
module SZ = FStar.SizeT

let scheduled (#h:H.handle) (#alg:C.aead_alg) (m:I.metadata) (seq len:nat) (buf:G.buffer) (sh:nat -> bool)
  (left:nat) (wire:TLS.Types.bytes) (op:S.operation alg (option Rd.opened)) : T.turn h alg (option result) =
  if left = 0 then T.Move None else T.OpenRecord op wire (fun d -> Some (dispatch m seq len buf sh wire d))

let unfold_scheduled (#h:H.handle) (#alg:C.aead_alg) (hash:Hash.hash) (k:C.aead_key alg) (iv:C.aead_nonce)
  (m:I.metadata) (seq len:nat) (buf:G.buffer) (sh:nat -> bool)
  (left:nat) (wire:TLS.Types.bytes) (op:S.operation alg (option Rd.opened)) (go:option result -> R.program h) :
  Lemma (let gate = I.structurally_ready m seq len in let how = Rd.choose (op k iv) gate m seq buf wire in
    T.advance hash k iv (scheduled m seq len buf sh left wire op) go ==
    (if left = 0 then go None else go (Some (how,Rd.outcome m gate sh how)))) =
  if left = 0 then () else match op k iv wire with | None | Some _ -> ()

let endpoint (#h:H.handle) (x:EP.local{EP.reads x /\ x.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    Stage.phase x.conn <> Wait.waiting /\ x.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (ticks:pos{x.pc == EP.Client (Clock.Read ticks)}) (history:TLS13.Crypto.RandomTrace.trace)
  (offered:B.bytes) (cap:nat) (width:nat -> nat) (server_fuel:SZ.t{SZ.v server_fuel > 0}) (net app:B.bytes)
  (hash:Hash.hash) (p:G.parser{G.parses 16640 p}) (go:option result -> R.program h) :
  Lemma (let st = x.conn in let rd = st.cs_model.model_record.record_read in let hs = st.cs_model.model_handshake in
    Some? hs.hs_keys.ks_server_handshake_traffic /\
    (let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
     let k,iv = keys Tr.RecordKey,keys Tr.RecordIV in
     let q = EP.read x history offered cap width server_fuel net app in
     let r = FIFO.receive offered x.physical x.ahead Ingress.capacity ticks width in
     let op = S.open_record rd.alg rd.seq Ingress.capacity in let bytes = E.from_bytes r.buffered in
     let buf = G.project st.cs_model in let m = I.structural st in let len = B.length hs.hs_transcript in
     let code = T.advance hash k iv (scheduled m rd.seq len buf (D.hello st) r.left bytes op) go in
     q.milestones == [] /\
     (if r.left = 0 then code == go None /\ q.local'.conn == st /\ q.outcome == N.Failure else
       let how = Rd.choose (op k iv) (Stage.structural_gate st) m rd.seq buf bytes in
       let reply = Rd.outcome m (Stage.structural_gate st) (D.hello st) how in
       snd reply <= B.length r.buffered /\ q.consumed == r.used /\ q.local'.ahead == B.drop (snd reply) r.buffered /\
       code == go (Some (how,reply))))) =
  let st = x.conn in let rd = st.cs_model.model_record.record_read in
  let q = EP.read x history offered cap width server_fuel net app in
  (match st.cs_model.model_control with | CS.ControlNew | CS.ControlHandshaking _ -> () | _ -> false_elim ());
  S.client_reader st;
  let keys = Tr.native rd.alg (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let k,iv = keys Tr.RecordKey,keys Tr.RecordIV in let op = S.open_record rd.alg rd.seq Ingress.capacity in
  let r = FIFO.receive offered x.physical x.ahead Ingress.capacity ticks width in
  let _,left,a = CR.client_quantum st history offered x.ahead width (SZ.uint_to_t ticks) net app cap in
  CR.receipt st history offered x.ahead width (SZ.uint_to_t ticks) net app cap;
  assert (P.quantum EP.project q == a /\ q.local'.ahead == left);
  unfold_scheduled hash k iv (I.structural st) rd.seq (B.length st.cs_model.model_handshake.hs_transcript)
    (G.project st.cs_model) (D.hello st) r.left (E.from_bytes r.buffered) op go;
  if r.left > 0 then (
    eliminate exists (resp:CT.client_buffer_response). DR.network st a.local' resp r.buffered net net app app /\
      SZ.v resp.consumed_len <= B.length r.buffered /\ a.consumed == r.used /\ left == B.drop (SZ.v resp.consumed_len) r.buffered with (
      if q.milestones <> [] then (
        Atlas.KeySchedule.ActiveClientSession.first_journal st a;
        Atlas.KeySchedule.ActivePairReceiptInput.read_phase st a.local' Ingress.capacity (op k iv) resp r.buffered net net app app);
      Stage.network st a.local' Ingress.capacity r.buffered (op k iv) p resp net net app app))

module State = Atlas.KeySchedule.ActivePairReceiveState
module DrainState = Atlas.KeySchedule.ActivePairDrainState
module DS = TLS13.Impl.Client.Driver.State

let replay (#h:H.handle) (x:EP.local{EP.reads x /\ x.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    Stage.phase x.conn <> Wait.waiting /\ Stage.phase x.conn <> CS.ControlHandshaking CS.HsClientHelloSent /\
    x.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (ticks:pos{x.pc == EP.Client (Clock.Read ticks)}) (history:TLS13.Crypto.RandomTrace.trace)
  (offered:B.bytes) (cap:nat) (width:nat -> nat) (server_fuel:SZ.t{SZ.v server_fuel > 0}) (net app:B.bytes)
  (hash:Hash.hash) (p:G.parser{G.parses 16640 p}) (go:option result -> R.program h) :
  Lemma (let st = x.conn in let rd = st.cs_model.model_record.record_read in let hs = st.cs_model.model_handshake in
    Some? hs.hs_keys.ks_server_handshake_traffic /\
    (let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
     let k,iv = keys Tr.RecordKey,keys Tr.RecordIV in let pre = State.view st in
     let q = EP.read x history offered cap width server_fuel net app in
     let fifo = FIFO.receive offered x.physical x.ahead Ingress.capacity ticks width in
     let op = S.open_record rd.alg rd.seq Ingress.capacity in let bytes = E.from_bytes fifo.buffered in
     let how = Rd.choose (op k iv) (Stage.structural_gate st) pre.meta rd.seq pre.buf bytes in
     let reply = Rd.outcome pre.meta (Stage.structural_gate st) (D.hello st) how in
     let v = if fifo.left = 0 then None else Some (how,reply) in
     T.advance hash k iv (scheduled pre.meta rd.seq (B.length pre.transcript) pre.buf (D.hello st) fifo.left bytes op) go == go v /\
     q.milestones == [] /\ q.consumed == fifo.used /\ q.local'.pc == EP.Client (State.clock (ticks-1) p pre v) /\
     (if fifo.left = 0 then q.local'.ahead == fifo.buffered /\ q.local'.conn == st else
       snd reply <= B.length fifo.buffered /\ q.local'.ahead == B.drop (snd reply) fifo.buffered /\
       State.advanced p pre how (fst reply) q.local'.conn))) =
  let st = x.conn in let rd = st.cs_model.model_record.record_read in let hs = st.cs_model.model_handshake in
  let q = EP.read x history offered cap width server_fuel net app in
  let fifo = FIFO.receive offered x.physical x.ahead Ingress.capacity ticks width in
  endpoint x ticks history offered cap width server_fuel net app hash p go;
  S.client_reader st;
  let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let op = S.open_record rd.alg rd.seq Ingress.capacity (keys Tr.RecordKey) (keys Tr.RecordIV) in
  let pre = State.view st in let how = Rd.choose op (Stage.structural_gate st) pre.meta rd.seq pre.buf (E.from_bytes fifo.buffered) in
  let reply = Rd.outcome pre.meta (Stage.structural_gate st) (D.hello st) how in
  (match st.cs_model.model_control with | CS.ControlNew | CS.ControlHandshaking _ -> () | _ -> false_elim ());
  let pc,left,a = CR.client_quantum st history offered x.ahead width (SZ.uint_to_t ticks) net app cap in
  CR.receipt st history offered x.ahead width (SZ.uint_to_t ticks) net app cap;
  assert (P.quantum EP.project q == a /\ q.local'.ahead == left /\ q.local'.pc == EP.Client pc);
  if fifo.left = 0 then () else (
    eliminate exists (resp:CT.client_buffer_response). DR.network st a.local' resp fifo.buffered net net app app /\
      SZ.v resp.consumed_len <= B.length fifo.buffered /\ a.consumed == fifo.used /\ left == B.drop (SZ.v resp.consumed_len) fifo.buffered /\
      pc == (if resp.response.status = CT.StepOk then Clock.boundary (ticks-1) a.local' else Clock.Stop DS.DriverWorkflowStepFailed) with (
        Stage.network st a.local' Ingress.capacity fifo.buffered op p resp net net app app;
        assert (reply == (resp.response.status,SZ.v resp.consumed_len));
        if fst reply = CT.StepOk then (
          State.network st q.local'.conn Ingress.capacity fifo.buffered op p resp net net app app;
          assert (State.view q.local'.conn == State.finish p pre how);
          DrainState.boundary_exact (ticks-1) q.local'.conn);
        assert (State.advanced p pre how (fst reply) q.local'.conn)))
