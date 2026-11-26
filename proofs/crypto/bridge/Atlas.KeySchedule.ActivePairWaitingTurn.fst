module Atlas.KeySchedule.ActivePairWaitingTurn

module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module G = Atlas.KeySchedule.ActiveFragment
module Rd = Atlas.KeySchedule.ActiveClientRecord
module W = Atlas.KeySchedule.ActiveWaitingFinished
module I = Atlas.KeySchedule.ClientInput
module A = Atlas.KeySchedule.ActiveReceiveCheck
module Rx = Atlas.KeySchedule.ActiveReceiveRouter
module S = Atlas.KeySchedule.ActiveSiblingRecords
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes

#set-options "--z3rlimit 10"

let opened (#h:H.handle) (#alg:C.aead_alg) (m:I.metadata) (seq len:nat) (b:G.buffer)
  (wire:TLS.Types.bytes) (op:S.operation alg (option Rd.opened)) : T.turn h alg Rd.decision =
  T.OpenRecord op wire (fun v -> Rd.choose (fun _ -> v) (I.structurally_ready m seq len) m seq b wire)

private let unpack (#h:H.handle) (#alg:C.aead_alg) (hash:Hash.hash) (k:C.aead_key alg) (iv:C.aead_nonce)
  (m:I.metadata) (seq len:nat) (b:G.buffer) (wire:TLS.Types.bytes) (op:S.operation alg (option Rd.opened))
  (next:Rd.decision -> R.program h) :
  Lemma (T.advance hash k iv (opened m seq len b wire op) next ==
    next (Rd.choose (fun _ -> op k iv wire) (I.structurally_ready m seq len) m seq b wire)) =
  assert (T.advance hash k iv (opened m seq len b wire op) next ==
    next (Rd.choose (fun _ -> op k iv wire) (I.structurally_ready m seq len) m seq b wire)) by (FStar.Tactics.trefl ())

let check (#h:H.handle) (#alg:C.aead_alg) (t:Hash.input) (how:Rd.decision) (d:A.decision W.reply)
  : T.turn h alg (Rd.decision & W.reply) =
  match d with
  | A.Done v -> T.Move (how,v)
  | A.Check tag next -> T.Verify t tag (fun ok -> how,next ok)

let retained (#h:H.handle) (go:(Rd.decision & W.reply) -> R.program h) (how:Rd.decision) (v:W.reply) =
  go (how,v)

private let checked (#h:H.handle) (#alg:C.aead_alg) (hash:Hash.hash) (k:C.aead_key alg) (iv:C.aead_nonce)
  (t:Hash.input) (how:Rd.decision) (d:A.decision W.reply) (go:(Rd.decision & W.reply) -> R.program h) :
  Lemma (T.advance hash k iv (check t how d) go == Rx.issue hash t d (retained go how)) =
  match d with | A.Done _ -> () | A.Check tag next ->
    assert (T.advance hash k iv (check t how (A.Check tag next)) go ==
      Rx.issue hash t (A.Check tag next) (retained go how)) by (FStar.Tactics.trefl ())

let follow (#h:H.handle) (#alg:C.aead_alg) (hash:Hash.hash) (k:C.aead_key alg) (iv:C.aead_nonce)
  (t:Hash.input) (m:I.metadata{m.control == W.waiting}) (seq:nat) (b:G.buffer) (p:G.parser)
  (go:(Rd.decision & W.reply) -> R.program h) (r:Rd.decision) =
  T.advance hash k iv (check t r (W.decide p m seq (B.length t) b r)) go

let exact (#h:H.handle) (#alg:C.aead_alg) (hash:Hash.hash) (k:C.aead_key alg) (iv:C.aead_nonce)
  (t:Hash.input) (m:I.metadata{m.control == W.waiting}) (seq:nat) (b:G.buffer) (p:G.parser)
  (wire:TLS.Types.bytes) (op:S.operation alg (option Rd.opened)) (go:(Rd.decision & W.reply) -> R.program h) :
  Lemma (let len = B.length t in let how = Rd.choose (op k iv) (I.structurally_ready m seq len) m seq b wire in
    T.advance hash k iv (opened m seq len b wire op) (follow hash k iv t m seq b p go) ==
    Rx.issue hash t (W.open_input p m seq len b (op k iv) wire) (retained go how)) =
  let len = B.length t in let how = Rd.choose (op k iv) (I.structurally_ready m seq len) m seq b wire in
  unpack hash k iv m seq len b wire op (follow hash k iv t m seq b p go);
  (match op k iv wire with | None | Some _ -> ());
  assert (Rd.choose (fun _ -> op k iv wire) (I.structurally_ready m seq len) m seq b wire == how);
  assert (W.open_input p m seq len b (op k iv) wire == W.decide p m seq len b how);
  checked hash k iv t how (W.decide p m seq len b how) go

open FStar.Real
module Mac = Atlas.KeySchedule.ActiveFinished
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module E = Atlas.KeySchedule.Encoding
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DR = TLS13.Impl.Client.DrainReplay
module D = Atlas.KeySchedule.ActiveReceiveDrive
module L = FStar.List.Tot
module Reach = TLS13.Spec.StateMachine.Reachability

let corresponds (#h:H.handle) (#s:Type0) (before:CS.connection_state{before.cs_model.model_control == W.waiting /\
    Reach.connection_state_consistent before /\ before.cs_model.model_config.config_role == CS.ClientEndpoint /\
    before.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake}) (after:CS.connection_state)
  (t:Hash.input{t == before.cs_model.model_handshake.hs_transcript})
  (limit:nat) (wire:B.bytes{B.length wire <= limit}) (resp:CT.client_buffer_response)
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (p:G.parser{G.parses 16640 p})
  (go:(Rd.decision & W.reply) -> R.program h) (handler:R.handler h s) (db:s) (seen:list Mac.word) :
  prop = let hs = before.cs_model.model_handshake in
      let rd = before.cs_model.model_record.record_read in let seq = rd.seq in
      Some? hs.hs_keys.ks_server_handshake_traffic /\
      (let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
       let k,iv,fin = keys Tr.RecordKey,keys Tr.RecordIV,keys Tr.Finished in let op = S.open_record rd.alg seq limit in
       let m = I.structural before in let b = G.project before.cs_model in let bytes = E.from_bytes wire in
       let how = Rd.choose (op k iv) (I.structurally_ready m seq (B.length t)) m seq b bytes in
       let reply = A.eval (W.decide p m seq (B.length t) b how) (D.test hash mac before) in
       let r,attempt,tag = reply in
       r == (resp.response.status,FStar.SizeT.v resp.consumed_len) /\
       (Some? tag <==> after.cs_model.model_control == W.accepted) /\
       (fst r == CT.StepOk ==> after.cs_model.model_control == (if Some? tag then W.accepted else W.waiting) /\
         after.cs_model.model_handshake.hs_transcript == W.through t tag /\
         G.project after.cs_model == G.residual (W.buffered b how) attempt /\
         after.cs_model.model_record.record_read.seq == (if Some? tag then 0 else W.sequence seq how)) /\
       (after.cs_model.model_control == W.waiting /\ not (G.Deliver? attempt) ==>
         G.project after.cs_model == W.buffered b how /\ after.cs_model.model_handshake.hs_transcript == t /\
         after.cs_model.model_record.record_read.seq == W.sequence seq how) /\
       R.run (T.advance hash k iv (opened m seq (B.length t) b bytes op) (follow hash k iv t m seq b p go))
         handler db (mac fin) seen == (if Some? tag && not (L.mem (hash t) seen) then 1.0R
         else R.run (go (how,reply)) handler db (mac fin) seen))

let native (#h:H.handle) (#s:Type0) (before:CS.connection_state{before.cs_model.model_control == W.waiting /\
    Reach.connection_state_consistent before /\ before.cs_model.model_config.config_role == CS.ClientEndpoint /\
    before.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake}) (after:CS.connection_state)
  (t:Hash.input{t == before.cs_model.model_handshake.hs_transcript})
  (limit:nat) (wire:B.bytes{B.length wire <= limit}) (resp:CT.client_buffer_response) (onw nw oa app:B.bytes)
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (p:G.parser{G.parses 16640 p})
  (go:(Rd.decision & W.reply) -> R.program h) (handler:R.handler h s) (db:s) (seen:list Mac.word) :
  Lemma (requires DR.network before after resp wire onw nw oa app)
    (ensures corresponds before after t limit wire resp hash mac p go handler db seen) =
  S.client_reader before;
  let hs = before.cs_model.model_handshake in let rd = before.cs_model.model_record.record_read in
  let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let k,iv,fin = keys Tr.RecordKey,keys Tr.RecordIV,keys Tr.Finished in let op = S.open_record rd.alg rd.seq limit in
  let m = I.structural before in let b = G.project before.cs_model in let bytes = E.from_bytes wire in
  let how = Rd.choose (op k iv) (I.structurally_ready m rd.seq (B.length t)) m rd.seq b bytes in
  let d = W.open_input p m rd.seq (B.length t) b (op k iv) bytes in let test = A.verified mac fin (hash t) in
  assert (test == D.test hash mac before);
  exact hash k iv t m rd.seq b p bytes op go;
  W.network hash mac p before after limit (op k iv) resp wire onw nw oa app;
  W.checked p m rd.seq (B.length t) b how test;
  let _,_,tag = A.eval d test in
  (match tag with | Some v -> W.query p m rd.seq (B.length t) b how test v | None -> ());
  Rx.score hash t d (retained go how) handler db mac fin seen;
  match d with | A.Done _ | A.Check _ _ -> ()

module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module Clock = Atlas.KeySchedule.ActiveClientClock
module FIFO = Atlas.KeySchedule.ActiveReadSchedule
module CR = Atlas.KeySchedule.ActiveClientReadStep
module Ingress = Atlas.KeySchedule.ActiveClientIngress
module N = Atlas.KeySchedule.ActiveHandshake
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module SZ = FStar.SizeT
module Commit = Atlas.KeySchedule.ActivePairReadCommit

let decision (m:I.metadata) (seq len:nat) (b:G.buffer) (op:Rd.opener) (wire:TLS.Types.bytes) =
  Rd.choose op (I.structurally_ready m seq len) m seq b wire

let observation (m:I.metadata{m.control == W.waiting}) (seq len:nat) (b:G.buffer) (p:G.parser)
  (how:Rd.decision) (test:Mac.word -> bool) : Commit.opened_reply =
  how,A.eval (W.decide p m seq len b how) test

let recorded (#h:H.handle) (#s:Type0) (before:CS.connection_state{before.cs_model.model_control == W.waiting /\
    Reach.connection_state_consistent before /\ before.cs_model.model_config.config_role == CS.ClientEndpoint /\
    before.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake}) (after:CS.connection_state)
  (t:Hash.input{t == before.cs_model.model_handshake.hs_transcript})
  (limit:nat) (wire:B.bytes{B.length wire <= limit}) (resp:CT.client_buffer_response)
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (p:G.parser{G.parses 16640 p})
  (go:Commit.opened_reply -> R.program h) (handler:R.handler h s) (db:s) (seen:list Mac.word) (ticks:pos) :
  Lemma (requires corresponds before after t limit wire resp hash mac p go handler db seen /\ SZ.v resp.consumed_len <= B.length wire)
    (ensures (let hs = before.cs_model.model_handshake in let rd = before.cs_model.model_record.record_read in
      Some? hs.hs_keys.ks_server_handshake_traffic /\
      (let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
       let k,iv = keys Tr.RecordKey,keys Tr.RecordIV in let m = I.structural before in let b = G.project before.cs_model in
       let op = S.open_record rd.alg rd.seq limit in let bytes = E.from_bytes wire in
       let how = decision m rd.seq (B.length t) b (op k iv) bytes in
       let v = observation m rd.seq (B.length t) b p how (D.test hash mac before) in
       Commit.clock ticks (Some v) == (if resp.response.status = CT.StepOk then Clock.boundary (ticks-1) after
         else Clock.Stop TLS13.Impl.Client.Driver.State.DriverWorkflowStepFailed) /\
       Commit.pending wire (Some v) == B.drop (SZ.v resp.consumed_len) wire /\
       (match Commit.after t rd.seq b how (snd v) with | None -> resp.response.status <> CT.StepOk
        | Some (phase,transcript,seq,buf) -> after.cs_model.model_control == phase /\
          after.cs_model.model_handshake.hs_transcript == transcript /\ after.cs_model.model_record.record_read.seq == seq /\
          G.project after.cs_model == buf)))) =
  let hs = before.cs_model.model_handshake in let rd = before.cs_model.model_record.record_read in
  let keys = Tr.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let k,iv = keys Tr.RecordKey,keys Tr.RecordIV in let m = I.structural before in let b = G.project before.cs_model in
  let how = decision m rd.seq (B.length t) b (S.open_record rd.alg rd.seq limit k iv) (E.from_bytes wire) in
  let v = observation m rd.seq (B.length t) b p how (D.test hash mac before) in
  Commit.clock_exact ticks after how (snd v)

let receipt (#h:H.handle) (#s:Type0) (st:CS.connection_state{st.cs_model.model_control == W.waiting /\
    Reach.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ClientEndpoint /\
    st.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (#n #cap:nat) (q:N.quantum EP.local N.Client n cap) (ticks:pos) (used:nat)
  (t:Hash.input{t == st.cs_model.model_handshake.hs_transcript}) (wire:B.bytes{B.length wire <= Ingress.capacity})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (p:G.parser{G.parses 16640 p})
  (go:Commit.opened_reply -> R.program h) (handler:R.handler h s) (db:s) (seen:list Mac.word)
  (resp:CT.client_buffer_response) : prop =
  let after = q.local'.conn in
  SZ.v resp.consumed_len <= B.length wire /\ q.consumed == used /\ q.local'.ahead == B.drop (SZ.v resp.consumed_len) wire /\
  q.local'.pc == EP.Client (if resp.response.status = CT.StepOk then Clock.boundary (ticks-1) after
    else Clock.Stop TLS13.Impl.Client.Driver.State.DriverWorkflowStepFailed) /\
  corresponds st after t Ingress.capacity wire resp hash mac p go handler db seen

let endpoint (#h:H.handle) (#s:Type0) (x:EP.local{EP.reads x /\ x.conn.cs_model.model_control == W.waiting /\
    x.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    x.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (ticks:pos{x.pc == EP.Client (Clock.Read ticks)}) (history:TLS13.Crypto.RandomTrace.trace)
  (offered:B.bytes) (cap:nat) (width:nat -> nat) (server_fuel:SZ.t{SZ.v server_fuel > 0}) (net app:B.bytes)
  (t:Hash.input{t == x.conn.cs_model.model_handshake.hs_transcript})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (p:G.parser{G.parses 16640 p})
  (go:(Rd.decision & W.reply) -> R.program h) (handler:R.handler h s) (db:s) (seen:list Mac.word) :
  Lemma (let st = x.conn in
    let q = EP.read x history offered cap width server_fuel net app in let after = q.local'.conn in
    let fifo = FIFO.receive offered x.physical x.ahead Ingress.capacity ticks width in
    if fifo.left = 0 then after == st /\ q.milestones == [] /\ q.outcome == N.Failure /\
      q.consumed == fifo.used /\ q.local'.ahead == fifo.buffered else
    exists resp. receipt st q ticks fifo.used t fifo.buffered hash mac p go handler db seen resp) =
  let st = x.conn in let q = EP.read x history offered cap width server_fuel net app in
  let fifo = FIFO.receive offered x.physical x.ahead Ingress.capacity ticks width in
  let pc,left,a = CR.client_quantum st history offered x.ahead width (SZ.uint_to_t ticks) net app cap in
  CR.receipt st history offered x.ahead width (SZ.uint_to_t ticks) net app cap;
  assert (Proj.quantum EP.project q == a /\ q.local'.ahead == left /\ q.local'.pc == EP.Client pc);
  if fifo.left > 0 then (
    eliminate exists (resp:CT.client_buffer_response). DR.network st a.local' resp fifo.buffered net net app app /\
      SZ.v resp.consumed_len <= B.length fifo.buffered /\ a.consumed == fifo.used /\ left == B.drop (SZ.v resp.consumed_len) fifo.buffered /\
      pc == (if resp.response.status = CT.StepOk then Clock.boundary (ticks-1) a.local'
        else Clock.Stop TLS13.Impl.Client.Driver.State.DriverWorkflowStepFailed) with (
      native st a.local' t Ingress.capacity fifo.buffered resp net net app app hash mac p go handler db seen))
