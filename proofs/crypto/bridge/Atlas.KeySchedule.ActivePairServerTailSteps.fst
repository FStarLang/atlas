module Atlas.KeySchedule.ActivePairServerTailSteps

module T = Atlas.KeySchedule.ActivePairServerTail
module V = Atlas.KeySchedule.ActivePairWriterState
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module Src = Atlas.KeySchedule.ActiveAuthBranches
module SF = Atlas.KeySchedule.ActiveServerFinishedWrite
module I = Atlas.KeySchedule.ActiveServerInstallStep
module S = Atlas.KeySchedule.ServerInput
module IO = Atlas.KeySchedule.ActiveReadSchedule
module Rd = Atlas.KeySchedule.RecordRead
module F = Atlas.KeySchedule.Finished
module Enc = Atlas.KeySchedule.Encoding
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module Sch = TLS13.Impl.Server.Schedule

#set-options "--z3rlimit 10"

let position (v:T.cursor) (x:E.local) =
  E.synchronized x /\ v.raw == x.conn.cs_model.model_handshake.hs_transcript /\
  v.input.ahead == x.ahead /\ v.input.physical == x.physical /\
  x.pc == E.Server (if v.phase = T.Read then K.Read v.ticks else K.Tick v.ticks)

#push-options "--z3rlimit 60"
let production (src:Src.source) (ticks:pos) (x:E.local{E.synchronized x /\
    x.pc == E.Server (K.Tick ticks) /\ SF.enabled x.conn /\ x.conn.cs_model.model_config == src.cfg})
  (n cap:nat) :
  Lemma (let q = E.server_finished_write src x n cap in
    let raw = x.conn.cs_model.model_handshake.hs_transcript in
    let saved:T.ingress = {physical=x.physical;ahead=x.ahead} in
    let tag = SF.tag x.conn in
    match V.tail_cursor saved (V.Produced raw tag (if cap < 58 then 0 else ticks-1)) with
    | None -> q.outcome == N.Failure
    | Some v -> q.outcome == N.Running /\ position v q.local' /\ v.phase == T.Install /\
      q.local'.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent) =
  let tag = SF.tag x.conn in
  let q = E.server_finished_write src x n cap in
  let raw = x.conn.cs_model.model_handshake.hs_transcript in
  SF.generates x.conn cap src.cred.identity src.cred.scalar;
  F.wire_realizes tag;
  Enc.bytes_inverse (TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.Finished tag));
  assert (q.local'.conn.cs_model.model_handshake.hs_transcript == T.through raw tag);
  assert (q.local'.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent);
  if cap < 58 then () else if ticks = 1 then () else (
    let saved:T.ingress = {physical=x.physical;ahead=x.ahead} in
    let post:T.cursor = {phase=T.Install;ticks=ticks-1;input=saved;raw=T.through raw tag} in
    assert (V.tail_cursor saved (V.Produced raw tag (ticks-1)) == Some post);
    assert (q.local'.pc == E.Server (K.Tick (ticks-1)));
    assert (position post q.local'))
#pop-options

let probe (v:T.cursor{v.phase == T.Probe}) (x:E.local{position v x /\
    IO.read_phase x.conn /\ not (Sch.local_available x.conn)})
  (rd:Rd.message_decoder) (fin:F.builder) (kc:TLS.Secrets.secret)
  (width:nat -> nat) (fuel:pos) (input:B.bytes) (cap:nat) :
  Lemma (let q = E.server_probe x (B.length input) cap in
    let r = T.drive rd fin kc width fuel v input in
    r.status == q.outcome /\ r.used == q.consumed /\
    (match r.next with | Some next -> next.phase == T.Read /\ position next q.local' | None -> False)) = ()

let install (v:T.cursor{v.phase == T.Install}) (x:E.local{position v x /\ I.enabled x.conn /\
    x.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent})
  (rd:Rd.message_decoder) (fin:F.builder) (kc:TLS.Secrets.secret)
  (width:nat -> nat) (fuel:pos) (input:B.bytes) (cap:nat) :
  Lemma (let q = E.server_install x (B.length input) cap in
    let r = T.drive rd fin kc width fuel v input in let after = q.local'.conn in
    r.status == q.outcome /\ r.used == q.consumed /\
    after.cs_model.model_record.record_read == x.conn.cs_model.model_record.record_read /\
    after.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic ==
      x.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic /\
    (match r.next with | None -> q.outcome == N.Failure
     | Some next -> next.phase == T.Probe /\ position next q.local' /\
       IO.read_phase after /\ not (Sch.local_available after) /\
       Some? after.cs_model.model_handshake.hs_keys.ks_server_application_traffic)) =
  let st = x.conn in
  I.generates st B.empty B.empty;
  let Some ev = Atlas.KeySchedule.ActiveServerInstall.event st in
  assert (ev.install_payload.install_direction == CS.TrafficWrite /\
    ev.install_payload.install_epoch == CS.TrafficApplication);
  let q = E.server_install x (B.length input) cap in
  let after = q.local'.conn in
  assert (after.cs_model.model_control == st.cs_model.model_control);
  assert (Some? after.cs_model.model_handshake.hs_keys.ks_server_application_traffic);
  if v.ticks = 1 then () else (
    let next = {v with T.phase=T.Probe;ticks=v.ticks-1} in
    assert (q.local'.pc == E.Server (K.Tick next.ticks));
    assert (position next q.local'))

module SZ = FStar.SizeT
module ST = TLS13.Impl.Server.Types
module C = TLS13.Crypto.Spec
module A = Atlas.KeySchedule.ActiveServerInput
module RR = Atlas.KeySchedule.ReadReplay
module M = TLS13.Messages
module Flow = TLS13.Impl.Server.Driver.BufferedWorkflow

private let yielded (after:CS.connection_state) (ccs:bool) (ticks left:pos) :
  Lemma (requires after.cs_model.model_control == (if ccs then CS.ControlHandshaking CS.HsServerFinishedSent
    else CS.ControlApplicationData))
    (ensures T.outcome ticks left ST.StepOk ccs == K.boundary (ticks-1) after) =
  if ticks = 1 then () else if ccs then () else ()

let decoded (alg:C.aead_alg) (traffic:C.secret) (st:CS.connection_state{S.reading st alg 0 traffic /\
    ST.server_end_to_end_invariant st /\ S.structural st == T.meta})
  (wire:B.bytes{B.length wire <= A.capacity /\ not (TLS13.Wire.Spec.record_prefix_incomplete wire)})
  (limit:nat{B.length st.cs_model.model_handshake.hs_transcript <= limit})
  (rd:Rd.message_decoder{Rd.message_realizes A.capacity alg 0 rd})
  (fin:F.builder{F.realizes limit fin}) (ticks:pos) (left:pos) :
  Lemma (let status,n,after = IO.dispatch st wire in
    let msg = rd (Enc.from_bytes wire) (Enc.encode traffic) in
    let ccs:bool = match msg with | Some (_,M.TlsChangeCipherSpec) -> true | _ -> false in
    S.dispatch RR.record_more rd fin T.meta 0 (Enc.from_bytes st.cs_model.model_handshake.hs_transcript)
      (Enc.encode traffic) (Enc.from_bytes wire) == (status,n) /\
    n <= B.length wire /\
    T.outcome ticks left status ccs == (if status = ST.StepOk then K.boundary (ticks-1) after
      else K.Stop Flow.HandshakeStepFailed) /\
    (status == ST.StepOk /\ ccs == true ==> after.cs_model == st.cs_model)) =
  let status,n,after = IO.dispatch st wire in
  IO.ready_result st wire B.empty B.empty;
  let resp:ST.server_buffer_response = {consumed_len=SZ.uint_to_t n;
    response={status;network_out_len=0sz;app_out_len=0sz}} in
  RR.record_more_realizes ();
  S.correspondence A.capacity limit alg 0 RR.record_more rd fin traffic st after resp wire;
  Rd.message_correspondence A.capacity alg 0 rd wire traffic;
  if status = ST.StepOk then (
    IO.finished_success st wire;
    match rd (Enc.from_bytes wire) (Enc.encode traffic) with
    | Some (_,M.TlsChangeCipherSpec) -> yielded after true ticks left
    | Some (_,M.TlsHandshake (M.Finished _)) -> yielded after false ticks left
    | _ -> false_elim ())

private let complete_prefix (#o #h #b:B.bytes) (#cap #fuel:nat)
  (fifo:IO.reception o h b cap fuel{IO.consistent fifo /\ fifo.left > 0}) :
  Lemma (not (TLS13.Wire.Spec.record_prefix_incomplete fifo.buffered)) = ()

// The clock and unread bytes a tail read leaves behind, in every outcome.
let landing (rd:Rd.message_decoder) (fin:F.builder) (client:TLS.Secrets.secret) (width:nat -> nat) (fuel:pos)
  (v:T.cursor) (input:B.bytes) : K.cursor & B.bytes =
  let fifo = IO.receive input v.input.physical v.input.ahead A.capacity fuel width in
  if fifo.left = 0 then K.Stop Flow.HandshakeExhausted,fifo.buffered else
  let wire = Enc.from_bytes fifo.buffered in
  let status,count = S.dispatch RR.record_more rd fin T.meta 0 (Enc.from_bytes v.raw) client wire in
  let ccs = match rd wire client with | Some (_,M.TlsChangeCipherSpec) -> true | _ -> false in
  T.outcome v.ticks fifo.left status ccs,B.drop (min count (B.length fifo.buffered)) fifo.buffered

let read (alg:C.aead_alg) (traffic:C.secret) (v:T.cursor{v.phase == T.Read})
  (x:E.local{position v x /\ E.reads x /\ S.reading x.conn alg 0 traffic /\ S.structural x.conn == T.meta})
  (limit:nat{B.length v.raw <= limit}) (rd:Rd.message_decoder{Rd.message_realizes A.capacity alg 0 rd})
  (fin:F.builder{F.realizes limit fin}) (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0})
  (input net app:B.bytes) (cap:nat) (h:TLS13.Crypto.RandomTrace.trace) :
  Lemma (let q = E.read x h input cap width fuel net app in
    let r = T.drive rd fin (Enc.encode traffic) width (SZ.v fuel) v input in
    r.status == q.outcome /\ r.used == q.consumed /\
    (let pc,ahead = landing rd fin (Enc.encode traffic) width (SZ.v fuel) v input in
     q.local'.pc == E.Server pc /\ q.local'.ahead == ahead) /\
    (match r.next with | None -> q.outcome <> N.Running
     | Some next -> next.phase == T.Probe /\ position next q.local' /\
       q.outcome == N.Running /\ q.local'.conn.cs_model == x.conn.cs_model)) =
  let fifo = IO.receive input x.physical x.ahead A.capacity (SZ.v fuel) width in
  let s,pc,pending,used = IO.server_step x.conn input x.ahead fuel v.ticks net app fifo in
  let q = E.read x h input cap width fuel net app in
  assert (q.local'.conn == s.after /\ q.local'.pc == E.Server pc /\ q.local'.ahead == pending /\ q.consumed == used);
  let r = T.drive rd fin (Enc.encode traffic) width (SZ.v fuel) v input in
  if fifo.left > 0 then (
    complete_prefix fifo;
    decoded alg traffic x.conn fifo.buffered limit rd fin v.ticks fifo.left;
    let status,n,after = IO.dispatch x.conn fifo.buffered in
    let ccs = match rd (Enc.from_bytes fifo.buffered) (Enc.encode traffic) with
      | Some (_,M.TlsChangeCipherSpec) -> true | _ -> false in
    assert (pc == T.outcome v.ticks fifo.left status ccs);
    assert (pending == B.drop n fifo.buffered /\ n <= B.length fifo.buffered);
    if status <> ST.StepOk || v.ticks = 1 || not ccs then assert (r.next == None)
    else (
      let next:T.cursor = {phase=T.Probe;ticks=v.ticks-1;raw=v.raw;
        input={physical=fifo.physical;ahead=B.drop n fifo.buffered}} in
      assert (r.next == Some next);
      assert (position next q.local')))
  else (assert (pending == fifo.buffered); assert (r.next == None /\ r.status == N.Failure))

module W = Atlas.KeySchedule.ActivePairWriterSteps
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module KP = Atlas.KeySchedule.ServerKeyInstallation

let aligned (alg:C.aead_alg) (traffic:C.secret) (v:T.cursor) (x:E.local) =
  position v x /\ S.reading x.conn alg 0 traffic /\ ST.server_end_to_end_invariant x.conn /\
  B.length v.raw <= Bounds.limit /\
  (match v.phase with
   | T.Install -> KP.application_pending x.conn /\ x.conn.cs_model.model_handshake.hs_client_finished == None
   | _ -> S.structural x.conn == T.meta /\ not (Sch.local_available x.conn))

let start (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (w:V.writer)
  (x:E.local{W.aligned src alg kc ks w x /\ w.phase == V.Finished /\ V.ready w})
  (n cap:nat) (saved:T.ingress{saved.ahead == x.ahead /\ saved.physical == x.physical}) :
  Lemma (SF.enabled x.conn /\ (let q = E.server_finished_write src x n cap in
    let post = V.Produced w.transcript (SF.tag x.conn) (if cap < 58 then 0 else w.ticks-1) in
    match V.tail_cursor saved post with | None -> q.outcome == N.Failure
    | Some v -> q.outcome == N.Running /\ aligned alg kc v q.local')) =
  W.finished src alg kc ks w x;
  production src w.ticks x n cap;
  let q = E.server_finished_write src x n cap in
  let tag = SF.tag x.conn in
  TLS13.Impl.Server.Send.lemma_serialize_handshake_finished_len tag;
  F.wire_realizes tag;
  Enc.bytes_inverse (TLS13.Wire.Spec.serialize_handshake (M.Finished tag));
  SF.generates x.conn cap src.cred.identity src.cred.scalar;
  assert (KP.application_pending q.local'.conn /\ S.reading q.local'.conn alg 0 kc);
  if cap >= 58 && w.ticks > 1 then (
    let v:T.cursor = {phase=T.Install;ticks=w.ticks-1;raw=T.through w.transcript tag;input=saved} in
    assert (B.length v.raw <= Bounds.limit);
    assert (aligned alg kc v q.local'))

let native (alg:C.aead_alg) (traffic:C.secret) (v:T.cursor) (x:E.local{aligned alg traffic v x})
  (h:TLS13.Crypto.RandomTrace.trace) (input:B.bytes) (cap:nat) (width:nat -> nat)
  (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes) : GTot (N.quantum E.local N.Server (B.length input) cap) =
  match v.phase with
  | T.Install -> E.server_install x (B.length input) cap
  | T.Probe -> E.server_probe x (B.length input) cap
  | T.Read -> E.read x h input cap width fuel net app

private let waiting (alg:C.aead_alg) (traffic:C.secret) (st:CS.connection_state)
  (after:CS.connection_state{after.cs_model == st.cs_model}) :
  Lemma (requires S.reading st alg 0 traffic /\ S.structural st == T.meta)
    (ensures S.reading after alg 0 traffic /\ S.structural after == T.meta /\ not (Sch.local_available after)) = ()

let exact (alg:C.aead_alg) (traffic:C.secret) (v:T.cursor) (x:E.local{aligned alg traffic v x})
  (rd:Rd.message_decoder{Rd.message_realizes A.capacity alg 0 rd}) (fin:F.builder{F.realizes Bounds.limit fin})
  (h:TLS13.Crypto.RandomTrace.trace) (input:B.bytes) (cap:nat) (width:nat -> nat)
  (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes) :
  Lemma (let q = native alg traffic v x h input cap width fuel net app in
    let r = T.drive rd fin (Enc.encode traffic) width (SZ.v fuel) v input in
    q.consumed == r.used /\ q.outcome == r.status /\ q.draws == [] /\ q.attempts == [] /\ q.emitted == B.empty /\
    (match r.next with | None -> q.outcome <> N.Running | Some next -> q.outcome == N.Running /\ aligned alg traffic next q.local')) =
  let n = B.length input in let kc = Enc.encode traffic in
  match v.phase with
  | T.Read ->
    read alg traffic v x Bounds.limit rd fin width fuel input net app cap h;
    let q = E.read x h input cap width fuel net app in
    let r = T.drive rd fin kc width (SZ.v fuel) v input in
    (match r.next with | None -> () | Some next ->
      assert (q.local'.conn.cs_model == x.conn.cs_model);
      assert (next.raw == v.raw);
      waiting alg traffic x.conn q.local'.conn;
      assert (ST.server_end_to_end_invariant q.local'.conn);
      assert (aligned alg traffic next q.local'))
  | T.Probe -> probe v x rd fin kc width (SZ.v fuel) input cap
  | T.Install ->
    install v x rd fin kc width (SZ.v fuel) input cap;
    I.generates x.conn B.empty B.empty;
    KP.frame B.empty B.empty (I.local_step x.conn);
    let q = E.server_install x n cap in
    assert (S.structural q.local'.conn == T.meta /\ S.reading q.local'.conn alg 0 traffic);
    if v.ticks = 1 then () else (
      let next = {v with T.phase=T.Probe;ticks=v.ticks-1} in
      assert (aligned alg traffic next q.local'))

module SN = TLS13.Impl.Server.Network
module FT = Atlas.KeySchedule.FinishedTransition

let accepted (alg:C.aead_alg) (traffic:C.secret) (v:T.cursor{v.phase == T.Read})
  (x:E.local{aligned alg traffic v x})
  (rd:Rd.message_decoder{Rd.message_realizes A.capacity alg 0 rd}) (fin:F.builder{F.realizes Bounds.limit fin})
  (h:TLS13.Crypto.RandomTrace.trace) (input:B.bytes) (cap:nat) (width:nat -> nat)
  (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes) (tag:C.digest32) (count:nat) :
  Lemma (requires (let fifo = IO.receive input x.physical x.ahead A.capacity (SZ.v fuel) width in
    let wire = Enc.from_bytes fifo.buffered in let kc = Enc.encode traffic in fifo.left > 0 /\
    rd wire kc == Some (count,M.TlsHandshake (M.Finished tag)) /\
    S.dispatch RR.record_more rd fin T.meta 0 (Enc.from_bytes v.raw) kc wire == (ST.StepOk,count)))
    (ensures (let q = native alg traffic v x h input cap width fuel net app in
      FT.client_received x.conn q.local'.conn tag /\ q.milestones == [N.VerifiedClientFinished] /\
      q.outcome == (if v.ticks = 1 then N.Failure else N.Success))) =
  let st = x.conn in let fifo = IO.receive input x.physical x.ahead A.capacity (SZ.v fuel) width in
  let wire = fifo.buffered in complete_prefix fifo;
  decoded alg traffic st wire Bounds.limit rd fin v.ticks fifo.left;
  let status,n,after = IO.dispatch st wire in
  let resp:ST.server_buffer_response = {consumed_len=SZ.uint_to_t n;
    response={status;network_out_len=0sz;app_out_len=0sz}} in
  IO.ready_result st wire net app; Rd.message_correspondence A.capacity alg 0 rd wire traffic;
  assert (SN.decoded_input_result st after resp wire /\ n == count /\ status == ST.StepOk);
  reveal_opaque (`%SN.decoded_input_result) SN.decoded_input_result;
  FT.received_client st after (ST.received_message_delta (M.TlsHandshake (M.Finished tag)) (B.take n wire)) tag;
  let s,pc,_,_ = IO.server_step st input x.ahead fuel v.ticks net app fifo in
  let q = native alg traffic v x h input cap width fuel net app in
  assert (s.after == after /\ q.local'.conn == after /\ q.local'.pc == E.Server pc);
  if v.ticks = 1 then () else ()

// A running tail step keeps the negotiated hello fields and the client
// handshake traffic secret of the session.
let hello_kept (a b:CS.connection_state) =
  let ha = a.cs_model.model_handshake in let hb = b.cs_model.model_handshake in
  b.cs_model.model_config.config_role == a.cs_model.model_config.config_role /\
  hb.hs_client_hello == ha.hs_client_hello /\ hb.hs_server_hello == ha.hs_server_hello /\
  hb.hs_server_selection == ha.hs_server_selection /\ hb.hs_keys.ks_shared_secret == ha.hs_keys.ks_shared_secret /\
  hb.hs_keys.ks_client_handshake_traffic == ha.hs_keys.ks_client_handshake_traffic

let framed (alg:C.aead_alg) (traffic:C.secret) (v:T.cursor) (x:E.local{aligned alg traffic v x})
  (rd:Rd.message_decoder{Rd.message_realizes A.capacity alg 0 rd}) (fin:F.builder{F.realizes Bounds.limit fin})
  (h:TLS13.Crypto.RandomTrace.trace) (input:B.bytes) (cap:nat) (width:nat -> nat)
  (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes) :
  Lemma (let q = native alg traffic v x h input cap width fuel net app in
    let r = T.drive rd fin (Enc.encode traffic) width (SZ.v fuel) v input in
    match r.next with | None -> True | Some _ -> hello_kept x.conn q.local'.conn) =
  match v.phase with
  | T.Read -> read alg traffic v x Bounds.limit rd fin width fuel input net app cap h
  | T.Probe -> ()
  | T.Install ->
    install v x rd fin (Enc.encode traffic) width (SZ.v fuel) input cap;
    I.generates x.conn B.empty B.empty
