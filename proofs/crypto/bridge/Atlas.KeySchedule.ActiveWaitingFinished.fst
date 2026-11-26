module Atlas.KeySchedule.ActiveWaitingFinished

module A = Atlas.KeySchedule.ActiveReceiveCheck
module G = Atlas.KeySchedule.ActiveFragment
module Rd = Atlas.KeySchedule.ActiveClientRecord
module Direct = Atlas.KeySchedule.ActiveDirect
module I = Atlas.KeySchedule.ClientInput
module C = TLS13.Impl.Client
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module M = TLS13.Messages
module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module Mac = Atlas.KeySchedule.ActiveFinished
module W = TLS13.Wire.Spec

let waiting = CS.ControlHandshaking CS.HsCertificateVerifyVerified
let accepted = CS.ControlHandshaking CS.HsServerFinishedVerified
type reply = (CT.client_status & nat) & G.attempt & option Mac.word

private let live (p:G.parser) (meta:I.metadata) (seq len:nat) (b:G.buffer) (r:CT.client_status & nat)
  : A.decision reply =
  A.map (A.drain p meta seq len b) (fun a -> r,a,(match a with | G.Deliver (M.Finished tag) _ -> Some tag | _ -> None))

// At this control point a direct Finished consumes the only possible check.
// Whether it passes or fails, pending bytes can no longer deliver a message.
let decide (p:G.parser) (meta:I.metadata{meta.control == waiting}) (seq len:nat) (b:G.buffer) (how:Rd.decision)
  : A.decision reply =
  let quiet = G.drain p (fun _ _ -> false) b in
  match how with
  | Rd.Short -> live p meta seq len b (CT.NeedMoreInput,0)
  | Rd.Malformed -> A.Done ((CT.DecodeError,0),quiet,None)
  | Rd.Handled n _ buf -> live p meta (seq+1) len buf (CT.StepOk,n)
  | Rd.Direct n _ (Some M.TlsChangeCipherSpec) -> live p meta seq len b (CT.StepOk,n)
  | Rd.Direct n pt parsed ->
    A.map (A.receive meta seq len (fun _ -> false) how) (fun r ->
      r,quiet,(match parsed with | Some (M.TlsHandshake (M.Finished tag)) ->
        if fst r = CT.StepOk then Some tag else None | _ -> None))

let open_input (p:G.parser) (meta:I.metadata{meta.control == waiting}) (seq len:nat)
  (b:G.buffer) (f:Rd.opener) (wire:TLS.Types.bytes) : A.decision reply =
  decide p meta seq len b (Rd.choose f (I.structurally_ready meta seq len) meta seq b wire)

let no_head (f:Rd.opener) (meta:I.metadata{meta.control == waiting}) (seq len:nat)
  (b:G.buffer) (wire:TLS.Types.bytes)
  : Lemma (match Rd.choose f (I.structurally_ready meta seq len) meta seq b wire with
    | Rd.Handled _ step _ -> step.protected_handshake_buffering | _ -> True) =
  match f wire with | None -> () | Some (_,_,_,info,_) ->
    match info.G.prefix with | None -> () | Some (m,_) -> (match m with
      | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _
      | M.HelloRetryRequest | M.ServerHello _ | M.ClientHello _ -> ())

private let inert (p:G.parser) (st:CS.connection_state) (test:Mac.word -> bool)
  : Lemma (requires CS.ControlFailed? st.cs_model.model_control \/ st.cs_model.model_control == accepted)
    (ensures A.eval (A.pending p st) test == G.drain p (fun _ _ -> false) (G.project st.cs_model)) =
  let b = G.project st.cs_model in
  if b.parsed < B.length b.bytes && B.length (G.leftover b) <= 16640 then
    match (p (G.leftover b)).prefix with | None -> () | Some (m,n) ->
      (match m with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _
      | M.HelloRetryRequest | M.ServerHello _ | M.ClientHello _ -> ())

private let live_law (p:G.parser) (meta:I.metadata) (seq len:nat) (b:G.buffer)
  (r:CT.client_status & nat) (test:Mac.word -> bool)
  : Lemma (let a = A.eval (A.drain p meta seq len b) test in
    A.eval (live p meta seq len b r) test == (r,a,(match a with | G.Deliver (M.Finished v) _ -> Some v | _ -> None))) =
  match A.drain p meta seq len b with | A.Check _ _ | A.Done _ -> ()

let valid (before mid:CS.connection_state) (input:B.bytes) (how:Rd.decision)
  (test:Mac.word -> bool) =
  Rd.advance before (A.state_gate before test) input how == Some mid /\
  (match how with | Rd.Handled _ step b -> step.protected_handshake_buffering /\ b == G.project mid.cs_model
   | _ -> True)

let buffered (before:G.buffer) (how:Rd.decision) =
  match how with | Rd.Handled _ _ buf -> buf | _ -> before

let sequence (seq:nat) (how:Rd.decision) : nat =
  match how with | Rd.Handled _ _ _ -> seq+1 | _ -> seq

let through (t:B.bytes) (tag:option Mac.word) =
  match tag with | None -> t | Some v -> B.append t (E.to_bytes (Atlas.KeySchedule.Finished.wire v))

private let through_tag (t:B.bytes) (tag:option Mac.word) :
  Lemma (match tag with | Some v -> through t tag == B.append t (W.serialize_handshake (M.Finished v))
    | None -> through t tag == t) =
  match tag with | Some v -> Atlas.KeySchedule.Finished.wire_realizes v; E.bytes_inverse (W.serialize_handshake (M.Finished v))
  | None -> ()

let still_waiting (before mid:CS.connection_state{mid.cs_model.model_control == waiting})
  (input:B.bytes) (how:Rd.decision) (test:Mac.word -> bool) :
  Lemma (requires before.cs_model.model_control == waiting /\ valid before mid input how test)
    (ensures G.project mid.cs_model == buffered (G.project before.cs_model) how /\
      mid.cs_model.model_handshake.hs_transcript == before.cs_model.model_handshake.hs_transcript /\
      mid.cs_model.model_record.record_read.seq == sequence before.cs_model.model_record.record_read.seq how) =
  match how with
  | Rd.Short | Rd.Malformed -> ()
  | Rd.Handled _ step _ -> assert (mid.cs_model == CS.step_protected_handshake_buffer before.cs_model step)
  | Rd.Direct _ _ parsed ->
    match parsed with
    | Some (M.TlsHandshake m) -> (match m with
      | M.Finished _ | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest
      | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ -> ())
    | Some m -> (match m with | M.TlsAlert _ | M.TlsChangeCipherSpec | M.TlsHandshake _ | _ -> ())
    | None -> ()

let metadata (pre:I.metadata) (phase:CS.connection_control_state) =
  {pre with control=phase;finished_seen=pre.finished_seen || phase = accepted}

let same_cv (before after:CS.connection_state) =
  before.cs_model.model_handshake.hs_certificate == after.cs_model.model_handshake.hs_certificate /\
  before.cs_model.model_handshake.hs_certificate_verify == after.cs_model.model_handshake.hs_certificate_verify

private let progressed (before:CS.connection_state{before.cs_model.model_control == waiting}) (mid:CS.connection_state)
  (input:B.bytes) (how:Rd.decision) (test:Mac.word -> bool) :
  Lemma (requires valid before mid input how test /\
      fst (Rd.outcome (I.structural before) (A.state_gate before test) (Direct.hello before) how) == CT.StepOk)
    (ensures (mid.cs_model.model_control == waiting \/ mid.cs_model.model_control == accepted) /\
      same_cv before mid /\ I.structural mid == metadata (I.structural before) mid.cs_model.model_control /\
      G.project mid.cs_model == buffered (G.project before.cs_model) how /\
      (mid.cs_model.model_control == accepted ==> mid.cs_model.model_record.record_read.seq == 0)) =
  match how with
  | Rd.Handled _ step _ -> assert (mid.cs_model == CS.step_protected_handshake_buffer before.cs_model step)
  | Rd.Short | Rd.Malformed -> ()
  | Rd.Direct _ _ parsed ->
    match parsed with
    | Some (M.TlsHandshake m) -> (match m with
      | M.Finished _ -> (match before.cs_model.model_handshake.hs_keys.ks_master_secret with | Some _ | None -> ())
      | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ -> ())
    | Some m -> (match m with | M.TlsAlert _ | M.TlsChangeCipherSpec | M.TlsHandshake _ | _ -> ())
    | None -> ()

let same (p:G.parser) (before:CS.connection_state{before.cs_model.model_control == waiting}) (mid:CS.connection_state)
  (input:B.bytes) (how:Rd.decision) (test:Mac.word -> bool)
  : Lemma (requires valid before mid input how test)
    (ensures (let t = before.cs_model.model_handshake.hs_transcript in let meta = I.structural before in
      let seq = before.cs_model.model_record.record_read.seq in let b = G.project before.cs_model in
      let r,a,tag = A.eval (decide p meta seq (B.length t) b how) test in
      r == Rd.outcome meta (A.state_gate before test) (Direct.hello before) how /\
      a == A.eval (A.pending p mid) test /\
      (mid.cs_model.model_control == accepted ==> (match how with
        | Rd.Direct _ _ (Some (M.TlsHandshake (M.Finished v))) -> mid.cs_model.model_handshake.hs_server_finished == Some v /\
          mid.cs_model.model_handshake.hs_transcript == B.append t (W.serialize_handshake (M.Finished v))
        | _ -> False)) /\
      tag == (if mid.cs_model.model_control = accepted then mid.cs_model.model_handshake.hs_server_finished
        else match a with | G.Deliver (M.Finished v) _ -> Some v | _ -> None) /\
      (A.charge (A.pending p mid) > 0 ==> mid.cs_model.model_handshake.hs_transcript == t /\
        mid.cs_model.model_handshake.hs_keys == before.cs_model.model_handshake.hs_keys))) =
  let meta = I.structural before in let seq = before.cs_model.model_record.record_read.seq in
  let len = B.length before.cs_model.model_handshake.hs_transcript in let b = G.project before.cs_model in
  let quiet = G.drain p (fun _ _ -> false) b in
  match how with
  | Rd.Short -> live_law p meta seq len b (CT.NeedMoreInput,0) test
  | Rd.Handled n step buf ->
    assert (mid.cs_model == CS.step_protected_handshake_buffer before.cs_model step);
    live_law p meta (seq+1) len buf (CT.StepOk,n) test
  | Rd.Malformed -> inert p mid test
  | Rd.Direct n pt parsed ->
    A.receive_exact meta seq len (fun _ -> false) how test;
    (match parsed with
     | Some M.TlsChangeCipherSpec -> live_law p meta seq len b (CT.StepOk,n) test
     | _ ->
       (match parsed with
        | Some (M.TlsHandshake m) -> (match m with
          | M.Finished _ -> (match before.cs_model.model_handshake.hs_keys.ks_master_secret with | None | Some _ -> ())
          | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.ClientHello _ | M.HelloRetryRequest | M.ServerHello _ -> ())
        | Some m -> (match m with | M.TlsAlert _ | M.TlsChangeCipherSpec | M.TlsHandshake _ | _ -> ())
        | None -> ());
       inert p mid test;
       match A.receive meta seq len (fun _ -> false) how with | A.Check _ _ | A.Done _ -> ())

private let live_tag (p:G.parser) (meta:I.metadata) (seq len:nat) (b:G.buffer)
  (r:CT.client_status & nat) (test:Mac.word -> bool) (tag:Mac.word)
  : Lemma (let d = live p meta seq len b r in let _,_,v = A.eval d test in
      v == Some tag ==> A.asked d == Some tag /\ test tag) =
  live_law p meta seq len b r test;
  match A.eval (A.drain p meta seq len b) test with
  | G.Deliver (M.Finished v) n ->
    A.drained_finished p meta seq len b v n test;
    (match A.drain p meta seq len b with | A.Check _ _ | A.Done _ -> ())
  | _ -> ()

let query (p:G.parser) (meta:I.metadata{meta.control == waiting}) (seq len:nat)
  (b:G.buffer) (how:Rd.decision) (test:Mac.word -> bool) (tag:Mac.word)
  : Lemma (let d = decide p meta seq len b how in let _,_,v = A.eval d test in
      v == Some tag ==> A.asked d == Some tag /\ test tag) =
  match how with
  | Rd.Short -> live_tag p meta seq len b (CT.NeedMoreInput,0) test tag
  | Rd.Handled n _ buf -> live_tag p meta (seq+1) len buf (CT.StepOk,n) test tag
  | Rd.Direct n _ (Some M.TlsChangeCipherSpec) -> live_tag p meta seq len b (CT.StepOk,n) test tag
  | Rd.Direct n pt (Some (M.TlsHandshake (M.Finished v))) ->
    A.direct_finished meta seq len (fun _ -> false) n pt v test;
    (match A.receive meta seq len (fun _ -> false) how with | A.Check _ _ | A.Done _ -> ())
  | Rd.Direct _ _ _ ->
    (match A.receive meta seq len (fun _ -> false) how with | A.Check _ _ | A.Done _ -> ())
  | Rd.Malformed -> ()

private let live_checked (p:G.parser) (meta:I.metadata) (seq len:nat) (b:G.buffer)
  (r:CT.client_status & nat) (test:Mac.word -> bool)
  : Lemma (let d = live p meta seq len b r in let _,_,tag = A.eval d test in
    match A.asked d with | Some v -> test v ==> tag == Some v | None -> True) =
  if b.parsed < B.length b.bytes && B.length (G.leftover b) <= 16640 then
    match (p (G.leftover b)).prefix with | None -> () | Some (m,_) ->
      (match m with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _
      | M.HelloRetryRequest | M.ServerHello _ | M.ClientHello _ -> ())

let checked (p:G.parser) (meta:I.metadata{meta.control == waiting}) (seq len:nat)
  (b:G.buffer) (how:Rd.decision) (test:Mac.word -> bool)
  : Lemma (let d = decide p meta seq len b how in let _,_,tag = A.eval d test in
    match A.asked d with | Some v -> test v ==> tag == Some v | None -> True) =
  match how with
  | Rd.Short -> live_checked p meta seq len b (CT.NeedMoreInput,0) test
  | Rd.Handled n _ buf -> live_checked p meta (seq+1) len buf (CT.StepOk,n) test
  | Rd.Direct n _ (Some M.TlsChangeCipherSpec) -> live_checked p meta seq len b (CT.StepOk,n) test
  | Rd.Direct _ _ (Some (M.TlsHandshake m)) -> (match m with | M.EncryptedExtensions _ | M.Certificate _
    | M.CertificateVerify _ | M.Finished _ | M.HelloRetryRequest | M.ServerHello _ | M.ClientHello _ -> ())
  | _ -> ()

module Drive = Atlas.KeySchedule.ActiveReceiveDrive
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module DR = TLS13.Impl.Client.DrainReplay
module Side = TLS13.Impl.Client.HandshakeSideInput

private let eval_eq (#a:Type0) (d:A.decision a) (f g:Mac.word -> bool)
  : Lemma (requires A.charge d == 0 \/ f == g) (ensures A.eval d f == A.eval d g) =
  match d with | A.Done _ | A.Check _ _ -> ()

private let delivered (p:G.parser{G.parses 16640 p}) (mid after:CS.connection_state)
  (test:Mac.word -> bool) (v:Mac.word) (n:nat)
  : Lemma (requires G.agrees mid (A.state_gate mid test) /\
      A.eval (A.pending p mid) test == G.Deliver (M.Finished v) n /\ DR.completed mid after)
    (ensures after.cs_model.model_control == accepted /\ after.cs_model.model_handshake.hs_server_finished == Some v /\
      same_cv mid after /\ I.structural after == metadata (I.structural mid) accepted /\
      after.cs_model.model_handshake.hs_transcript == B.append mid.cs_model.model_handshake.hs_transcript
        (W.serialize_handshake (M.Finished v))) =
  let hs = mid.cs_model.model_handshake in let b = G.project mid.cs_model in
  A.drain_exact p (I.structural mid) mid.cs_model.model_record.record_read.seq (B.length hs.hs_transcript) b test;
  G.completed p mid after (A.state_gate mid test);
  assert ((p (G.leftover b)).prefix == Some (M.Finished v,n));
  assert (A.state_gate mid test (M.Finished v) n);
  assert (TLS13.Impl.Handle.Handshake.protected_receive_ready mid (M.Finished v) n);
  let ev = CS.ConnProtectedHandshake (C.pending_step mid (M.Finished v) n) in
  assert (CS.step_model mid.cs_model ev == Some after.cs_model);
  match CS.step_handshake_message mid.cs_model TLS13.ConnectionLog.Received (M.Finished v) with
  | None -> false_elim () | Some plain -> Atlas.KeySchedule.ActiveClient.accepts_finished mid.cs_model plain v

private let stays (p:G.parser{G.parses 16640 p}) (mid after:CS.connection_state)
  (test:Mac.word -> bool)
  : Lemma (requires mid.cs_model.model_control == accepted /\ G.agrees mid (A.state_gate mid test) /\ DR.completed mid after)
    (ensures mid == after) =
  G.completed p mid after (A.state_gate mid test);
  let b = G.project mid.cs_model in let hs = mid.cs_model.model_handshake in
  A.drain_exact p (I.structural mid) mid.cs_model.model_record.record_read.seq (B.length hs.hs_transcript) b test;
  inert p mid test;
  match (p (G.leftover b)).prefix with | None | Some _ -> ()

let network (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (p:G.parser{G.parses 16640 p})
  (before:CS.connection_state{before.cs_model.model_control == waiting}) (after:CS.connection_state)
  (limit:nat) (f:Rd.opener{Rd.opens limit before.cs_model.model_record.record_read f})
  (resp:CT.client_buffer_response) (input:B.bytes{B.length input <= limit}) (onw nw oa app:B.bytes)
  : Lemma (requires DR.network before after resp input onw nw oa app)
    (ensures (let meta = I.structural before in let seq = before.cs_model.model_record.record_read.seq in
      let t = before.cs_model.model_handshake.hs_transcript in let b = G.project before.cs_model in
      let d = open_input p meta seq (B.length t) b f (E.from_bytes input) in
      let r,a,tag = A.eval d (Drive.test hash mac before) in
      r == (resp.response.status,FStar.SizeT.v resp.consumed_len) /\
      (fst r == CT.StepOk ==> after.cs_model.model_control == waiting \/ after.cs_model.model_control == accepted) /\
      (fst r == CT.StepOk ==>
        same_cv before after /\ I.structural after == metadata meta after.cs_model.model_control /\
        G.project after.cs_model == G.residual
          (buffered b (Rd.choose f (I.structurally_ready meta seq (B.length t)) meta seq b (E.from_bytes input))) a /\
        after.cs_model.model_handshake.hs_transcript == through t tag /\
        after.cs_model.model_record.record_read.seq == (if Some? tag then 0 else
          sequence seq (Rd.choose f (I.structurally_ready meta seq (B.length t)) meta seq b (E.from_bytes input)))) /\
      (let how = Rd.choose f (I.structurally_ready meta seq (B.length t)) meta seq b (E.from_bytes input) in
       (exists (mid:CS.connection_state). valid before mid input how (Drive.test hash mac before) /\
         DR.completed mid after /\ G.project after.cs_model == G.residual (G.project mid.cs_model) a) /\
       (after.cs_model.model_control == waiting /\ not (G.Deliver? a) ==>
         G.project after.cs_model == buffered b how /\ after.cs_model.model_handshake.hs_transcript == t /\
         after.cs_model.model_record.record_read.seq == sequence seq how)) /\
      (Some? tag <==> after.cs_model.model_control == accepted) /\
      (match tag with | None -> True | Some v ->
        A.asked d == Some v /\ Drive.test hash mac before v /\
        after.cs_model.model_handshake.hs_server_finished == Some v /\
        after.cs_model.model_handshake.hs_transcript == B.append t (W.serialize_handshake (M.Finished v))))) =
  let check = Drive.test hash mac before in let meta = I.structural before in
  let seq = before.cs_model.model_record.record_read.seq in let t = before.cs_model.model_handshake.hs_transcript in
  let b = G.project before.cs_model in let wire = E.from_bytes input in
  let how = Rd.choose f (I.structurally_ready meta seq (B.length t)) meta seq b wire in
  let hs = before.cs_model.model_handshake in
  A.total_agreement before hash mac (match hs.hs_keys.ks_server_handshake_traffic with | Some s -> s.traffic_secret | None -> B.zeros 32);
  eliminate exists mid. C.coalesced_execution before mid resp input onw nw oa app /\ DR.completed mid after with (
    A.native_receive limit before mid f resp input onw nw oa app check;
    Rd.exact limit before mid f (A.state_gate before check) resp input onw nw oa app;
    A.choose_exact f meta seq (B.length t) b wire check;
    no_head f meta seq (B.length t) b wire;
    (match how with | Rd.Handled _ _ _ | Rd.Direct _ _ _ | Rd.Short | Rd.Malformed -> ());
    same p before mid input how check;
    let test' = Drive.test hash mac mid in let hs' = mid.cs_model.model_handshake in
    A.total_agreement mid hash mac (match hs'.hs_keys.ks_server_handshake_traffic with | Some s -> s.traffic_secret | None -> B.zeros 32);
    eval_eq (A.pending p mid) check test';
    G.completed p mid after (A.state_gate mid test');
    A.drain_exact p (I.structural mid) mid.cs_model.model_record.record_read.seq
      (B.length hs'.hs_transcript) (G.project mid.cs_model) test';
    let r,attempt,tag = A.eval (decide p meta seq (B.length t) b how) check in
    through_tag t tag;
    (if fst r = CT.StepOk then (
      progressed before mid input how check;
      if mid.cs_model.model_control = accepted then stays p mid after test'
      else (
        Atlas.KeySchedule.ActivePairDrainState.exact p mid after test' 0;
        match attempt with
        | G.Deliver m n -> (match m with
          | M.Finished v -> Atlas.KeySchedule.Finished.wire_realizes v
          | _ -> assert (A.state_gate mid test' m n); false_elim ())
        | _ -> ())));
    (if after.cs_model.model_control = waiting && not (G.Deliver? attempt) then (
      assert (after == mid);
      still_waiting before mid input how check));
    (match tag with | Some v -> query p meta seq (B.length t) b how check v; Atlas.KeySchedule.Finished.wire_realizes v
     | None -> ());
    if mid.cs_model.model_control = accepted then stays p mid after test'
    else (if after.cs_model.model_control = accepted then Drive.accepts_drain hash mac p mid after;
      match A.eval (A.pending p mid) test' with
      | G.Deliver (M.Finished v) n ->
        A.drained_finished p (I.structural mid) mid.cs_model.model_record.record_read.seq
          (B.length hs'.hs_transcript) (G.project mid.cs_model) v n test';
        assert (A.charge (A.pending p mid) > 0);
        delivered p mid after test' v n
      | _ -> ()))
