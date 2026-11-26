module Atlas.KeySchedule.ActivePairReceiveState

module CI = Atlas.KeySchedule.ClientInput
module G = Atlas.KeySchedule.ActiveFragment
module Rd = Atlas.KeySchedule.ActiveClientRecord
module Stage = Atlas.KeySchedule.ActiveReceiveStage
module Direct = Atlas.KeySchedule.ActiveDirect
module DS = Atlas.KeySchedule.ActivePairDrainState
module W = TLS13.Wire.Spec
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module B = TLS13.Bytes
module CT = TLS13.Impl.Client.Types
module DR = TLS13.Impl.Client.DrainReplay
module E = Atlas.KeySchedule.Encoding
module C = TLS13.Impl.Client
module LP = LowParse.Spec
module HS = TLS13.Wire.Generated.Handshake

#set-options "--z3rlimit 10"

type evidence = {
  certificate:option TLS13.Wire.Generated.Certificate.certificate;
  signature:option TLS13.Wire.Generated.CertificateVerify.certificateVerify
}
let evidence_of (m:CS.connection_model) : evidence =
  {certificate=m.model_handshake.hs_certificate;signature=m.model_handshake.hs_certificate_verify}

let remember (e:evidence) (msg:M.handshake_msg) = match msg with
  | M.Certificate cert -> {e with certificate=Some cert}
  | M.CertificateVerify cv -> {e with signature=Some cv}
  | _ -> e

type projection = { meta:CI.metadata; transcript:B.bytes; seq:nat; buf:G.buffer; evidence:evidence }
let view (st:CS.connection_state) =
  {meta=CI.structural st;transcript=st.cs_model.model_handshake.hs_transcript;
   seq=st.cs_model.model_record.record_read.seq;buf=G.project st.cs_model;evidence=evidence_of st.cs_model}

let no_hello (_:nat) = false

let post_hello (st:CS.connection_state{st.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloSent})
  (how:Rd.decision) :
  Lemma (Rd.outcome (CI.structural st) (Stage.structural_gate st) (Direct.hello st) how ==
    Rd.outcome (CI.structural st) (Stage.structural_gate st) no_hello how) =
  match how with | Rd.Direct _ _ (Some (M.TlsHandshake m)) ->
    (match m with | M.ServerHello _ | _ -> ())
  | _ -> ()

let message (meta:CI.metadata) (m:M.handshake_msg) =
  match m with
  | M.EncryptedExtensions _ -> {meta with control=CS.ControlHandshaking CS.HsEncryptedExtensionsReceived;extensions_seen=true}
  | M.Certificate _ -> {meta with control=CS.ControlHandshaking CS.HsCertificateReceived;certificate_seen=true;leaf_present=true}
  | M.CertificateVerify _ -> {meta with control=CS.ControlHandshaking CS.HsCertificateVerifyReceived;
      certificate_verify_seen=true;verify_input_present=true}
  | M.Finished _ -> {meta with control=CS.ControlHandshaking CS.HsServerFinishedVerified;finished_seen=true}
  | _ -> meta

let middle (v:projection) (how:Rd.decision) : projection = match how with
  | Rd.Handled _ step buf ->
    let x = {v with buf=buf;seq=v.seq+1} in
    if step.protected_handshake_buffering then x else
    let frag = step.protected_handshake_fragment in
    let n = min step.protected_handshake_consumed (B.length frag) in
    {x with meta=message v.meta step.protected_handshake_message;evidence=remember v.evidence step.protected_handshake_message;
     transcript=B.append v.transcript (B.take n frag)}
  | Rd.Direct _ pt (Some (M.TlsHandshake m)) ->
    {v with meta=message v.meta m;evidence=remember v.evidence m;transcript=B.append v.transcript pt.fragment;seq=v.seq+1}
  | _ -> v

let tail (v:projection) (a:G.attempt) : projection = match a with
  | G.Deliver m _ -> {meta=message v.meta m;evidence=remember v.evidence m;transcript=DS.transcript v.transcript v.buf a;
      seq=DS.sequence v.seq a;buf=G.residual v.buf a}
  | _ -> v

let finish (p:G.parser) (v:projection) (how:Rd.decision) =
  let mid = middle v how in
  tail mid (G.drain p (CI.structurally_ready mid.meta mid.seq (B.length mid.transcript)) mid.buf)

module Clock = Atlas.KeySchedule.ActiveClientClock
module Driver = TLS13.Impl.Client.Driver.State

let clock (remaining:nat) (p:G.parser) (pre:projection) (v:option (Rd.decision & (CT.client_status & nat))) : Clock.cursor =
  match v with | None -> Clock.Stop Driver.DriverWorkflowExhausted
  | Some (how,(status,_)) ->
    if status <> CT.StepOk then Clock.Stop Driver.DriverWorkflowStepFailed else
    let post = finish p pre how in DS.boundary remaining post.meta.control post.buf

let advanced (p:G.parser) (pre:projection) (how:Rd.decision) (status:CT.client_status) (after:CS.connection_state) : prop =
  status == CT.StepOk ==> view after == finish p pre how

private let partial (st:CS.connection_state) (msg:M.handshake_msg) (frag:B.bytes) (n:nat) (post:CS.connection_model) :
  Lemma (requires (M.EncryptedExtensions? msg \/ M.Certificate? msg \/ M.CertificateVerify? msg) /\
    Stage.structural_gate st msg n /\ W.parse_handshake frag == Some (msg,n) /\
    CS.step_model st.cs_model (CS.ConnProtectedHandshake (C.head_step frag msg n)) == Some post)
    (ensures (let fake = {st with cs_model=post} in
      CI.structural fake == message (CI.structural st) msg /\ post.model_record.record_read.seq == st.cs_model.model_record.record_read.seq+1 /\
      evidence_of post == remember (evidence_of st.cs_model) msg /\
      post.model_handshake.hs_transcript == B.append st.cs_model.model_handshake.hs_transcript (B.take (min n (B.length frag)) frag))) =
  (match LP.parse HS.handshake_parser frag with | None -> W.lemma_parse_handshake_none_of_lp_none frag
   | Some (v,len) -> W.lemma_parse_handshake_validated_prefix frag v len;
     (match W.parse_tls_message TLS13.Types.Handshake (FStar.Seq.slice frag 0 len) with
      | Some (M.TlsHandshake m) -> W.lemma_parse_handshake_serialize_round_trip (FStar.Seq.slice frag 0 len) m
      | _ -> false_elim ()));
  match CS.step_handshake_message st.cs_model TLS13.ConnectionLog.Received msg with | None -> false_elim () | Some plain ->
    (match msg with | M.Certificate c -> (match TLS13.Wire.Semantics.certificate_entries c with | [] -> false_elim () | _::_ -> ())
     | M.EncryptedExtensions _ | M.CertificateVerify _ -> () | _ -> false_elim ())

private let head (st mid:CS.connection_state) (f:Rd.opener) (input:B.bytes)
  (pt:M.plaintext) (info:G.syntax) (n:nat) (prot:bool) (parsed:option M.tls_message) :
  Lemma (requires f (E.from_bytes input) == Some (n,prot,pt,info,parsed) /\ info == G.syntax_spec pt.fragment /\
    (let v = view st in let gate = Stage.structural_gate st in let how = Rd.choose f gate v.meta v.seq v.buf (E.from_bytes input) in
     Rd.advance st gate input how == Some mid /\ (match how with | Rd.Handled _ _ buf -> G.project mid.cs_model == buf | _ -> False)))
    (ensures (let v = view st in view mid == middle v (Rd.choose f (Stage.structural_gate st) v.meta v.seq v.buf (E.from_bytes input)))) =
  let v = view st in let gate = Stage.structural_gate st in
  match G.route_info info gate v.meta v.seq v.buf prot pt with
  | G.Direct -> false_elim ()
  | G.Buffer -> assert (mid.cs_model == CS.step_protected_handshake_buffer st.cs_model (C.buffer_step pt.fragment))
  | G.Head msg count ->
    (match info.prefix with | None -> false_elim () | Some (m,_) ->
      (match m with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ -> () | _ -> false_elim ()));
    partial st msg pt.fragment count mid.cs_model

private let direct (st mid:CS.connection_state) (pt:M.plaintext) (parsed:option M.tls_message) (raw:B.bytes) :
  Lemma (requires Stage.phase st <> Atlas.KeySchedule.ActiveWaitingFinished.waiting /\
    st.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloSent /\
    parsed == W.parse_tls_message pt.content_type pt.fragment /\
    Direct.status (CI.structural st) (Stage.structural_gate st) (Direct.hello st) parsed (B.length pt.fragment) == CT.StepOk /\
    mid == Direct.next st CT.StepOk parsed raw)
    (ensures view mid == middle (view st) (Rd.Direct (B.length raw) pt parsed)) =
  match parsed with
  | Some (M.TlsHandshake msg) ->
    (match msg with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ ->
      Atlas.KeySchedule.ActiveClientReadStep.parsed_handshake_type pt msg;
      W.lemma_parse_handshake_serialize_round_trip pt.fragment msg;
      (match msg with | M.Certificate c -> (match TLS13.Wire.Semantics.certificate_entries c with | [] -> false_elim () | _::_ -> ())
       | _ -> ())
     | _ -> false_elim ())
  | Some m -> (match m with | M.TlsChangeCipherSpec -> () | _ -> false_elim ())
  | None -> false_elim ()

let record (st mid:CS.connection_state) (limit:nat) (input:B.bytes{B.length input <= limit})
  (f:Rd.opener{Rd.opens limit st.cs_model.model_record.record_read f}) (resp:CT.client_buffer_response) (onw nw oa app:B.bytes) :
  Lemma (requires TLS13.Impl.Client.HandshakeSideInput.active st /\ Stage.phase st <> Atlas.KeySchedule.ActiveWaitingFinished.waiting /\
    st.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloSent /\ resp.response.status == CT.StepOk /\
    C.coalesced_execution st mid resp input onw nw oa app)
    (ensures (let v = view st in let how = Rd.choose f (Stage.structural_gate st) v.meta v.seq v.buf (E.from_bytes input) in
      view mid == middle v how /\ Stage.phase mid <> Atlas.KeySchedule.ActiveWaitingFinished.waiting)) =
  let v = view st in let wire = E.from_bytes input in let gate = Stage.structural_gate st in
  let how = Rd.choose f gate v.meta v.seq v.buf wire in
  Stage.agrees st; Rd.exact limit st mid f gate resp input onw nw oa app;
  Rd.advances st mid resp input onw nw oa app gate how; Stage.middle st mid input f gate;
  E.bytes_inverse input;
  assert (f wire == Rd.opening st.cs_model.model_record.record_read input);
  match TLS13.Impl.Parser.DecoderWF.buffered_plaintext st.cs_model.model_record.record_read input with
  | None -> false_elim ()
  | Some (n,prot,pt) ->
    let parsed = W.parse_tls_message pt.content_type pt.fragment in
    let info = G.syntax_spec pt.fragment in
    match how with
    | Rd.Handled _ _ _ -> head st mid f input pt info n prot parsed
    | Rd.Direct count plaintext value ->
      assert (count <= B.length input);
      direct st mid plaintext value (B.take count input)
    | _ -> false_elim ()

let drained (p:G.parser{G.parses 16640 p}) (mid after:CS.connection_state) :
  Lemma (requires Stage.phase mid <> Atlas.KeySchedule.ActiveWaitingFinished.waiting /\ DR.completed mid after)
    (ensures (let v = view mid in let a = G.drain p (Stage.structural_gate mid) v.buf in view after == tail v a)) =
  let v = view mid in let gate = Stage.structural_gate mid in let a = G.drain p gate v.buf in
  Stage.agrees mid; G.completed p mid after gate;
  let test (_:Atlas.KeySchedule.ActiveFinished.word) = false in
  let check = Atlas.KeySchedule.ActiveReceiveCheck.state_gate mid test in
  let one (m:M.handshake_msg) (n:nat) : Lemma (check m n == gate m n) =
    match m with | M.Finished _ | _ -> () in
  FStar.Classical.forall_intro_2 one;
  let ext m = FStar.FunctionalExtensionality.extensionality nat (fun _ -> bool) (check m) (gate m) in
  FStar.Classical.forall_intro ext;
  FStar.FunctionalExtensionality.extensionality M.handshake_msg (fun _ -> nat -> bool) check gate;
  DS.exact p mid after test 0;
  Atlas.KeySchedule.ActiveReceiveCheck.drain_exact p v.meta v.seq (B.length v.transcript) v.buf test;
  assert (Atlas.KeySchedule.ActiveReceiveCheck.eval (Atlas.KeySchedule.ActiveReceiveCheck.pending p mid) test == a);
  assert ((view after).transcript == DS.transcript v.transcript v.buf a /\
    (view after).seq == DS.sequence v.seq a /\ (view after).buf == G.residual v.buf a);
  (match a with | G.Deliver msg n ->
    assert (gate msg n);
    assert (CS.step_model mid.cs_model (CS.ConnProtectedHandshake (C.pending_step mid msg n)) == Some after.cs_model);
    (match CS.step_handshake_message mid.cs_model TLS13.ConnectionLog.Received msg with | None -> false_elim () | Some plain ->
      match msg with | M.Certificate c -> (match TLS13.Wire.Semantics.certificate_entries c with | [] -> false_elim () | _::_ -> ())
      | M.CertificateVerify _ -> () | _ -> false_elim ());
    assert ((view after).meta == message v.meta msg /\ evidence_of after.cs_model == remember v.evidence msg)
  | _ -> assert (after == mid));
  match a with | G.Deliver _ _ | _ -> ()

let network (st after:CS.connection_state) (limit:nat) (input:B.bytes{B.length input <= limit})
  (f:Rd.opener{Rd.opens limit st.cs_model.model_record.record_read f}) (p:G.parser{G.parses 16640 p})
  (resp:CT.client_buffer_response) (onw nw oa app:B.bytes) :
  Lemma (requires TLS13.Impl.Client.HandshakeSideInput.active st /\ Stage.phase st <> Atlas.KeySchedule.ActiveWaitingFinished.waiting /\
    Stage.phase st <> CS.ControlHandshaking CS.HsClientHelloSent /\ resp.response.status == CT.StepOk /\
    DR.network st after resp input onw nw oa app)
    (ensures (let v = view st in let how = Rd.choose f (Stage.structural_gate st) v.meta v.seq v.buf (E.from_bytes input) in
      view after == finish p v how)) =
  eliminate exists mid. C.coalesced_execution st mid resp input onw nw oa app /\ DR.completed mid after with (
    record st mid limit input f resp onw nw oa app; drained p mid after)
