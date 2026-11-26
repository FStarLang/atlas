module Atlas.KeySchedule.ActivePairDrainState

module A = Atlas.KeySchedule.ActiveReceiveCheck
module G = Atlas.KeySchedule.ActiveFragment
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module C = TLS13.Impl.Client
module DR = TLS13.Impl.Client.DrainReplay
module CI = Atlas.KeySchedule.ClientInput
module Mac = Atlas.KeySchedule.ActiveFinished
module Clock = Atlas.KeySchedule.ActiveClientClock
module DS = TLS13.Impl.Client.Driver.State
module LP = LowParse.Spec
module HS = TLS13.Wire.Generated.Handshake

#set-options "--z3rlimit 10"

let control (old:CS.connection_control_state) (a:G.attempt) =
  match a with
  | G.Deliver (M.Certificate _) _ -> CS.ControlHandshaking CS.HsCertificateReceived
  | G.Deliver (M.CertificateVerify _) _ -> CS.ControlHandshaking CS.HsCertificateVerifyReceived
  | G.Deliver (M.Finished _) _ -> CS.ControlHandshaking CS.HsServerFinishedVerified
  | _ -> old

let transcript (t:B.bytes) (b:G.buffer) (a:G.attempt) =
  match a with
  | G.Deliver _ n -> let rem = G.leftover b in B.append t (B.take (min n (B.length rem)) rem)
  | _ -> t

let sequence (old:nat) (a:G.attempt) = match a with | G.Deliver (M.Finished _) _ -> 0 | _ -> old

let wins (d:A.decision G.attempt) (test:Mac.word -> bool) (digest:Mac.word) (seen:list Mac.word) : bool =
  match d with | A.Done _ -> false | A.Check tag _ -> test tag && not (FStar.List.Tot.mem digest seen)

let boundary (fuel:nat) (phase:CS.connection_control_state) (b:G.buffer) : Clock.cursor =
  if fuel = 0 then Clock.Stop DS.DriverWorkflowExhausted
  else if CS.ControlApplicationData? phase && B.length b.bytes = 0 && b.parsed = 0 then Clock.Stop DS.DriverWorkflowOk
  else if CS.ControlFailed? phase then Clock.Stop DS.DriverWorkflowStepFailed
  else Clock.Tick fuel

let boundary_exact (fuel:nat) (x:CS.connection_state) :
  Lemma (Clock.boundary fuel x == boundary fuel x.cs_model.model_control (G.project x.cs_model)) = ()

let prefix (rem:B.bytes) (m:M.handshake_msg) (n:nat) :
  Lemma (requires W.parse_handshake rem == Some (m,n) /\ (M.Certificate? m \/ M.CertificateVerify? m \/ M.Finished? m))
    (ensures n <= B.length rem /\ W.serialize_handshake m == B.take (min n (B.length rem)) rem) =
  match LP.parse HS.handshake_parser rem with
  | None -> W.lemma_parse_handshake_none_of_lp_none rem
  | Some (v,len) ->
    W.lemma_parse_handshake_validated_prefix rem v len;
    let raw = FStar.Seq.slice rem 0 len in
    match W.parse_tls_message TLS13.Types.Handshake raw with
    | Some (M.TlsHandshake parsed) -> W.lemma_parse_handshake_serialize_round_trip raw parsed
    | _ -> false_elim ()

let exact (p:G.parser{G.parses 16640 p}) (before after:CS.connection_state) (test:Mac.word -> bool) (fuel:nat) :
  Lemma (requires DR.completed before after /\ G.agrees before (A.state_gate before test))
    (ensures (let st = before.cs_model in let b = G.project st in let t = st.model_handshake.hs_transcript in
      let a = A.eval (A.pending p before) test in let phase = control st.model_control a in
      let buf = G.residual b a in
      after.cs_model.model_control == phase /\ G.project after.cs_model == buf /\
      after.cs_model.model_handshake.hs_transcript == transcript t b a /\
      after.cs_model.model_record.record_read.seq == sequence st.model_record.record_read.seq a /\
      Clock.boundary fuel after == boundary fuel phase buf /\ (not (G.Deliver? a) ==> after == before))) =
  let st = before.cs_model in let seq = st.model_record.record_read.seq in let b = G.project st in
  let t = st.model_handshake.hs_transcript in let gate = A.state_gate before test in
  A.drain_exact p (CI.structural before) seq (B.length t) b test;
  G.completed p before after gate;
  boundary_exact fuel after;
  match G.drain p gate b with
  | G.Deliver m n ->
    let rem = G.leftover b in
    assert (B.length rem <= 16640 /\ (p rem).prefix == Some (m,n) /\ gate m n);
    prefix rem m n;
    let ev = CS.ConnProtectedHandshake (C.pending_step before m n) in
    assert (CS.step_model st ev == Some after.cs_model);
    (match CS.step_handshake_message st TLS13.ConnectionLog.Received m with
     | None -> false_elim ()
     | Some plain ->
       match m with
       | M.Certificate _ | M.CertificateVerify _ -> ()
       | M.Finished _ -> (match st.model_handshake.hs_keys.ks_master_secret with | Some _ | None -> ())
       | _ -> false_elim ())
  | _ -> ()
