module Atlas.KeySchedule.ActiveReceiveStage

module A = Atlas.KeySchedule.ActiveReceiveCheck
module W = Atlas.KeySchedule.ActiveWaitingFinished
module G = Atlas.KeySchedule.ActiveFragment
module Rd = Atlas.KeySchedule.ActiveClientRecord
module I = Atlas.KeySchedule.ClientInput
module D = Atlas.KeySchedule.ActiveDirect
module M = TLS13.Messages
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module B = TLS13.Bytes
module Client = TLS13.Impl.Client
module DR = TLS13.Impl.Client.DrainReplay
module H = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Drive = Atlas.KeySchedule.ActiveReceiveDrive
module E = Atlas.KeySchedule.Encoding

let phase (st:CS.connection_state) = st.cs_model.model_control

private let direct (st:CS.connection_state{phase st <> W.waiting}) (s:CT.client_status)
  (parsed:option M.tls_message) (raw:B.bytes) :
  Lemma (phase (D.next st s parsed raw) <> W.waiting /\
    (phase st <> W.accepted /\ (match parsed with | Some (M.TlsHandshake (M.Finished _)) -> s == CT.IllegalTransition | _ -> True)
      ==> phase (D.next st s parsed raw) <> W.accepted)) =
  match parsed with
  | Some (M.TlsHandshake m) -> (match m with
    | M.Finished _ -> (match st.cs_model.model_handshake.hs_keys.ks_master_secret with | None | Some _ -> ())
    | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ -> ())
  | Some m -> (match m with | M.TlsChangeCipherSpec | M.TlsAlert _ | _ -> ())
  | None -> ()

private let head (st:CS.connection_state{phase st <> W.waiting}) (m:M.handshake_msg) (frag:B.bytes) (n:nat) :
  Lemma (requires M.EncryptedExtensions? m \/ M.Certificate? m \/ M.CertificateVerify? m)
    (ensures (match CS.step_model st.cs_model (CS.ConnProtectedHandshake (Client.head_step frag m n)) with
      | Some after -> after.model_control <> W.waiting /\ (phase st <> W.accepted ==> after.model_control <> W.accepted) | None -> True)) =
  match m with
  | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ ->
    (match CS.step_handshake_message st.cs_model TLS13.ConnectionLog.Received m with | Some _ | None -> ())
  | _ -> false_elim ()

let middle (st:CS.connection_state{phase st <> W.waiting}) (mid:CS.connection_state)
  (input:B.bytes) (f:Rd.opener) (accept:G.ready)
  : Lemma (let meta = I.structural st in let seq = st.cs_model.model_record.record_read.seq in
    let b = G.project st.cs_model in let wire = E.from_bytes input in
    let how = Rd.choose f accept meta seq b wire in
    Rd.advance st accept input how == Some mid ==> phase mid <> W.waiting /\
      (phase st <> W.accepted /\ (forall tag n. not (accept (M.Finished tag) n)) ==> phase mid <> W.accepted)) =
  let meta = I.structural st in let seq = st.cs_model.model_record.record_read.seq in
  let b = G.project st.cs_model in let wire = E.from_bytes input in
  let how = Rd.choose f accept meta seq b wire in
  if Rd.advance st accept input how = Some mid then (
    (match f wire with | None -> () | Some (_,prot,pt,info,_) ->
      match G.route_info info accept meta seq b prot pt with
      | G.Direct | G.Buffer -> ()
      | G.Head m n ->
        (match info.prefix with | None -> false_elim () | Some (m',_) ->
          (match m' with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ | M.Finished _
            | M.ClientHello _ | M.HelloRetryRequest | M.ServerHello _ -> ()));
        head st m pt.fragment n);
    match how with
    | Rd.Direct n pt parsed -> if n <= B.length input then
        direct st (D.status meta accept (D.hello st) parsed (B.length pt.fragment)) parsed (FStar.Seq.slice input 0 n)
    | Rd.Handled _ step _ -> (match CS.step_model st.cs_model (CS.ConnProtectedHandshake step) with | None | Some _ -> ())
    | Rd.Short | Rd.Malformed -> ())

let no_query (st:CS.connection_state{phase st <> W.waiting}) (p:G.parser) (how:Rd.decision) :
  Lemma (let meta = I.structural st in let seq = st.cs_model.model_record.record_read.seq in
    let len = B.length st.cs_model.model_handshake.hs_transcript in
    A.asked (A.receive meta seq len (D.hello st) how) == None /\ A.asked (A.pending p st) == None) =
  (match how with
   | Rd.Direct _ _ (Some (M.TlsHandshake m)) -> (match m with | M.Finished _ | M.Certificate _ | M.CertificateVerify _
     | M.EncryptedExtensions _ | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest -> ())
   | _ -> ());
  let b = G.project st.cs_model in
  if b.parsed < B.length b.bytes && B.length (G.leftover b) <= 16640 then
    match (p (G.leftover b)).prefix with | None -> () | Some (m,_) ->
      (match m with | M.Finished _ | M.Certificate _ | M.CertificateVerify _ | M.EncryptedExtensions _
        | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest -> ())

let structural_gate (st:CS.connection_state) : GTot G.ready =
  I.structurally_ready (I.structural st) st.cs_model.model_record.record_read.seq
    (B.length st.cs_model.model_handshake.hs_transcript)

let agrees (st:CS.connection_state{phase st <> W.waiting}) : Lemma (G.agrees st (structural_gate st)) =
  let actual = G.native_gate st in
  let one (m:M.handshake_msg) (n:nat) : Lemma (structural_gate st m n <==>
      TLS13.Impl.Handle.Handshake.protected_receive_ready st m n) =
    eliminate forall msg k. actual msg k <==> TLS13.Impl.Handle.Handshake.protected_receive_ready st msg k with m n;
    match m with
    | M.Certificate cert -> (match TLS13.Wire.Semantics.certificate_entries cert with | [] | _::_ -> ())
    | M.Finished _ | M.CertificateVerify _ | M.EncryptedExtensions _ | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest -> () in
  FStar.Classical.forall_intro (fun m -> FStar.Classical.forall_intro (one m))

let network (before:CS.connection_state{phase before <> W.waiting /\ TLS13.Impl.Client.HandshakeSideInput.active before})
  (after:CS.connection_state) (limit:nat) (input:B.bytes{B.length input <= limit})
  (f:Rd.opener{Rd.opens limit before.cs_model.model_record.record_read f})
  (p:G.parser{G.parses 16640 p}) (resp:CT.client_buffer_response) (onw nw oa app:B.bytes)
  : Lemma (requires DR.network before after resp input onw nw oa app)
    (ensures (let meta = I.structural before in let seq = before.cs_model.model_record.record_read.seq in
      let len = B.length before.cs_model.model_handshake.hs_transcript in
      let accept = structural_gate before in let how = Rd.choose f accept meta seq (G.project before.cs_model) (E.from_bytes input) in
      A.asked (A.receive meta seq len (D.hello before) how) == None /\
      Rd.outcome meta accept (D.hello before) how == (resp.response.status,FStar.SizeT.v resp.consumed_len) /\
      (exists (mid:CS.connection_state). Rd.advance before accept input how == Some mid /\ phase mid <> W.waiting /\
        A.asked (A.pending p mid) == None /\ G.drained p (structural_gate mid) mid == Some after))) =
  agrees before;
  let gate = structural_gate before in let meta = I.structural before in let seq = before.cs_model.model_record.record_read.seq in
  let how = Rd.choose f gate meta seq (G.project before.cs_model) (E.from_bytes input) in
  no_query before p how;
  eliminate exists mid. Client.coalesced_execution before mid resp input onw nw oa app /\ DR.completed mid after with (
    Rd.exact limit before mid f gate resp input onw nw oa app;
    Rd.advances before mid resp input onw nw oa app gate how;
    middle before mid input f gate;
    agrees mid; no_query mid p Rd.Short; G.completed p mid after (structural_gate mid))
