module Atlas.KeySchedule.ActiveOfferRead

module Offer = Atlas.KeySchedule.ActiveOfferHistory
module A = Atlas.KeySchedule.ActiveClientRecord
module Direct = Atlas.KeySchedule.ActiveDirect
module G = Atlas.KeySchedule.ActiveFragment
module Q = Atlas.KeySchedule.ActiveClientReadQuantum
module I = Atlas.KeySchedule.ActiveClientIngress
module In = Atlas.KeySchedule.ClientInput
module Side = TLS13.Impl.Client.HandshakeSideInput
module Client = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module L = FStar.List.Tot

private let snoc (xs:list CS.conn_event) (e:CS.conn_event)
  : Lemma (Offer.history (L.append xs [e]) <==> Offer.history xs /\ Offer.generated e)
    [SMTPat (Offer.history (L.append xs [e]))] = Offer.append xs [e]

private let direct (st:CS.connection_state{Offer.history st.cs_event_log})
  (status:CT.client_status) (msg:option M.tls_message) (raw:B.bytes)
  : Lemma (Offer.history (Direct.next st status msg raw).cs_event_log) =
  match msg with
  | Some (M.TlsHandshake h) -> (match h with
    | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest | M.Finished _ | M.EncryptedExtensions _
    | M.Certificate _ | M.CertificateVerify _ -> ())
  | Some m -> (match Side.status st.cs_model.model_control m,m with
    | CT.StepOk,M.TlsChangeCipherSpec | CT.ConnectionFailed,M.TlsAlert _ | _,_ -> ())
  | None -> ()

let drain (st:CS.connection_state{Offer.history st.cs_event_log}) (p:G.parser) (accept:G.ready)
  : Lemma (match G.drained p accept st with | Some x -> Offer.history x.cs_event_log | None -> True) =
  match G.drain p accept (G.project st.cs_model) with
  | G.Deliver m n ->
    (match CS.step_model st.cs_model (CS.ConnProtectedHandshake (Client.pending_step st m n)) with
     | None | Some _ -> ())
  | _ -> ()

private let received (st:CS.connection_state{Offer.history st.cs_event_log}) (p:G.parser)
  (gate:CS.connection_state -> GTot G.ready) (input:B.bytes) (how:A.decision)
  : Lemma (match A.completed_state p gate st input how with | Some x -> Offer.history x.cs_event_log | None -> True) =
  (match how with
   | A.Handled n step _ -> (match CS.step_model st.cs_model (CS.ConnProtectedHandshake step) with | None | Some _ -> ())
   | A.Direct n _ parsed -> if n <= B.length input then
       direct st (fst (A.outcome (In.structural st) (gate st) (Direct.hello st) how)) parsed (FStar.Seq.slice input 0 n)
   | A.Short | A.Malformed -> ());
  match A.advance st (gate st) input how with | None -> () | Some x -> drain x p (gate x)

// No condition on opened plaintext, transport chunk boundaries or the decoder.
let run (st:CS.connection_state{Offer.history st.cs_event_log}) (history offered:B.bytes)
  (pending:B.bytes{B.length pending <= I.capacity}) (width:nat -> nat) (fuel:pos) (cap:nat) (f:A.opener)
  : Lemma (match Q.run st history offered pending width fuel cap f with
    | Some (_,q) -> Offer.history q.local'.cs_event_log | None -> True) =
  let p = G.concrete 16640 in
  let bytes,out = A.read offered history pending I.capacity width fuel f (G.native_gate st) (In.structural st)
    st.cs_model.model_record.record_read.seq (G.project st.cs_model) in
  (match out with | None -> () | Some how -> received st p G.native_gate (E.to_bytes bytes.pending) how);
  let _,_,state = A.run offered history pending I.capacity width fuel f p G.native_gate st in
  match state with | None -> () | Some x -> (match Q.events st x with | None | Some _ -> ())
