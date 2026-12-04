module Atlas.KeySchedule.ActiveProducerRoute

module FC = Atlas.KeySchedule.ActiveFinishedCut
module Ledger = Atlas.KeySchedule.ActiveFinishedLedger
module Producer = Atlas.KeySchedule.ActiveFinishedProducer
module Addr = Atlas.KeySchedule.ActiveReportHandle
module Hello = Atlas.KeySchedule.ActiveHandleNonce
module I = Atlas.KeySchedule.ActiveFinishedInstall
module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module B = TLS13.Bytes
module Mil = Atlas.KeySchedule.ActiveClientMilestone
module Link = TLS13.ConnectionState.ServerHelloSelectionLink
module CP = Atlas.KeySchedule.Checkpoints
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Matched = Atlas.KeySchedule.ActiveMatchedDH
module Reach = Atlas.KeySchedule.Reachable
module L = FStar.List.Tot

let readable (hs:CS.handshake_state) (h:I.handle) =
  match hs.hs_client_hello,hs.hs_server_hello with
  | Some ch,Some sh -> Hello.hellos h == Some (ch,sh)
  | _ -> False

let server_hellos (st:CS.connection_state) (h:I.handle)
  : Lemma (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    Addr.address st.cs_model.model_handshake == Some h)
    (ensures readable st.cs_model.model_handshake h) =
  let hs = st.cs_model.model_handshake in
  Atlas.KeySchedule.ActiveServerOffer.reachable st;
  Link.lemma_consistent_server_hello_selection_link st;
  let ch = Some?.v hs.hs_client_hello in let sh = Some?.v hs.hs_server_hello in
  W.lemma_serverHello_representable sh;
  assert (Some? (CS.server_hello_kex sh));
  CP.representable_server sh;
  Hello.recover hs ch sh h

// Only the forward implication is needed: a routed Produce used the target
// MAC key. A different handle with the same derived value cannot spoil it.
let key (client:CS.connection_state) (h:I.handle) (e:Ledger.entry) (p:Producer.producer{Producer.origin e p})
  : Lemma (requires (let hs = client.cs_model.model_handshake in
    R.connection_state_consistent client /\ client.cs_model.model_config.config_role == CS.ClientEndpoint /\
    client.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
    Some? hs.hs_keys.ks_server_handshake_traffic /\ Addr.address hs == Some h /\ readable hs h /\
    Addr.address p.action.before.cs_model.model_handshake == Some h))
    (ensures e.key == K.finished_key (Some?.v client.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret) =
  let server = p.action.before in let hs = client.cs_model.model_handshake in let ss = server.cs_model.model_handshake in
  Producer.checkpoint e p; server_hellos server h;
  assert (Producer.same_hellos hs ss);
  let sh = Some?.v hs.hs_server_hello in
  let peer = Some?.v (Mil.server_share sh) in
  Producer.bases client e p peer;
  let _,_,shared = Matched.accepted_snapshot client (Some?.v hs.hs_client_hello) sh peer in
  let hello = Some?.v (Corr.transcript_checkpoint_bytes Id.TH_SH hs) in
  assert (Corr.transcript_checkpoint_bytes Id.TH_SH ss == Some hello);
  let s = Some?.v ss.hs_keys.ks_server_handshake_traffic in
  Reach.server_handshake_material client shared hello (Some?.v hs.hs_keys.ks_server_handshake_traffic);
  Reach.server_handshake_material server shared hello s;
  match Atlas.KeySchedule.ActiveServerJournal.receipt_of p.source.cred p.source.signer p.action with
  | Some (Atlas.KeySchedule.ActiveServerJournal.Production _ _) -> ()
  | _ -> false_elim ()

module Cut = Atlas.KeySchedule.ActiveCut
module N = Atlas.KeySchedule.ActiveHandshake
module Gate = TLS13.Impl.ConnectionState.Queries
module HT = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module Src = Atlas.KeySchedule.ActiveAuthBranches
module J = Atlas.KeySchedule.ActiveServerJournal

let is_finished (ev:CS.conn_event) = match ev with
  | CS.ConnNetworkEvent {message_direction=TLS13.ConnectionLog.Sent;message_value=M.TlsHandshake (M.Finished _)} -> true
  | _ -> false

let produced (x y:CS.connection_state) = Gate.server_finished_gate x /\
  L.length y.cs_event_log == L.length x.cs_event_log + 1 /\ is_finished (L.last y.cs_event_log)

private let rec last (#a:Type0) (xs:list a) (v:a) : Lemma (L.last (L.append xs [v]) == v) (decreases xs) =
  match xs with | [] -> () | _::tl -> last tl v; FStar.List.Tot.Properties.append_length tl [v]

let sent (target:I.handle) (t:FC.tick) : GTot (option C.digest32) =
  match t with | Cut.Quiet _ -> None | Cut.Ran _ c _ _ _ q ->
    if c.side = N.Server && Addr.address c.local.cs_model.model_handshake = Some target &&
      produced c.local q.local' then Some (C.sha256 c.local.cs_model.model_handshake.hs_transcript)
    else None

let local_produced (src:Src.source) (s:LT.step{LT.valid src.cred.identity src.cred.scalar s})
  : Lemma (produced s.before s.after <==> s.kind == ST.LocalSendServerFinished) =
  if s.kind = ST.LocalSendServerFinished then (
    let Some (J.Production t fin) = J.receipt_of src.cred src.signer s in
    eliminate exists d. d.CS.delta_event == CS.ConnNetworkEvent {TLS13.ConnectionLog.message_direction=TLS13.ConnectionLog.Sent;
      message_value=M.TlsHandshake (M.Finished fin)} /\ CS.legal_connection_delta s.before d s.after with (
        assert (Gate.server_finished_gate s.before);
        FStar.List.Tot.Properties.append_length s.before.cs_event_log [d.delta_event];
        last s.before.cs_event_log d.delta_event))
  else if produced s.before s.after then (
    if s.response.status = ST.StepOk then
      eliminate exists ev sent recv. ST.legal_local_response s.before s.after s.response s.kind B.empty
        ev sent recv s.network s.application with (
        last s.before.cs_event_log ev;
        match ev with | CS.ConnLocalEvent e -> (match e with | CS.LocalFail _ -> () | _ -> ())
        | CS.ConnNetworkEvent m -> (match m.message_value with | M.TlsHandshake (M.Finished _) -> () | _ -> ())
        | CS.ConnProtectedHandshake _ -> ())
    else (
      let ev = CS.ConnLocalEvent (CS.LocalFail TLS13.Impl.ConnectionState.Model.tls_unexpected_message_error) in
      assert (s.after.cs_event_log == L.append s.before.cs_event_log [ev]);
      last s.before.cs_event_log ev))

let routed_tick (h:I.handle) (t:FC.tick) (src:Src.source) (s:HT.step{FC.witnesses t src s}) :
  Lemma (match sent h t with | None -> True | Some d ->
    exists (e:Ledger.entry) (p:Producer.producer). L.memP e (Ledger.quantum src.cred src.signer s) /\
      Producer.origin e p /\ Addr.address p.action.before.cs_model.model_handshake == Some h /\
      C.sha256 e.transcript == d) =
  match t with | Cut.Quiet _ -> false_elim () | Cut.Ran _ c _ _ _ q ->
    if Some? (sent h t) then
      match s.action with | HT.Local _ [a] ->
        local_produced src a;
        let Some e = Ledger.entry_of src.cred src.signer a in
        let p:Producer.producer = {tick=t;source=src;step=s;action=a} in
        assert (Producer.origin e p);
        introduce exists (v:Ledger.entry) (u:Producer.producer). L.memP v (Ledger.quantum src.cred src.signer s) /\
          Producer.origin v u /\ Addr.address u.action.before.cs_model.model_handshake == Some h /\
          C.sha256 v.transcript == Some?.v (sent h t) with e p and ()
      | _ -> false_elim ()

let rec seen (h:I.handle) (ts:list FC.tick) : GTot (ds:list C.digest32{L.length ds <= L.length ts}) =
  match ts with | [] -> [] | t::past ->
    match sent h t with | None -> seen h past | Some d -> d::seen h past

let rec seen_append (h:I.handle) (later older:list FC.tick)
  : Lemma (seen h (L.append later older) == L.append (seen h later) (seen h older)) (decreases later) =
  match later with | [] -> () | t::rest -> seen_append h rest older; match sent h t with | None | Some _ -> ()

private let rec prior (h:I.handle) (ts:list FC.tick) (xs:list Ledger.entry{FC.exact ts xs})
  (d:C.digest32{L.mem d (seen h ts)})
  : Lemma (exists (e:Ledger.entry) (p:Producer.producer). L.memP e xs /\ Producer.origin e p /\
    Addr.address p.action.before.cs_model.model_handshake == Some h /\ C.sha256 e.transcript == d)
    (decreases ts) =
  match ts with | [] -> false_elim () | t::past ->
    match t with | Cut.Quiet _ -> prior h past xs d | Cut.Ran _ c _ _ _ _ ->
  match c.side with | N.Client -> prior h past xs d | N.Server ->
    if FStar.IndefiniteDescription.strong_excluded_middle (Atlas.KeySchedule.ActiveSessionFlight.idle t /\ FC.exact past xs) then prior h past xs d else
    eliminate exists (src:Src.source) (s:HT.step) older.
      HT.valid src.cred.identity src.cred.scalar s /\ FC.witnesses t src s /\ FC.exact past older /\
      xs == L.append older (Ledger.quantum src.cred src.signer s) with (
      let now = Ledger.quantum src.cred src.signer s in
      (match sent h t with
       | Some v -> if v = d then routed_tick h t src s else prior h past older d
       | None -> prior h past older d);
      let from_either (e:Ledger.entry) : Lemma (L.memP e older \/ L.memP e now ==> L.memP e xs) =
        FStar.List.Tot.Properties.append_memP older now e in
      FStar.Classical.forall_intro from_either)

let fresh (client:CS.connection_state) (h:I.handle) (ts:list FC.tick) (xs:list Ledger.entry{FC.exact ts xs})
  (msg:B.bytes)
  : Lemma (requires (let hs = client.cs_model.model_handshake in
    R.connection_state_consistent client /\ client.cs_model.model_config.config_role == CS.ClientEndpoint /\
    client.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
    Some? hs.hs_keys.ks_server_handshake_traffic /\ Addr.address hs == Some h /\ readable hs h /\
    FC.fresh xs (K.finished_key (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret) msg))
    (ensures not (L.mem (C.sha256 msg) (seen h ts))) =
  let d = C.sha256 msg in
  if L.mem d (seen h ts) then (
    prior h ts xs d;
    eliminate exists (e:Ledger.entry) (p:Producer.producer). L.memP e xs /\ Producer.origin e p /\
      Addr.address p.action.before.cs_model.model_handshake == Some h /\ C.sha256 e.transcript == d
    with (key client h e p))

module Flight = Atlas.KeySchedule.ActiveFlightHistory
module Session = Atlas.KeySchedule.ActiveSessionFlight
module E = Atlas.KeySchedule.ActiveAuthFailure
module Rep = Atlas.KeySchedule.ActiveFirstReport
module Obs = Atlas.KeySchedule.ActiveCutObservation
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds

private let reads (hs:CS.handshake_state) (h:I.handle)
  (ch:TLS13.Wire.Generated.ClientHello.clientHello) (sh:TLS13.Wire.Generated.ServerHello.serverHello)
  : Lemma (requires hs.hs_client_hello == Some ch /\ hs.hs_server_hello == Some sh /\ Hello.hellos h == Some (ch,sh))
    (ensures readable hs h) =
  match hs.hs_client_hello,hs.hs_server_hello with | Some _,Some _ -> () | _ -> false_elim ()

private let matched_readable (r:Cut.cut CS.connection_state) (p:N.point) (client:CS.connection_model)
  (start:CS.handshake_start) (t:B.bytes) (h:I.handle)
  : Lemma (requires Src.matched r p client start t /\ Addr.address client.model_handshake == Some h)
    (ensures readable client.model_handshake h) =
  eliminate exists sid a (src:Src.source) (obs:N.agreement) sh ss pre step post earlier material output ds.
    L.memP (sid,p,a) (Cut.ledger r.prior) /\ a.N.transcript == t /\ src.cred.verification_point == p /\
    r.observed == Some obs /\ r.keys == obs.N.app /\ obs.leaf_point == p /\
    Matched.same_hellos client earlier.HT.after.cs_model /\
    Session.aligned sid src.cred src.signer r.prior (L.rev ss) /\
    Flight.witness src.cred src.signer ss start sh a pre step post earlier material output ds /\
    Matched.same_bases client earlier.HT.after.cs_model /\ Matched.verifies_from client earlier.HT.after.cs_model
  with (Addr.hello_address client earlier.after.cs_model;
    Hello.flight src.cred.identity src.cred.scalar earlier material output h;
    let ch = TLS13.Impl.ConnectionState.Model.client_hello_of_start start in
    assert (earlier.after.cs_model.model_handshake.hs_client_hello == Some ch);
    assert (sh == Atlas.KeySchedule.ServerHelloProduction.message earlier.before material);
    assert (Hello.hellos h == Some (ch,sh));
    reads client.model_handshake h ch sh)

let reported (r:Cut.cut CS.connection_state) (msg:B.bytes) (tag:C.digest32)
  : Lemma (requires Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg tag))
    (ensures Some? (Addr.report_address r) /\ Some? r.observed /\ B.length msg <= Bounds.limit /\
      tag == C.hmac_sha256 (K.finished_key (Some?.v r.observed).server_hs) (C.sha256 msg) /\
      not (L.mem (C.sha256 msg) (seen (Some?.v (Addr.report_address r)) r.prior))) =
  Addr.identifies r msg tag;
  let h = Some?.v (Addr.report_address r) in
  eliminate exists cred xs t cv k. r.intended == Some (cred.N.verification_point <: N.point) /\
    FC.exact r.prior xs /\ E.evidence r xs cred t cv (E.FreshFinished k msg tag) with (
    eliminate exists i m. E.model_at r t cv i m /\ E.explains r xs cred.verification_point m t
      (E.FreshFinished k msg tag) with (
      let client = FStar.IndefiniteDescription.indefinite_description_ghost CS.connection_state
        (fun st -> R.connection_state_consistent st /\ st.cs_model == m) in
      Bounds.checkpoint m.model_handshake Id.TH_before_SF;
      eliminate exists start. Src.matched r cred.verification_point m start t
      with (matched_readable r cred.verification_point m start t h);
      fresh client h r.prior xs msg))

