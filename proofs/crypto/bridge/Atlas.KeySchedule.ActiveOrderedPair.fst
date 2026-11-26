module Atlas.KeySchedule.ActiveOrderedPair

module AS = Atlas.KeySchedule.ActiveAcceptedStart
module SO = Atlas.KeySchedule.ActiveStartupOrigin
module Replay = Atlas.KeySchedule.ActiveStartupReplay
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module A = Atlas.KeySchedule.ActiveReportHandle
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Failure = Atlas.KeySchedule.ActiveAuthFailure
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Obs = Atlas.KeySchedule.ActiveCutObservation
module Rep = Atlas.KeySchedule.ActiveFirstReport
module Matched = Atlas.KeySchedule.ActiveMatchedDH
module Fl = Atlas.KeySchedule.ActiveFlightHistory
module Sess = Atlas.KeySchedule.ActiveSessionFlight
module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module Start = Atlas.KeySchedule.ActiveSessionStart
module Chain = Atlas.KeySchedule.ActiveSessionChain
module P = Atlas.KeySchedule.ActiveTraceProjection
module Client = Atlas.KeySchedule.ActiveClientSession
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module Cr = TLS13.Crypto.Spec
module H = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Sem = TLS13.Wire.Semantics
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module I = Atlas.KeySchedule.ActiveFinishedInstall
module DH = Atlas.KeySchedule.DH
module CL = TLS13.ConnectionLog
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Enc = Atlas.KeySchedule.Encoding

let derives (v:CS.handshake_start) (material:B.bytes_of_len 128) (s:H.step) (h:I.handle) =
  let hs = s.after.cs_model.model_handshake in
  Atlas.KeySchedule.ServerHelloProduction.profile s.before /\ Some? s.before.cs_model.model_config.config_server /\
  (match v.start_client_key_share_private,Corr.transcript_checkpoint_bytes Id.TH_SH hs,hs.hs_keys.ks_shared_secret with
  | Some x,Some th,Some shared ->
    let pub = Cr.x25519_public_from_private x in let peer = Cr.x25519_public_from_private (CL.raw_slice material 32 64) in
    (match hs.hs_server_selection with | Some sel -> sel.server_key_share_private == Some (CL.raw_slice material 32 64) | _ -> False) /\
    A.address hs == Some h /\ Some? hs.hs_keys.ks_handshake_secret /\ Some? hs.hs_client_hello /\ Some? hs.hs_server_hello /\
    s.before.cs_model.model_handshake.hs_client_hello == hs.hs_client_hello /\
    CS.client_hello_kex (Some?.v hs.hs_client_hello) Cr.KexX25519 == Some pub /\
    CS.server_hello_kex (Some?.v hs.hs_server_hello) == Some (|Cr.KexX25519,peer|) /\
    Cr.widen_secret (Cr.x25519_shared x peer) == Some shared /\ h == I.address (DH.encode pub) (DH.encode peer) (Enc.from_bytes th)
  | _ -> False)

private let pair (s:H.step) (v:CS.handshake_start) (x:Cr.x25519_private) (material:B.bytes_of_len 128)
  (shared:Cr.secret) (h:I.handle)
  : Lemma (requires (let hs = s.after.cs_model.model_handshake in
    let peer = Cr.x25519_public_from_private (CL.raw_slice material 32 64) in
    Atlas.KeySchedule.ServerHelloProduction.profile s.before /\ Some? s.before.cs_model.model_config.config_server /\
    (match hs.hs_server_selection with | Some sel -> sel.server_key_share_private == Some (CL.raw_slice material 32 64) | _ -> False) /\
    Some? hs.hs_keys.ks_handshake_secret /\ v.start_client_key_share_private == Some x /\ Cr.x25519_shared x peer == Some shared /\
    hs.hs_keys.ks_shared_secret == Some (shared <: Cr.kex_shared_secret_any) /\ A.address hs == Some h /\
    Some? hs.hs_client_hello /\ Some? hs.hs_server_hello /\
    s.before.cs_model.model_handshake.hs_client_hello == hs.hs_client_hello /\
    CS.client_hello_kex (Some?.v hs.hs_client_hello) Cr.KexX25519 == Some (Cr.x25519_public_from_private x) /\
    CS.server_hello_kex (Some?.v hs.hs_server_hello) == Some (|Cr.KexX25519,peer|)))
    (ensures derives v material s h) =
  let hs = s.after.cs_model.model_handshake in
  match Corr.transcript_checkpoint_bytes Id.TH_SH hs with | Some _ -> () | None -> false_elim ()

let ordered (r:Cut.cut CS.connection_state) (client:N.sid) =
  Some? (SO.stored r.after) /\ Some? (A.report_address r) /\
  (let v = Some?.v (SO.stored r.after) in let h = Some?.v (A.report_address r) in
   exists later server mid startup past sid (src:Auth.source) (op:H.step) (material:B.bytes_of_len 128) out.
     r.prior == L.append later (server::L.append mid (startup::past)) /\
     r.intended == Some (src.cred.verification_point <: N.point) /\ HR.matches sid op server /\
     H.valid src.cred.identity src.cred.scalar op /\ op.action == H.Flight BH.ServerFlightOk material out /\
     HR.emitted server == Some {HR.handle=h;side=N.Server;sid} /\ HR.replay (L.append mid (startup::past)) h == None /\
     SO.at client v startup /\ derives v material op h)

private let latest (client:N.sid) (accept:FC.tick) (r:Cut.cut CS.connection_state)
  : Lemma (requires Cut.here client accept r.prior == Some r)
    (ensures (match Chain.last client (accept::r.prior) with | Some (N.Client,_,x,_) -> x == r.after | _ -> False)) =
  match accept with | Cut.Quiet _ -> false_elim () | Cut.Ran _ cell _ _ _ q ->
    match cell.side with | N.Server -> false_elim () | N.Client ->
      (match Cut.accepts q.milestones with | None -> false_elim () | Some _ -> ())

private let order (k:N.kernel CS.connection_state{forall name. SO.stored (k.init_client name) == None})
  (client:N.sid) (accept:FC.tick) (r:Cut.cut CS.connection_state) (later prior:list FC.tick) (server:FC.tick)
  (v:CS.handshake_start) : Lemma (requires (let ts = accept::r.prior in Start.firsts k ts /\ Chain.chain ts /\
    P.steps Client.contract ts /\ not (Replay.predicted ts)) /\ Cut.here client accept r.prior == Some r /\
    SO.stored r.after == Some v /\ r.prior == L.append later (server::prior) /\
    Atlas.KeySchedule.ActiveClientPrediction.candidate server == Some v.start_client_random)
    (ensures exists mid u old. prior == L.append mid (u::old) /\ SO.at client v u) =
  latest client accept r;
  assert (L.append (accept::later) (server::prior) == accept::r.prior);
  SO.before_server k client (accept::later) server prior v

private let matching_start (m:CS.connection_model) (ch:TLS13.Wire.Generated.ClientHello.clientHello) :
  Lemma (requires AS.linked m /\ m.model_config.config_role == CS.ClientEndpoint /\ m.model_handshake.hs_client_hello == Some ch)
    (ensures Some? m.model_handshake.hs_start /\ CS.client_hello_matches_start (Some?.v m.model_handshake.hs_start) ch) = ()

private let proof (k:N.kernel CS.connection_state{forall name. SO.stored (k.init_client name) == None})
  (client:N.sid) (accept:FC.tick) (r:Cut.cut CS.connection_state)
  (m:CS.connection_model) (p:N.point) (start:CS.handshake_start) (t:B.bytes) (idx:nat)
  : Lemma (requires (let ts = accept::r.prior in Start.firsts k ts /\ Chain.chain ts /\ P.steps Client.contract ts /\
      not (Replay.predicted ts)) /\ not (HR.alarm r.prior) /\ Cut.here client accept r.prior == Some r /\
      Atlas.KeySchedule.ActiveClientJournal.exact r.after /\
      Atlas.KeySchedule.ActiveClientJournal.journal r.after == Some (r.after.cs_model,Some (idx,m)) /\
      r.intended == Some p /\ Auth.matched r p m start t /\ Some? (A.report_address r))
    (ensures ordered r client) =
  AS.receipt r.after idx m;
  let h = Some?.v (A.report_address r) in
  assert (A.address m.model_handshake == Some h);
  eliminate exists sid a (src:Auth.source) (obs:N.agreement) sh ss pre step post earlier material output ds.
    L.memP (sid,p,a) (Cut.ledger r.prior) /\ a.N.transcript == t /\ src.cred.verification_point == p /\
    r.observed == Some obs /\ r.keys == obs.N.app /\ obs.leaf_point == p /\
    Matched.same_hellos m earlier.H.after.cs_model /\ Sess.aligned sid src.cred src.signer r.prior (L.rev ss) /\
    Fl.witness src.cred src.signer ss start sh a pre step post earlier material output ds /\
    Matched.same_bases m earlier.H.after.cs_model /\ Matched.verifies_from m earlier.H.after.cs_model
  with (
    LP.append_memP pre (step::post) earlier; LP.rev_memP ss earlier;
    let later,server,prior = HR.position sid src r.prior (L.rev ss) earlier in
    HR.before_flight src.cred.identity src.cred.scalar earlier material output;
    let ch = TLS13.Impl.ConnectionState.Model.client_hello_of_start start in
    A.hello_address m earlier.after.cs_model;
    HR.issue_at sid earlier server h; HR.clean_first later prior server sid h;
    SO.flight_nonce sid earlier server start;
    assert (m.model_config.config_role == CS.ClientEndpoint /\ m.model_handshake.hs_client_hello == Some ch);
    matching_start m ch;
    assert (SO.stored r.after == m.model_handshake.hs_start);
    let v = Some?.v (SO.stored r.after) in
    let past = FStar.IndefiniteDescription.indefinite_description_ghost CS.connection_state (fun st ->
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent st /\ st.cs_model == m) in
    let _,sk,shared = Matched.accepted_snapshot past ch sh (Cr.x25519_public_from_private (CL.raw_slice material 32 64)) in
    assert (v.start_client_key_share_private == Some sk);
    pair earlier v sk material shared h;
    FStar.Seq.lemma_eq_elim (Sem.clientHello_random ch) v.start_client_random;
    order k client accept r later prior server v;
    eliminate exists mid u old. prior == L.append mid (u::old) /\ SO.at client v u with (
      introduce exists l s b c a j (source:Auth.source) (e:H.step) (d:B.bytes_of_len 128) o.
        r.prior == L.append l (s::L.append b (c::a)) /\
        r.intended == Some (source.cred.verification_point <: N.point) /\ HR.matches j e s /\
        H.valid source.cred.identity source.cred.scalar e /\ e.action == H.Flight BH.ServerFlightOk d o /\
        HR.emitted s == Some {HR.handle=h;side=N.Server;sid=j} /\ HR.replay (L.append b (c::a)) h == None /\ SO.at client v c /\
        derives v d e h
      with later server mid u old sid src earlier material output and ()))

let report (k:N.kernel CS.connection_state{forall name. SO.stored (k.init_client name) == None})
  (client:N.sid) (accept:FC.tick) (r:Cut.cut CS.connection_state) (msg:B.bytes) (tag:Cr.digest32)
  : Lemma (requires (let ts = accept::r.prior in Start.firsts k ts /\ Chain.chain ts /\ P.steps Client.contract ts /\
      not (Replay.predicted ts)) /\ not (HR.alarm r.prior) /\ Cut.here client accept r.prior == Some r /\
      Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg tag))
    (ensures ordered r client) =
  A.identifies r msg tag;
  eliminate exists cred xs t cv key. r.intended == Some (cred.N.verification_point <: N.point) /\
    FC.exact r.prior xs /\ Failure.evidence r xs cred t cv (Failure.FreshFinished key msg tag) with (
    eliminate exists i m. Failure.model_at r t cv i m /\ Failure.explains r xs cred.verification_point m t
      (Failure.FreshFinished key msg tag) with (
      eliminate exists start. Auth.matched r cred.verification_point m start t with
        (proof k client accept r m cred.verification_point start t i)))

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module Bound = Atlas.KeySchedule.ActiveOriginBound
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Guess = Atlas.KeySchedule.ActiveCutGuess
module D = SSProve.Distribution
module S = Atlas.KeySchedule.ActiveSigningSource

private let rec prefix (k:N.kernel CS.connection_state) (later past:list FC.tick)
  : Lemma (requires (let ts = L.append later past in Start.firsts k ts /\ Chain.chain ts /\ P.steps Client.contract ts /\
       not (Replay.predicted ts) /\ not (HR.alarm ts)))
    (ensures Start.firsts k past /\ Chain.chain past /\ P.steps Client.contract past /\
      not (Replay.predicted past) /\ not (HR.alarm past)) (decreases later) =
  match later with | [] -> () | h::rest ->
    (match h with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ()); prefix k rest past

let diagnosed (h:Hash.hash) (st:T.state E.local) (r:Cut.cut CS.connection_state) =
  Obs.recorded r.after r.keys r.observed /\ (match Rep.report E.project h st with
  | Rep.Finished msg tag -> Rep.justified r (Rep.Finished msg tag)
  | _ -> False)

let certified (h:Hash.hash) (st:T.state E.local) =
  Bound.remaining h st /\ not (Replay.alarm st) ==>
    (exists n client raw. Guess.first_bad st.past == Some (n,client) /\ Cut.first client st.past == Some raw /\
      ordered (P.cut E.project raw) client /\ diagnosed h st (P.cut E.project raw))

let reached (v:N.kernel CS.connection_state{forall name. SO.stored (v.init_client name) == None /\
    Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client name)}) (h:Hash.hash) (st:T.state E.local)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid /\ Rep.faithful E.project h st /\ Bound.client_history v st)
    (ensures certified h st) =
  if Bound.remaining h st && not (Replay.alarm st) then (
    let Some (n,client) = Guess.first_bad st.past in let Some raw = Cut.first client st.past in
    let r = P.cut E.project raw in let ts = P.trace E.project st.past in
    P.first E.project client st.past;
    let Rep.Finished msg tag = Rep.report E.project h st in
    Client.first_steps v client ts;
    Cut.original client ts r;
    eliminate exists later t. ts == L.append later (t::r.prior) /\ Cut.first client r.prior == None /\
      Cut.here client t r.prior == Some r with (
      prefix v later (t::r.prior);
      report v client t r msg tag;
      introduce exists i j a. Guess.first_bad st.past == Some (i,j) /\ Cut.first j st.past == Some a /\
        ordered (P.cut E.project a) j /\ diagnosed h st (P.cut E.project a) with n client raw and ()))

let experiment (b:N.limits) (h:Hash.hash{Hash.realizes h})
  (v:N.kernel CS.connection_state{S.initializes v /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\
    Atlas.KeySchedule.ActiveClientProvisioning.trust v /\ (forall name. SO.stored (v.init_client name) == None /\
    Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client name))})
  (k:N.kernel E.local{P.setup E.project k v /\ P.implements k E.project Client.contract /\ P.implements k E.project (S.contract v)})
  (a:N.strategy) : Lemma (requires not TLS13.KEX.client_offers_hybrid) (ensures D.supported (T.experiment b k a) (certified h)) =
  let d = T.experiment b k a in
  Rep.authentication E.project h b v k a;
  P.provisioned E.project Client.contract b k v a;
  D.supported_conj d (Rep.faithful E.project h) (fun st -> Bound.client_history v st);
  let one (st:T.state E.local) : Lemma (Rep.faithful E.project h st /\ Bound.client_history v st ==> certified h st) =
    if Rep.faithful E.project h st /\ Bound.client_history v st then reached v h st in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun st -> Rep.faithful E.project h st /\ Bound.client_history v st) (certified h)
