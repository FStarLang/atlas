module Atlas.KeySchedule.ActiveFinishedCut

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module F = Atlas.KeySchedule.ActiveFinishedLedger
module AJ = Atlas.KeySchedule.ActiveAuthBranches
module DH = Atlas.KeySchedule.ActiveMatchedDH
module Cr = TLS13.Crypto.Spec
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module B = TLS13.Bytes
module S = Atlas.KeySchedule.ActiveServerMilestone
module H = TLS13.Impl.Server.HandshakeTrace
module CS = TLS13.Spec.StateMachine
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module ID = FStar.IndefiniteDescription
module SF = Atlas.KeySchedule.ActiveSessionFlight

type tick = C.tick CS.connection_state

let provisioned (st:CS.connection_state) (point:N.point) =
  match st.cs_model.model_config.config_server with
  | Some cfg -> Cr.certificate_raw_public_key cfg.server_certificate_chain ==
      Some (TLS13.Crypto.RawKey.RawP256 point)
  | None -> False

// The witness covers every server tick, not only drives which emitted an
// in-profile milestone. Neither the MAC key nor this witness is public.
let native_step (h:tick) (src:AJ.source) (s:H.step) : GTot prop =
  match h with
  | C.Ran _ cell _ _ _ q -> (match cell.side with
    | N.Server -> H.valid src.cred.identity src.cred.scalar s /\ cell.intended == Some src.cred.verification_point /\
      s.before == cell.local /\ s.after == q.local' /\ S.milestones src.cred src.signer s == q.milestones
    | _ -> False)
  | _ -> False

let witnesses (h:tick) (src:AJ.source) (s:H.step) : GTot prop =
  native_step h src s /\ provisioned s.before src.cred.verification_point

let rec native (ts:list tick) : GTot prop =
  match ts with | [] -> True | h::prior -> native prior /\ (match h with
    | C.Ran _ cell _ _ _ _ -> cell.side == N.Server ==> SF.idle h \/ (exists src s. witnesses h src s)
    | _ -> True)

let rec exact (ts:list tick) (xs:list F.entry) : GTot prop (decreases ts) =
  match ts with
  | [] -> xs == []
  | h::prior -> match h with
    | C.Quiet _ -> exact prior xs
    | C.Ran _ cell _ _ _ _ -> match cell.side with
      | N.Client -> exact prior xs
      | N.Server -> (SF.idle h /\ exact prior xs) \/ (exists (src:AJ.source) (s:H.step) past.
        H.valid src.cred.identity src.cred.scalar s /\ witnesses h src s /\
        exact prior past /\ xs == L.append past (F.quantum src.cred src.signer s))

private let contains (xs:list F.entry) (v:N.agreement) =
  exists (e:F.entry). L.memP e xs /\ e.observation == Some v

private let join (xs ys:list F.entry) (v:N.agreement) : Lemma
  (contains (L.append xs ys) v <==> contains xs v \/ contains ys v) =
  let one (e:F.entry) : Lemma (L.memP e (L.append xs ys) <==> L.memP e xs \/ L.memP e ys) =
    LP.append_memP xs ys e in
  FStar.Classical.forall_intro one

let rec projects (ts:list tick) (xs:list F.entry{exact ts xs}) (obs:N.agreement)
  : Lemma (C.produced obs ts <==> contains xs obs) (decreases ts) =
  match ts with
  | [] -> ()
  | h::prior -> match h with
    | C.Quiet _ -> projects prior xs obs
    | C.Ran _ cell _ _ _ _ -> match cell.side with
      | N.Client -> projects prior xs obs
      | N.Server ->
        if ID.strong_excluded_middle (SF.idle h /\ exact prior xs) then projects prior xs obs else
        eliminate exists (src:AJ.source) (s:H.step) past.
          H.valid src.cred.identity src.cred.scalar s /\ witnesses h src s /\
          exact prior past /\ xs == L.append past (F.quantum src.cred src.signer s)
        with (projects prior past obs; F.projection src.cred src.signer s obs;
          join past (F.quantum src.cred src.signer s) obs)

let rec ledger (ts:list tick{native ts})
  : Ghost (list F.entry)
    (requires True)
    (ensures fun xs -> exact ts xs)
    (decreases ts) =
  match ts with
  | [] -> []
  | h::prior ->
    let past = ledger prior in
    match h with
    | C.Quiet _ -> past
    | C.Ran _ cell _ _ _ q -> match cell.side with
      | N.Client -> past
      | N.Server ->
        if ID.strong_excluded_middle (SF.idle h) then past else
        let src = ID.indefinite_description_ghost AJ.source (fun src -> exists s. witnesses h src s) in
        let s = ID.indefinite_description_ghost H.step (witnesses h src) in
        let now = F.quantum src.cred src.signer s in
        introduce exists (v:AJ.source) (a:H.step) p.
          H.valid v.cred.identity v.cred.scalar a /\ witnesses h v a /\
          exact prior p /\ L.append past now == L.append p (F.quantum v.cred v.signer a)
          with src s past and ();
        L.append past now

let accepted_mac (m:CS.connection_model) (key:Cr.secret) (t:B.bytes) (tag:Cr.digest32) =
  Corr.transcript_checkpoint_bytes Id.TH_before_SF m.model_handshake == Some t /\
  m.model_handshake.hs_server_finished == Some tag /\ tag == Cr.hmac_sha256 key (Cr.sha256 t) /\
  (exists traffic. m.model_handshake.hs_keys.ks_server_handshake_traffic == Some traffic /\
    key == TLS13.Keys.finished_key traffic.CS.traffic_secret)

let fresh (xs:list F.entry) (key:Cr.secret) (t:B.bytes) =
  forall (e:F.entry). L.memP e xs ==> e.F.key <> key \/ Cr.sha256 e.F.transcript <> Cr.sha256 t

let matched_failure (r:C.cut CS.connection_state{C.violation r}) (xs:list F.entry{exact r.prior xs})
  (p:N.point{r.intended == Some p}) (client:CS.connection_state) (start:CS.handshake_start) (prefix:B.bytes)
  : Ghost (Cr.secret & B.bytes & Cr.digest32 & option F.entry)
    (requires (let m = client.cs_model in AJ.matched r p m start prefix /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent client /\ m.model_config.config_role == CS.ClientEndpoint /\
      m.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified))
    (ensures fun (key,t,tag,v) ->
      accepted_mac client.cs_model key t tag /\
      (match v with
       | None -> fresh xs key t
       | Some e -> L.memP e xs /\ e.F.key == key /\ e.F.tag == tag /\ e.F.observation <> r.observed /\
         (e.F.transcript == t \/ (e.F.transcript <> t /\ Cr.sha256 e.F.transcript == Cr.sha256 t)))) =
  let obs = Some?.v r.observed in
  projects r.prior xs obs;
  let m = client.cs_model in let h = m.model_handshake in
  TLS13.ConnectionState.Lemmas.lemma_accepted_client_checkpoint client;
  Atlas.KeySchedule.ActiveClientOrigin.reachable client;
  let shared = Some?.v h.hs_keys.ks_shared_secret in
  let hello = Some?.v (Corr.transcript_checkpoint_bytes Id.TH_SH h) in
  let traffic = Some?.v h.hs_keys.ks_server_handshake_traffic in
  DH.accepted_tag client shared hello;
  Atlas.KeySchedule.Reachable.base_secrets client shared;
  Atlas.KeySchedule.Reachable.server_handshake_material client shared hello traffic;
  let key,t,tag,v = F.check m m xs in
  introduce exists a. h.hs_keys.ks_server_handshake_traffic == Some a /\
    key == TLS13.Keys.finished_key a.CS.traffic_secret with traffic and ();
  key,t,tag,v
