module Atlas.KeySchedule.ActiveFinishedProducer

module A = Atlas.KeySchedule.ActiveAuthBranches
module F = Atlas.KeySchedule.ActiveFinishedLedger
module Cut = Atlas.KeySchedule.ActiveCut
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module J = Atlas.KeySchedule.ActiveServerJournal
module CS = TLS13.Spec.StateMachine
module H = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module ID = FStar.IndefiniteDescription
module R = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Lem = TLS13.ConnectionState.Lemmas
module Cr = TLS13.Crypto.Spec
module DH = Atlas.KeySchedule.ActiveMatchedDH
module Cert = Atlas.KeySchedule.ActiveCertificateOrigin
module Enc = Atlas.KeySchedule.ActiveFlightEncoding
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module B = TLS13.Bytes
module CMil = Atlas.KeySchedule.ActiveClientMilestone
module N = Atlas.KeySchedule.ActiveHandshake

let issued (src:A.source) (e:F.entry) (s:LT.step) : GTot prop =
  LT.valid src.cred.identity src.cred.scalar s /\ s.kind == ST.LocalSendServerFinished /\
  F.entry_of src.cred src.signer s == Some e /\ J.receipt_of src.cred src.signer s == Some (J.Production e.transcript e.tag) /\
  e.transcript == s.before.cs_model.model_handshake.hs_transcript /\
  e.observation == Mil.observation src.cred.verification_point s.before.cs_model.model_handshake e.tag

private let rec find_local (src:A.source) (x y:CS.connection_state)
  (ss:list LT.step{LT.follows src.cred.identity src.cred.scalar x y ss}) (e:F.entry)
  : Ghost LT.step (requires L.memP e (F.local src.cred src.signer x y ss))
    (ensures fun s -> L.memP s ss /\ issued src e s) (decreases ss) =
  match ss with
  | [] -> false_elim ()
  | s::tl ->
    match F.entry_of src.cred src.signer s with
    | Some v -> if v = e then s else find_local src s.after y tl e
    | None -> find_local src s.after y tl e

noeq type producer = {
  tick:FC.tick;
  source:A.source;
  step:H.step;
  action:LT.step
}

let origin (e:F.entry) (p:producer) : GTot prop =
  FC.witnesses p.tick p.source p.step /\ issued p.source e p.action /\
  (match p.step.action with | H.Local _ ss -> L.memP p.action ss | _ -> False)

// Recover the producer even when the lookup was by key and digest across
// sessions and the entry has no in-profile observation.
let rec find (ts:list FC.tick) (xs:list F.entry{FC.exact ts xs}) (e:F.entry{L.memP e xs})
  : Ghost producer (requires True) (ensures fun p -> L.memP p.tick ts /\ origin e p) (decreases ts) =
  match ts with
  | [] -> false_elim ()
  | h::prior -> match h with
    | Cut.Quiet _ -> find prior xs e
    | Cut.Ran _ cell _ _ _ _ -> match cell.side with
      | Atlas.KeySchedule.ActiveHandshake.Client -> find prior xs e
      | Atlas.KeySchedule.ActiveHandshake.Server ->
        if ID.strong_excluded_middle (Atlas.KeySchedule.ActiveSessionFlight.idle h /\ FC.exact prior xs) then find prior xs e else
        let src = ID.indefinite_description_ghost A.source (fun src -> exists (s:H.step) past.
          H.valid src.cred.identity src.cred.scalar s /\ FC.witnesses h src s /\
          FC.exact prior past /\ xs == L.append past (F.quantum src.cred src.signer s)) in
        let s = ID.indefinite_description_ghost H.step (fun s -> H.valid src.cred.identity src.cred.scalar s /\
          FC.witnesses h src s /\ (exists past. FC.exact prior past /\ xs == L.append past (F.quantum src.cred src.signer s))) in
        let past = ID.indefinite_description_ghost (list F.entry) (fun past ->
          FC.exact prior past /\ xs == L.append past (F.quantum src.cred src.signer s)) in
        LP.append_memP past (F.quantum src.cred src.signer s) e;
        if L.memP e past then find prior past e else
        match s.action with
        | H.Local _ ls -> {tick=h;source=src;step=s;action=find_local src s.before s.after ls e}
        | _ -> false_elim ()

let checkpoint (e:F.entry) (p:producer{origin e p}) : Lemma (
  let st = p.action.before in let m = st.cs_model in
  R.connection_state_consistent st /\ m.model_config.config_role == CS.ServerEndpoint /\
  m.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent /\
  Corr.transcript_checkpoint_bytes Id.TH_before_SF m.model_handshake == Some e.transcript /\
  Some? m.model_handshake.hs_keys.ks_shared_secret) =
  let s = p.action in
  eliminate exists chain. ST.server_local_event_input_ready_with_credentials s.before s.kind TLS13.Bytes.empty chain p.source.cred.identity
  with (Lem.lemma_finished_producer_checkpoint s.before)

let same_hellos (c s:CS.handshake_state) =
  Some? c.hs_client_hello /\ c.hs_client_hello == s.hs_client_hello /\
  Some? c.hs_server_hello /\ c.hs_server_hello == s.hs_server_hello

let bases (client:CS.connection_state) (e:F.entry) (p:producer{origin e p})
  (peer:Cr.x25519_public)
  : Lemma (requires (
      let m = client.cs_model in let h = m.model_handshake in
      R.connection_state_consistent client /\ m.model_config.config_role == CS.ClientEndpoint /\
      m.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
      same_hellos h p.action.before.cs_model.model_handshake /\
      (match h.hs_server_hello with | Some sh -> CS.server_hello_kex sh == Some (| Cr.KexX25519,peer |) | _ -> False)))
    (ensures DH.same_bases client.cs_model p.action.before.cs_model) =
  let server = p.action.before in let h = server.cs_model.model_handshake in
  checkpoint e p;
  let ch = Some?.v h.hs_client_hello in let sh = Some?.v h.hs_server_hello in
  let _,sk,shared = DH.accepted_snapshot client ch sh peer in
  Lem.lemma_consistent_shared_secret_stable_server_x25519_projection server;
  assert (Corr.server_x25519_key_share_projection server);
  let selection = Some?.v h.hs_server_selection in let seed = Some?.v selection.server_key_share_private in
  let other = Some?.v h.hs_keys.ks_shared_secret in
  Atlas.KeySchedule.SelectedX25519.server server selection ch sh seed peer (Cr.x25519_public_from_private sk) other;
  Cr.lemma_x25519_shared_agreement sk seed (Cr.x25519_public_from_private sk) peer;
  Atlas.KeySchedule.Reachable.base_secrets client shared;
  Atlas.KeySchedule.Reachable.base_secrets server other

let configuration (e:F.entry) (p:producer{origin e p})
  : Lemma (FC.provisioned p.action.before p.source.cred.verification_point) =
  match p.tick with
  | Cut.Ran _ cell _ _ _ _ -> (match cell.side,p.step.action with
    | N.Server,H.Local _ [op] -> assert (p.action == op /\ op.before == cell.local)
    | _,_ -> false_elim ())
  | _ -> false_elim ()

let replay (client:CS.connection_state) (e:F.entry) (p:producer{origin e p}) (obs:N.agreement)
  : Lemma (requires (
      let m = client.cs_model in let h = m.model_handshake in
      R.connection_state_consistent client /\ m.model_config.config_role == CS.ClientEndpoint /\
      m.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
      Some? h.hs_keys.ks_master_secret /\ CMil.milestone h == N.VerifiedServerFinished obs /\
      Corr.transcript_checkpoint_bytes Id.TH_before_SF h == Some e.transcript /\ h.hs_server_finished == Some e.tag))
    (ensures e.observation == Some obs) =
  let server = p.action.before in let sh = server.cs_model.model_handshake in let h = client.cs_model.model_handshake in
  checkpoint e p; configuration e p;
  Cert.server server;
  let cfg = Some?.v server.cs_model.model_config.config_server in
  let certificate = Some?.v sh.hs_certificate in
  Cert.encodable certificate cfg.server_certificate_chain;
  Enc.agrees h sh;
  Cert.leaf client;
  let ch = Some?.v h.hs_client_hello in let hello = Some?.v h.hs_server_hello in
  let cv = Some?.v h.hs_certificate_verify in let peer = Some?.v h.hs_validated_peer in
  assert (peer.leaf_public_key == cfg.server_certificate_chain);
  Lem.lemma_accepted_client_checkpoint client;
  assert (h.hs_transcript == B.append e.transcript (W.serialize_handshake (M.Finished e.tag)));
  match CS.server_hello_kex hello with
  | Some (| g,pub |) ->
    if g = Cr.KexX25519 then (
      bases client e p pub;
      assert (Corr.transcript_checkpoint_bytes Id.TH_SH h == Corr.transcript_checkpoint_bytes Id.TH_SH sh);
      match CS.client_hello_kex ch Cr.KexX25519,TLS13.Wire.Semantics.serverHello_cipher_suite hello with
      | Some _,Some _ -> () | _ -> false_elim ())
    else false_elim ()
  | None -> false_elim ()
