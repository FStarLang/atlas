module Atlas.KeySchedule.ActiveFinishedLedger

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module J = Atlas.KeySchedule.ActiveServerJournal
module S = Atlas.KeySchedule.Signing
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module DH = Atlas.KeySchedule.ActiveMatchedDH
module CS = TLS13.Spec.StateMachine
module H = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module C = TLS13.Crypto.Spec
module K = TLS13.Keys
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module B = TLS13.Bytes
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

// A private reduction ledger, never part of the adversary's observations.
// Index by the actual MAC key, not a SID, traffic secret or credential.
type entry = {
  key:C.secret;
  transcript:B.bytes;
  tag:v:C.digest32{v == C.hmac_sha256 key (C.sha256 transcript)};
  observation:option N.agreement
}

let entry_of (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:LT.step{LT.valid c.identity c.scalar s})
  : GTot (v:option entry{
    Some? v == (s.kind == ST.LocalSendServerFinished) /\
    (match v with | None -> Mil.produced c f s == [] | Some e ->
      J.receipt_of c f s == Some (J.Production e.transcript e.tag) /\
      (match e.observation with | Some obs -> Mil.produced c f s == [N.ProducedServerFinished obs]
       | None -> Mil.produced c f s == []))}) =
  match J.receipt_of c f s with
  | Some (J.Production t tag) ->
    let h = s.before.cs_model.model_handshake in
    let traffic = Some?.v h.hs_keys.ks_server_handshake_traffic in
    Some {key=K.finished_key traffic.traffic_secret;transcript=t;tag;
      observation=Mil.observation c.verification_point h tag}
  | _ -> None

let rec events (xs:list entry) : list (N.milestone N.Server) =
  match xs with | [] -> [] | e::tl -> match e.observation with
    | None -> events tl | Some obs -> N.ProducedServerFinished obs::events tl

let rec local (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (x y:CS.connection_state) (ls:list LT.step{LT.follows c.identity c.scalar x y ls})
  : GTot (xs:list entry{events xs == Mil.local c f x y ls}) (decreases ls) =
  match ls with | [] -> [] | s::tl ->
    let rest = local c f s.after y tl in
    match entry_of c f s with | None -> rest | Some e -> e::rest

let quantum (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s}) : GTot (list entry) =
  match s.action with | H.Local _ ls -> local c f s.before s.after ls | _ -> []

let rec visible (xs:list entry) (obs:N.agreement)
  : Lemma (Cut.emits obs (events xs) <==> (exists e. L.memP e xs /\ e.observation == Some obs))
    (decreases xs) =
  match xs with | [] -> () | e::tl ->
    visible tl obs;
    if e.observation == Some obs then
      introduce exists v. L.memP v xs /\ v.observation == Some obs with e and ()
    else if Cut.emits obs (events tl) then
      eliminate exists v. L.memP v tl /\ v.observation == Some obs with
        (introduce exists w. L.memP w xs /\ w.observation == Some obs with v and ())

let projection (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s}) (obs:N.agreement)
  : Lemma (Cut.emits obs (Mil.milestones c f s) <==>
      (exists e. L.memP e (quantum c f s) /\ e.observation == Some obs)) =
  visible (quantum c f s) obs;
  match s.action with
  | H.Network _ net _ app op ->
    (match op.completed_drive_outcome with
    | Common.BufferedStream.DriveYield r _ _ _ ->
      if s.before.cs_model.model_control = CS.ControlHandshaking CS.HsServerFinishedSent then
        let read = r.buffered_network_read in
        let msg = Atlas.KeySchedule.ServerAwaitFinished.accepted s.before s.after read.network_read_buffer_resp
          (FStar.Ghost.reveal read.network_read_prefix) net app in
        (match msg with | TLS13.Messages.TlsHandshake (TLS13.Messages.Finished _) -> () | _ -> ())
    | _ -> ())
  | _ -> ()

let rec lookup (key:C.secret) (digest:C.digest32) (xs:list entry)
  : GTot (v:option entry{match v with
    | None -> (forall e. L.memP e xs ==> e.key <> key \/ C.sha256 e.transcript <> digest)
    | Some e -> L.memP e xs /\ e.key == key /\ C.sha256 e.transcript == digest}) (decreases xs) =
  match xs with | [] -> None | e::tl ->
    if e.key = key && C.sha256 e.transcript = digest then Some e else lookup key digest tl

let check (client server:CS.connection_model{DH.verifies_from client server}) (xs:list entry)
  : Ghost (C.secret & B.bytes & C.digest32 & option entry)
    (requires True)
    (ensures fun (key,t,tag,v) ->
      Corr.transcript_checkpoint_bytes Id.TH_before_SF client.model_handshake == Some t /\
      client.model_handshake.hs_server_finished == Some tag /\ tag == C.hmac_sha256 key (C.sha256 t) /\
      (let h = server.model_handshake in
       exists (hs:C.secret) (hello:B.bytes). h.hs_keys.ks_handshake_secret == Some hs /\ Corr.transcript_checkpoint_bytes Id.TH_SH h == Some hello /\
         key == K.finished_key (K.server_handshake_traffic_secret hs (C.sha256 hello))) /\
      (match v with
       | None -> (forall e. L.memP e xs ==> e.key <> key \/ C.sha256 e.transcript <> C.sha256 t)
       | Some e -> L.memP e xs /\ e.key == key /\ e.tag == tag /\
         (e.transcript == t \/ (e.transcript <> t /\ C.sha256 e.transcript == C.sha256 t)))) =
  let h = server.model_handshake in
  let hs = Some?.v h.hs_keys.ks_handshake_secret in
  let hello = Some?.v (Corr.transcript_checkpoint_bytes Id.TH_SH h) in
  let key = K.finished_key (K.server_handshake_traffic_secret hs (C.sha256 hello)) in
  let t = Some?.v (Corr.transcript_checkpoint_bytes Id.TH_before_SF client.model_handshake) in
  let tag = Some?.v client.model_handshake.hs_server_finished in
  FStar.Seq.lemma_eq_elim tag (C.hmac_sha256 key (C.sha256 t));
  introduce exists (s:C.secret) (b:B.bytes). h.hs_keys.ks_handshake_secret == Some s /\ Corr.transcript_checkpoint_bytes Id.TH_SH h == Some b /\
    key == K.finished_key (K.server_handshake_traffic_secret s (C.sha256 b)) with hs hello and ();
  key,t,tag,lookup key (C.sha256 t) xs
