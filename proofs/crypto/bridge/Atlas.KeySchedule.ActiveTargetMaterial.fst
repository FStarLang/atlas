module Atlas.KeySchedule.ActiveTargetMaterial

module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module R = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Lem = TLS13.ConnectionState.Lemmas
module K = TLS13.Keys
module DH = Atlas.KeySchedule.DH
module E = Atlas.KeySchedule.Encoding
module Addr = Atlas.KeySchedule.ActiveReportHandle
module I = Atlas.KeySchedule.ActiveFinishedInstall
module H = TLS.Handles
module P = Atlas.KeySchedule.Plan
module G = Atlas.KeySchedule.NoPSKExecution
module T = TLS.Types
module Mil = Atlas.KeySchedule.ActiveClientMilestone

let pub = C.x25519_public_from_private
let address (x y:C.x25519_public) (hello:B.bytes) = I.address (DH.encode x) (DH.encode y) (E.from_bytes hello)
let active (st:CS.connection_state) =
  st.cs_model.model_config.config_role == CS.ServerEndpoint ==> not (CS.ControlFailed? st.cs_model.model_control)

private let parts (x y:nat) (b:T.bytes)
  : Lemma (match I.address x y b with
    | H.Expand T.SHT _ (H.Extract T.HS _ dh) args -> args == b /\ dh == H.dh_handle x y
    | _ -> False) =
  let r = G.make_nodes x y b [] in
  assert (r.handshake == P.ExtractNode T.HS (P.address r.early_salt) (H.dh_handle x y));
  assert (r.server_handshake == P.ExpandNode T.SHT (P.address r.handshake) b)

let same_address (x y u v:C.x25519_public) (b t:B.bytes)
  : Lemma (requires address x y b == address u v t)
    (ensures b == t /\ ((x == u /\ y == v) \/ (x == v /\ y == u))) =
  parts (DH.encode x) (DH.encode y) (E.from_bytes b);
  parts (DH.encode u) (DH.encode v) (E.from_bytes t);
  DH.roundtrip x; DH.roundtrip y; DH.roundtrip u; DH.roundtrip v;
  E.bytes_inverse b; E.bytes_inverse t;
  match address x y b with | H.Expand T.SHT _ (H.Extract T.HS _ _) _ -> () | _ -> false_elim ()

private let agreement (x y own:C.x25519_private) (peer:C.x25519_public)
  : Lemma (requires (pub own == pub x /\ peer == pub y) \/ (pub own == pub y /\ peer == pub x))
    (ensures C.x25519_shared own peer == C.x25519_shared x (pub y)) =
  C.lemma_x25519_shared_agreement x y (pub x) (pub y);
  if peer = pub y && pub own = pub x then C.lemma_x25519_shared_agreement own y (pub own) peer
  else C.lemma_x25519_shared_agreement own x (pub own) peer

// The two exponents are ghost witnesses from the first honest issuance.
// The dispatcher compares only handles, never local secrets or session IDs.
let shared (x y:C.x25519_private) (hello:B.bytes) (st:CS.connection_state)
  : Lemma (requires (let hs = st.cs_model.model_handshake in R.connection_state_consistent st /\ active st /\
    Some? hs.hs_keys.ks_shared_secret /\ Addr.address hs == Some (address (pub x) (pub y) hello)))
    (ensures (let hs = st.cs_model.model_handshake in
      Corr.transcript_checkpoint_bytes Id.TH_SH hs == Some hello /\
      C.widen_secret (C.x25519_shared x (pub y)) == hs.hs_keys.ks_shared_secret)) =
  let hs = st.cs_model.model_handshake in
  let ch = Some?.v hs.hs_client_hello in let sh = Some?.v hs.hs_server_hello in
  let u = Some?.v (CS.client_hello_kex ch C.KexX25519) in let v = Some?.v (Mil.server_share sh) in
  let checkpoint = Some?.v (Corr.transcript_checkpoint_bytes Id.TH_SH hs) in
  same_address u v (pub x) (pub y) checkpoint hello;
  assert (CS.server_hello_kex sh == Some (|C.KexX25519,v|));
  match st.cs_model.model_config.config_role with
  | CS.ClientEndpoint ->
    Lem.lemma_consistent_shared_secret_stable_client_x25519_projection st;
    let sk = Some?.v (Some?.v hs.hs_start).start_client_key_share_private in
    agreement x y sk v
  | CS.ServerEndpoint ->
    TLS13.ConnectionState.ServerHelloSelectionLink.lemma_consistent_server_hello_none_pre_send st;
    Lem.lemma_consistent_shared_secret_stable_server_x25519_projection st;
    let sk = Some?.v (Some?.v hs.hs_server_selection).server_key_share_private in
    agreement x y sk u

let traffic (x y:C.x25519_private) (hello:B.bytes) (st:CS.connection_state)
  : Lemma (requires (let hs = st.cs_model.model_handshake in R.connection_state_consistent st /\ active st /\
    Some? hs.hs_keys.ks_shared_secret /\ Some? hs.hs_keys.ks_server_handshake_traffic /\
    Addr.address hs == Some (address (pub x) (pub y) hello)))
    (ensures (let hs = st.cs_model.model_handshake in let ss = C.x25519_shared x (pub y) in
      Some? ss /\ (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret ==
        K.server_handshake_traffic_secret (K.handshake_secret (K.early_secret B.empty) (Some?.v ss)) (C.sha256 hello))) =
  shared x y hello st;
  let ss = C.x25519_shared x (pub y) in
  C.lemma_x25519_shared_accepts x y;
  C.lemma_widen_secret ss;
  Atlas.KeySchedule.Reachable.server_handshake_material st (Some?.v ss) hello
    (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic)

module Pair = Atlas.KeySchedule.ActiveOrderedPair
module Cut = Atlas.KeySchedule.ActiveCut
module N = Atlas.KeySchedule.ActiveHandshake
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module SO = Atlas.KeySchedule.ActiveStartupOrigin
module Src = Atlas.KeySchedule.ActiveAuthBranches
module HT = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module L = FStar.List.Tot
module CL = TLS13.ConnectionLog

private let server_seed (d:B.bytes_of_len 128) : s:C.x25519_private{s == CL.raw_slice d 32 64} =
  CL.raw_slice d 32 64

let uses (h:I.handle) (s:C.secret) (st:CS.connection_state) =
  let hs = st.cs_model.model_handshake in
  R.connection_state_consistent st /\ active st /\ Some? hs.hs_keys.ks_shared_secret /\
    Some? hs.hs_keys.ks_server_handshake_traffic /\ Addr.address hs == Some h ==>
      (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret == s

private let uniform (x y:C.x25519_private) (hello:B.bytes) :
  Lemma (exists (s:C.secret). forall st. uses (address (pub x) (pub y) hello) s st) =
  C.lemma_x25519_shared_accepts x y;
  let s = K.server_handshake_traffic_secret (K.handshake_secret (K.early_secret B.empty)
    (Some?.v (C.x25519_shared x (pub y)))) (C.sha256 hello) in
  let h = address (pub x) (pub y) hello in
  let one (st:CS.connection_state) : Lemma (uses h s st) =
    let hs = st.cs_model.model_handshake in
    if R.connection_state_consistent st /\ active st /\ Some? hs.hs_keys.ks_shared_secret /\
      Some? hs.hs_keys.ks_server_handshake_traffic /\ Addr.address hs == Some h then traffic x y hello st in
  FStar.Classical.forall_intro one;
  introduce exists (k:C.secret). forall st. uses h k st with s and ()

let ordered (r:Cut.cut CS.connection_state) (client:N.sid{Pair.ordered r client})
  : Lemma (let h = Some?.v (Addr.report_address r) in exists (s:C.secret). forall st. uses h s st) =
  let h = Some?.v (Addr.report_address r) in let v = Some?.v (SO.stored r.after) in
  eliminate exists later server mid startup past sid (src:Src.source) (op:HT.step) (d:B.bytes_of_len 128) out.
    r.prior == L.append later (server::L.append mid (startup::past)) /\
    r.intended == Some (src.cred.verification_point <: N.point) /\ HR.matches sid op server /\
    HT.valid src.cred.identity src.cred.scalar op /\ op.action == HT.Flight BH.ServerFlightOk d out /\
    HR.emitted server == Some {HR.handle=h;side=N.Server;sid} /\ HR.replay (L.append mid (startup::past)) h == None /\
    SO.at client v startup /\ Pair.derives v d op h with (
      let x = Some?.v v.start_client_key_share_private in
      let hello = Some?.v (Corr.transcript_checkpoint_bytes Id.TH_SH op.after.cs_model.model_handshake) in
      uniform x (server_seed d) hello)

module Rep = Atlas.KeySchedule.ActiveFirstReport
module Obs = Atlas.KeySchedule.ActiveCutObservation

let reported (r:Cut.cut CS.connection_state) (client:N.sid{Pair.ordered r client}) (msg:B.bytes) (tag:C.digest32)
  : Lemma (requires Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg tag))
    (ensures Some? r.observed /\ (forall st. uses (Some?.v (Addr.report_address r)) (Some?.v r.observed).server_hs st)) =
  Addr.identifies r msg tag;
  ordered r client;
  let h = Some?.v (Addr.report_address r) in
  eliminate exists (s:C.secret). forall st. uses h s st with (
    eliminate exists st. Addr.representative r st with (
      assert (uses h s st);
      assert (s == (Some?.v r.observed).server_hs)))
