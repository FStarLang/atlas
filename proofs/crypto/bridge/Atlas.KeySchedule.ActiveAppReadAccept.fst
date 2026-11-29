module Atlas.KeySchedule.ActiveAppReadAccept

// The controller's prediction of the acceptance event that the client's
// verification of the server Finished records. The prediction uses public
// data the controller already holds: the anchored ServerHello cursor
// (ServerHello and the client's offered X25519 share), the client's pre-drain
// reader view (validated leaf and CertificateVerify), and the successor
// transcript. It uses no secret, agreement record or cache entry. `agree`
// shows that it equals the native label ActiveAppClientTicket.label of the
// client's handshake state, and `event` that it equals the journal event of
// the accepting drive.

module A = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module Ticket = Atlas.KeySchedule.ActiveAppClientTicket
module RL = Atlas.KeySchedule.ActiveAppReadLocal
module RS = Atlas.KeySchedule.ActiveAppReadSim
module Keyed = Atlas.KeySchedule.ActiveAppClientKeyed
module View = Atlas.KeySchedule.ActivePairReceiveState
module CI = Atlas.KeySchedule.ClientInput
module W = Atlas.KeySchedule.ActivePairOfferWait
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Steps = Atlas.KeySchedule.ActivePairOfferSteps
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module HS = Atlas.KeySchedule.ActiveClientHelloStable
module Linked = Atlas.KeySchedule.ActiveAcceptedStart
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module Cut = Atlas.KeySchedule.ActiveCut
module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module S = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module Sem = TLS13.Wire.Semantics
module Reach = TLS13.Spec.StateMachine.Reachability
module B = TLS13.Bytes

let leaf_point (#bound:nat) (decode:A.decoder bound) (pre:View.projection) : option N.point =
  if pre.View.meta.CI.peer_validated then
    match RL.leaf_of pre with
    | Some leaf -> if B.length leaf <= bound then decode leaf else None
    | None -> None
  else None

let verdict (#bound:nat) (decode:A.decoder bound) (x:W.local) (pre:View.projection) (through:B.bytes) : J.verification =
  match x.W.progress with
  | W.Received sh _ _ offer ->
    (match leaf_point decode pre,pre.View.evidence.View.signature with
     | Some p,Some cv ->
       (match S.server_hello_kex sh,Sem.serverHello_cipher_suite sh with
        | Some (|g,server|),Some _ ->
          if g = C.KexX25519 && Sem.certificateVerify_scheme cv = TLS13.Types.Ecdsa_secp256r1_sha256 &&
             Atlas.KeySchedule.Transcript.server_mode sh = Some (TLS.Check.WithoutPSK TLS.Types.SHA256)
          then J.InProfile p (Pick.transcript_addresses offer.S.start_client_key_share_public server through) else J.Outside
        | _ -> J.Outside)
     | _ -> J.Outside)
  | _ -> J.Outside

#push-options "--z3rlimit 80"
let agree (#bound:nat) (decode:A.decoder bound) (p:U.profile) (x:W.local) (ep:EP.local) (through:B.bytes) :
  Lemma (requires (let h = ep.EP.conn.S.cs_model.S.model_handshake in
      Keyed.anchored p x ep /\ Reach.connection_state_consistent ep.EP.conn /\
      Some? h.S.hs_keys.S.ks_handshake_secret /\
      (match h.S.hs_validated_peer with | Some v -> B.length v.TLS13.X509.Spec.leaf_public_key <= bound | None -> True)))
    (ensures Ticket.label decode ep.EP.conn.S.cs_model.S.model_handshake through ==
      verdict decode x (View.view ep.EP.conn) through) =
  let h = ep.EP.conn.S.cs_model.S.model_handshake in
  let W.Received sh raw ticks off = x.W.progress in
  eliminate exists (c0:EP.local). U.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.EP.conn.S.cs_model ep.EP.conn.S.cs_model
  with (
    let h0 = c0.EP.conn.S.cs_model.S.model_handshake in
    assert (Steps.current x.W.progress == Some off);
    assert (Steps.aligned p.U.cfg (FStar.SizeT.v p.U.network) x c0);
    assert (h0.S.hs_server_hello == Some sh);
    assert (h.S.hs_server_hello == Some sh /\ h.S.hs_start == h0.S.hs_start);
    assert (Some? h0.S.hs_client_hello);
    let Some s = h.S.hs_start in
    assert (s.S.start_client_key_share_public == off.S.start_client_key_share_public);
    Linked.reachable ep.EP.conn;
    let Some ch = h.S.hs_client_hello in
    assert (S.client_hello_matches_start s ch);
    assert (S.client_hello_kex ch C.KexX25519 == Some off.S.start_client_key_share_public);
    (match h.S.hs_validated_peer with Some _ -> RL.leaf_key ep | None -> ()))
#pop-options
