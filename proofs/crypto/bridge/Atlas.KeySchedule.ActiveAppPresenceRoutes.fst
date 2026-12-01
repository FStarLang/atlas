module Atlas.KeySchedule.ActiveAppPresenceRoutes

// The refresh routing premise of `ActiveAppPresenceKeeps` holds natively:
// for a gated server session, every ServerHello the selected Core flight can
// issue, for any server randomness and any server share, has a transcript
// within the bound that the Core parser reads with the session's (attacker-
// chosen) client share and the issued server share.

module L = Atlas.KeySchedule.ActiveAppPresenceLeaves
module K = Atlas.KeySchedule.ActiveAppPresenceKeeps
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module FP = Atlas.KeySchedule.ActiveAppFlightPlan
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Registry = Atlas.KeySchedule.ActiveRefreshInterpreter
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module H = Atlas.KeySchedule.ActivePairHello
module PC = Atlas.KeySchedule.ActivePairCheckpoint
module SH = Atlas.KeySchedule.ServerHello
module CP = Atlas.KeySchedule.Checkpoints
module T = Atlas.KeySchedule.Transcript
module Plan = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module Write = Atlas.KeySchedule.ActiveServerHelloWrite
module Bound = TLS13.Impl.ConnectionState.Bounds
module Sentinel = TLS13.Wire.Generated.ServerHello_body
module R = TLS13.Spec.StateMachine.Reachability
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module B = TLS13.Bytes
module Cr = TLS13.Crypto.Spec
module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1 --z3rlimit 40"

// `ActivePairCheckpoint.authorizes` for an arbitrary selected client share.
let authorizes (st:CS.connection_state) (peer:Cr.x25519_public) (r pk:Cr.secret)
  (parse:TLS.Check.transcript{T.agrees Bound.max_transcript_len parse}) :
  Lemma (requires R.connection_state_consistent st /\ st.cs_model.model_config.config_role == CS.ServerEndpoint /\
    st.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived /\ H.peer_selected st peer /\
    Write.ready st /\ Write.send_room st /\ r <> Sentinel.serverHello_body_cst)
    (ensures (let raw = (H.produce (H.header_of st) r pk).transcript in
      let bytes = Enc.from_bytes raw in B.length raw <= Bound.max_transcript_len /\
      Plan.compatible parse (DH.encode peer) (DH.encode pk) bytes bytes)) =
  PC.before st;
  Atlas.KeySchedule.ActiveServerOffer.reachable st;
  let hdr = H.header_of st in let ch = Some?.v st.cs_model.model_handshake.hs_client_hello in
  let sh = SH.message r pk hdr.H.session_id hdr.H.suite in
  TLS13.Impl.ConnectionState.Model.lemma_server_selected_suite_supported st;
  SH.constructed r pk hdr.H.session_id hdr.H.suite; SH.length r pk hdr.H.session_id hdr.H.suite;
  let raw = (H.produce hdr r pk).transcript in
  assert (hdr.H.prior == W.serialize_handshake (M.ClientHello ch));
  assert (raw == B.append hdr.H.prior (W.serialize_handshake (M.ServerHello sh)));
  CP.hello_prefix ch sh B.empty; FStar.Seq.lemma_eq_elim B.empty FStar.Seq.empty; FStar.Seq.append_empty_r raw;
  assert (B.append raw B.empty == raw);
  assert (T.hellos raw == Some (ch,sh));
  Enc.bytes_inverse raw;
  assert (B.length raw <= Bound.max_transcript_len);
  assert (T.shares raw == Some (TLS.Handles.dh_handle (DH.encode peer) (DH.encode pk)))

module Mixed = Atlas.KeySchedule.ActiveMixedRefresh

// One issued ServerHello from the selected flight of a ready endpoint.
let issued (#src:Atlas.KeySchedule.ActiveAuthBranches.source) (#fuel:pos) (ep:Mixed.endpoint src fuel)
  (codec:Atlas.KeySchedule.ActiveClassicalFlight.functions) (parse:TLS.Check.transcript) (limit:nat)
  (xs:list Registry.leaf) (dh:Atlas.KeySchedule.X25519.functions) (p:FP.selection) (opened:bool) (cap:nat)
  (seed:Cr.x25519_private) (r:Atlas.KeySchedule.ActiveFocusedRefresh.nonce) :
  Lemma (requires I.gate xs ep /\ FP.aligned p.FP.flight ep.Ep.conn /\ FP.peer p.FP.flight == Some p.FP.pk /\
      Some? ep.Ep.conn.cs_model.model_config.config_server /\
      Bound.max_transcript_len <= limit /\ T.agrees limit parse)
    (ensures L.routed parse limit p.FP.pk opened
      (Flight.finish (FP.build codec p.FP.flight) (Flight.probe dh p.FP.pk) (FP.room p.FP.flight) cap p.FP.ticks r (Slot.key dh seed))) =
  let conn = ep.Ep.conn in
  FP.selected codec p.FP.flight conn p.FP.pk ();
  let pk = dh.Atlas.KeySchedule.X25519.public seed in
  DH.roundtrip pk;
  let ready = Flight.probe dh p.FP.pk in let room = FP.room p.FP.flight in
  if ready && room && r <> Sentinel.serverHello_body_cst then begin
    assert (Write.ready conn);
    authorizes conn p.FP.pk r pk parse
  end

module Chain = Atlas.KeySchedule.ActiveSessionChain
module Q = Atlas.KeySchedule.ActiveAppQuiet
module TT = Atlas.KeySchedule.ActiveChronology
module WR = Atlas.KeySchedule.ActiveAppWriterReplay

// Every turn of a tracked aligned state meets the refresh routing premise.
let refreshing (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (e:C.setup) (limit:nat{Bound.max_transcript_len <= limit /\ T.agrees limit e.C.parse})
  (z:F.aligned e{I.tracks pub clock f.End.reader (fst (fst z)).TT.world})
  (a:N.action{CW.enabled e (F.control e z) a}) :
  Lemma (K.refreshing pub clock f.End.reader (Registry.leaves (Alias.directory bs)) e f.End.hello limit (F.control e z) a) =
  match a with
  | N.Drive id offered cap ->
    let s = F.control e z in let st = fst (fst z) in let w = st.TT.world in
    let d = Alias.directory bs in let xs = Registry.leaves d in
    if I.eligible_refresh pub clock f.End.reader xs s id then
    (match FP.select id s.F.base.C.arrivals with | None -> () | Some p ->
      let Some v = I.replay pub clock f.End.reader id s.F.base.C.log in
      assert (I.agrees (Some v) (w.N.at id)); let Some c = w.N.at id in
      Q.decide e.C.limits e.C.kernel w (Q.replay e.C.limits w.N.public_log) a;
      assert (Chain.slot w st.TT.past id); FP.current w st.TT.past id c p;
      I.exact_gate d v.I.ep; let (|src,ep|) = I.source keys bs v p.FP.ticks in
      let opened = Some? (WR.begin_flight xs v) in
      let each (seed:Cr.x25519_private) (r:Atlas.KeySchedule.ActiveFocusedRefresh.nonce) :
        Lemma (L.routed e.C.parse limit p.FP.pk opened
          (Flight.finish (FP.build f.End.hello p.FP.flight) (Flight.probe e.C.dh p.FP.pk) (FP.room p.FP.flight) cap p.FP.ticks r (Slot.key e.C.dh seed))) =
        issued ep f.End.hello e.C.parse limit xs e.C.dh p opened cap seed r in
      FStar.Classical.forall_intro_2 each)
  | _ -> ()
