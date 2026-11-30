module Atlas.KeySchedule.ActiveWaitingIssue

// A protected network read issued while the client waits for the server
// Finished (CertificateVerify verified) either records exactly one
// acceptance, the native mark of the pre-read handshake through the
// successor transcript, or leaves the connection unaccepted. The read path
// may buffer, ignore a CCS, or fail before a later drain verifies the tag;
// none of these touches the fields the mark depends on.

open FStar.List.Tot
module P = Atlas.KeySchedule.ActiveClientProtectedDrain
module F = Atlas.KeySchedule.ActiveClientDirectFinished
module PR = Atlas.KeySchedule.ActiveProtectedRecordStep
module A = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module Prod = Atlas.KeySchedule.ActiveProductionLaw
module IL = Atlas.KeySchedule.ActiveInstallLaw
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module I = Atlas.KeySchedule.ClientInput
module X = Atlas.KeySchedule.Encoding
module In = Atlas.KeySchedule.ActiveClientIngress
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module FIFO = Atlas.KeySchedule.ActiveReadSchedule
module Open = Atlas.KeySchedule.ActiveProtectedOpening
module N = Atlas.KeySchedule.ActiveHandshake
module M = TLS13.Messages
module T = TLS13.Types
module S = TLS13.Spec.StateMachine
module W = TLS13.Wire.Spec
module B = TLS13.Bytes
module CT = TLS13.Impl.Client.Types

let waiting = S.ControlHandshaking S.HsCertificateVerifyVerified
let accepted = S.ControlHandshaking S.HsServerFinishedVerified

// The fields of the connection the acceptance mark and the finished shape
// depend on.
let same (st mid:S.connection_state) : prop =
  let h0 = st.cs_model.model_handshake in let h1 = mid.cs_model.model_handshake in
  mid.cs_model.model_control == st.cs_model.model_control /\
  mid.cs_model.model_record.S.record_write == st.cs_model.model_record.S.record_write /\
  h1.S.hs_keys == h0.S.hs_keys /\ h1.S.hs_validated_peer == h0.S.hs_validated_peer /\
  h1.S.hs_client_hello == h0.S.hs_client_hello /\ h1.S.hs_server_hello == h0.S.hs_server_hello /\
  h1.S.hs_certificate_verify == h0.S.hs_certificate_verify /\ h1.S.hs_client_finished == h0.S.hs_client_finished /\
  Prod.hello h1 == Prod.hello h0

let mark_same (#n #bound:nat) (tab:IL.tables n) (decode:A.decoder bound)
  (h0:S.handshake_state{Prod.bounded n h0 /\ Some? h0.hs_keys.ks_master_secret /\
    (match h0.hs_validated_peer with | Some p -> B.length p.TLS13.X509.Spec.leaf_public_key <= bound | None -> True)})
  (h1:S.handshake_state{Prod.bounded n h1 /\ Some? h1.hs_keys.ks_master_secret /\
    (match h1.hs_validated_peer with | Some p -> B.length p.TLS13.X509.Spec.leaf_public_key <= bound | None -> True)})
  (t:B.bytes{B.length t <= n}) :
  Lemma (requires h1.S.hs_keys == h0.S.hs_keys /\ h1.S.hs_validated_peer == h0.S.hs_validated_peer /\
      h1.S.hs_client_hello == h0.S.hs_client_hello /\ h1.S.hs_server_hello == h0.S.hs_server_hello /\
      h1.S.hs_certificate_verify == h0.S.hs_certificate_verify /\ Prod.hello h1 == Prod.hello h0)
    (ensures A.mark tab decode h0 t == A.mark tab decode h1 t) =
  assert (S.negotiated_aead_alg h0 == S.negotiated_aead_alg h1);
  assert (forall p. Prod.observation tab p h0 t == Prod.observation tab p h1 t)
    by (FStar.Tactics.norm [delta_only [`%Prod.observation]; iota; zeta]; FStar.Tactics.smt ());
  assert (A.mark tab decode h0 t == A.mark tab decode h1 t)
    by (FStar.Tactics.norm [delta_only [`%A.mark]; iota; zeta]; FStar.Tactics.smt ())

// The path a direct Finished record takes through `F.issue`.
let direct_finished (how:Rd.decision) (wire:B.bytes) : bool =
  match how with
  | Rd.Direct count pt (Some (M.TlsHandshake (M.Finished _))) -> pt.content_type = T.Handshake && count <= B.length wire
  | _ -> false

private let handshake_type (ct:T.content_type) (frag:B.bytes) :
  Lemma (requires (match W.parse_tls_message ct frag with | Some (M.TlsHandshake _) -> True | _ -> False))
    (ensures ct == T.Handshake) =
  match ct with
  | T.Handshake -> ()
  | T.Alert -> TLS13.Wire.Spec.Reveal.Alert.lemma_ptm_alert frag
  | T.Change_cipher_spec -> TLS13.Wire.Spec.Reveal.Record.lemma_ptm_change_cipher_spec frag
  | T.Application_data -> TLS13.Wire.Spec.Reveal.Record.lemma_ptm_application_data frag
  | T.Invalid -> W.lemma_parse_tls_message_invalid_none frag

#push-options "--z3rlimit 80 --fuel 1 --ifuel 2"
let stepped (#n #leaf:nat) (f:P.tools n leaf)
  (st:S.connection_state{P.selected n leaf st /\ st.cs_model.model_control == waiting})
  (op:Rd.opener{Rd.opens In.capacity st.cs_model.model_record.record_read op}) (wire:PR.pending) :
  Lemma (requires not (direct_finished (Rd.choose op (P.gate f st) (I.structural st)
      st.cs_model.model_record.record_read.seq (G.project st.cs_model) (X.from_bytes wire)) wire))
    (ensures (let _,_,mid = PR.step f st op wire in
      S.ControlFailed? mid.cs_model.model_control \/ same st mid)) =
  let x = X.from_bytes wire in X.bytes_inverse wire;
  let g = P.gate f st in let r = st.cs_model.model_record.record_read in let b = G.project st.cs_model in
  assert (op x == Rd.opening r wire);
  match op x with
  | None -> ()
  | Some (count,prot,pt,info,parsed) ->
    (match W.parse_record_wire wire with | Some (_,_,_) -> () | None -> false_elim ());
    assert (info == G.syntax_spec pt.fragment /\ parsed == W.parse_tls_message pt.content_type pt.fragment);
    match G.route_info info g (I.structural st) r.seq b prot pt with
    | G.Direct ->
      (match parsed with
       | Some (M.TlsHandshake msg) ->
         handshake_type pt.content_type pt.fragment;
         eliminate forall m k. g m k <==> TLS13.Impl.Handle.Handshake.protected_receive_ready st m k
           with msg (B.length pt.fragment)
       | _ -> ())
    | G.Buffer -> ()
    | G.Head msg k ->
      eliminate forall m j. g m j <==> TLS13.Impl.Handle.Handshake.protected_receive_ready st m j with msg k
#pop-options

private let direct_none (#n #leaf:nat) (f:P.tools n leaf) (decode:Open.family) (width:nat -> nat)
  (ep:E.local{F.enabled n leaf ep}) (bs:B.bytes) (cap:nat) :
  Lemma (requires None? (F.issue f decode width ep bs cap))
    (ensures (let st = ep.conn in let E.Client (K.Read ticks) = ep.pc in
      let fifo = FIFO.receive bs ep.physical ep.ahead In.capacity ticks width in
      let r = st.cs_model.model_record.record_read in
      fifo.left <> 0 /\ not (direct_finished (Rd.choose (decode r) (P.gate f st) (I.structural st) r.seq
        (G.project st.cs_model) (X.from_bytes fifo.buffered)) fifo.buffered))) =
  let st = ep.conn in let E.Client (K.Read ticks) = ep.pc in
  let fifo = FIFO.receive bs ep.physical ep.ahead In.capacity ticks width in
  let r = st.cs_model.model_record.record_read in
  let how = Rd.choose (decode r) (P.gate f st) (I.structural st) r.seq (G.project st.cs_model) (X.from_bytes fifo.buffered) in
  F.exhausted f decode width ticks ep bs cap;
  match how with
  | Rd.Direct count pt (Some (M.TlsHandshake (M.Finished tag))) ->
    if pt.content_type = T.Handshake && count <= B.length fifo.buffered then
      F.handled f decode width ep bs cap count tag pt
  | _ -> ()

// The exact acceptance law of a waiting network read.
#push-options "--z3rlimit 120 --fuel 1 --ifuel 2"
let issued (#n #leaf:nat) (f:P.tools n leaf) (decode:Open.family) (width:nat -> nat)
  (ep:E.local{F.enabled n leaf ep /\ ep.conn.cs_model.model_control == waiting}) (bs:B.bytes) (cap:nat) :
  Lemma (match PR.issue f decode width ep bs cap with None -> True | Some q ->
    let after = q.N.local'.E.conn in let t = after.cs_model.model_handshake.hs_transcript in
    (Cons? q.N.milestones ==> B.length t <= n /\
      q.N.milestones == [A.mark f.installs f.point ep.conn.cs_model.model_handshake t] /\ P.finished_shape ep.conn after) /\
    (Nil? q.N.milestones ==> ~(after.cs_model.model_control == accepted))) =
  let st = ep.conn in let E.Client (K.Read ticks) = ep.pc in
  let fifo = FIFO.receive bs ep.physical ep.ahead In.capacity ticks width in
  let r = st.cs_model.model_record.record_read in let op = decode r in let wire = fifo.buffered in
  match F.issue f decode width ep bs cap with
  | Some q -> ()
  | None ->
    direct_none f decode width ep bs cap;
    stepped f st op wire;
    let code,used,mid = PR.step f st op wire in
    if P.selected n leaf mid then (
      let after,marks = P.run f mid in
      if Cons? marks then
        mark_same f.installs f.point st.cs_model.model_handshake mid.cs_model.model_handshake
          after.cs_model.model_handshake.hs_transcript)
#pop-options
