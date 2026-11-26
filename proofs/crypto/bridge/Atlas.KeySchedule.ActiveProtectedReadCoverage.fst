module Atlas.KeySchedule.ActiveProtectedReadCoverage

module Read = Atlas.KeySchedule.ActiveProtectedRecordStep
module F = Atlas.KeySchedule.ActiveClientDirectFinished
module P = Atlas.KeySchedule.ActiveClientProtectedDrain
module Rd = Atlas.KeySchedule.ActiveClientRecord
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Open = Atlas.KeySchedule.ActiveProtectedOpening
module G = Atlas.KeySchedule.ActiveFragment
module K = Atlas.KeySchedule.ActiveClientClock
module FIFO = Atlas.KeySchedule.ActiveReadSchedule
module In = Atlas.KeySchedule.ActiveClientIngress
module X = Atlas.KeySchedule.Encoding
module I = Atlas.KeySchedule.ClientInput
module S = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module T = TLS13.Types
module CT = TLS13.Impl.Client.Types
module Bound = TLS13.Impl.ConnectionState.Bounds

let covered (n leaf:nat) (st:S.connection_state) =
  P.selected n leaf st \/ S.ControlFailed? st.cs_model.model_control

private let payload (#n #leaf:nat) (f:P.tools n leaf) (st:S.connection_state{P.selected n leaf st})
  (msg:M.handshake_msg{Read.nonfinal msg}) (body:B.bytes{body == W.serialize_handshake msg /\
    TLS13.Impl.Handle.Handshake.protected_receive_ready st msg (B.length body)}) :
  Lemma (requires Bound.max_transcript_len + 36 <= n)
    (ensures (let model = Read.message f st msg body in P.selected n leaf {st with S.cs_model=model} /\
      (forall (b:B.bytes) (k:nat). P.selected n leaf {st with S.cs_model=S.set_pending_protected_handshake model b k}))) =
  match msg with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ -> () | _ -> false_elim ()

private let direct (#n #leaf:nat) (f:P.tools n leaf) (st:S.connection_state{P.selected n leaf st})
  (pt:M.plaintext) (parsed:option M.tls_message{parsed == W.parse_tls_message pt.content_type pt.fragment}) (raw:B.bytes) :
  Lemma (requires Bound.max_transcript_len + 36 <= n)
    (ensures (let _,mid = Read.direct f st pt parsed raw in covered n leaf mid \/
      (exists tag. parsed == Some (M.TlsHandshake (M.Finished tag)) /\ pt.content_type == T.Handshake))) =
  let g = P.gate f st in let len = B.length pt.fragment in
  match parsed with
  | Some (M.TlsHandshake msg) ->
    (match msg with
     | M.Finished tag ->
       (match pt.content_type with | T.Handshake -> ()
        | T.Alert -> TLS13.Wire.Spec.Reveal.Alert.lemma_ptm_alert pt.fragment
        | T.Change_cipher_spec -> TLS13.Wire.Spec.Reveal.Record.lemma_ptm_change_cipher_spec pt.fragment
        | T.Application_data -> TLS13.Wire.Spec.Reveal.Record.lemma_ptm_application_data pt.fragment
        | T.Invalid -> W.lemma_parse_tls_message_invalid_none pt.fragment);
       introduce exists t. parsed == Some (M.TlsHandshake (M.Finished t)) /\ pt.content_type == T.Handshake with tag and ()
     | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest -> ()
     | _ -> if g msg len then (
         eliminate forall m k. g m k <==> TLS13.Impl.Handle.Handshake.protected_receive_ready st m k with msg len;
         W.lemma_parse_tls_message_round_trip pt.content_type pt.fragment;
         (match msg with | M.EncryptedExtensions _ | M.Certificate _ | M.CertificateVerify _ -> () | _ -> false_elim ());
         payload f st msg pt.fragment))
  | Some (M.TlsAlert a) -> if a = T.Close_notify then () else ()
  | None | Some _ -> ()

let all_inputs (#n #leaf:nat) (f:P.tools n leaf) (decode:Open.family) (width:nat -> nat)
  (ep:E.local{F.enabled n leaf ep /\ E.reads ep}) (bs:B.bytes) (cap:nat) :
  Lemma (requires Bound.max_transcript_len + 36 <= n)
    (ensures Some? (Read.issue f decode width ep bs cap)) =
  let st = ep.conn in let E.Client (K.Read ticks) = ep.pc in
  let fifo = FIFO.receive bs ep.physical ep.ahead In.capacity ticks width in let wire = fifo.buffered in
  let r = st.cs_model.model_record.record_read in let g = P.gate f st in let op = decode r in
  let x = X.from_bytes wire in X.bytes_inverse wire;
  let code,used,mid = Read.step f st op wire in Read.handles f decode width ep bs cap;
  if fifo.left = 0 then F.exhausted f decode width ticks ep bs cap else (
    assert (op x == Rd.opening r wire);
    match op x with
    | None -> if Atlas.KeySchedule.ReadReplay.record_more x then () else ()
    | Some (count,prot,pt,info,parsed) ->
      (match W.parse_record_wire wire with | Some (_,_,_) -> () | None -> false_elim ());
      let raw = B.take count wire in
      match G.route_info info g (I.structural st) r.seq (G.project st.cs_model) prot pt with
      | G.Direct ->
        direct f st pt parsed raw;
        if not (covered n leaf mid) then
          eliminate exists tag. parsed == Some (M.TlsHandshake (M.Finished tag)) /\ pt.content_type == T.Handshake
            with (F.handled f decode width ep bs cap count tag pt)
      | G.Buffer -> assert (P.selected n leaf mid)
      | G.Head msg k ->
        (match info.prefix with | Some (_,_) -> () | None -> false_elim ());
        eliminate forall m j. g m j <==> TLS13.Impl.Handle.Handshake.protected_receive_ready st m j with msg k;
        Read.head_prefix pt.fragment msg k;
        payload f st msg (B.take k pt.fragment);
        assert (P.selected n leaf mid))
