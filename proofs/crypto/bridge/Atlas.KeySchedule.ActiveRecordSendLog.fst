module Atlas.KeySchedule.ActiveRecordSendLog

module Send = Atlas.KeySchedule.ActiveRecordCommit
module Open = Atlas.KeySchedule.ActiveRecordOpening
module Nonce = Atlas.KeySchedule.ActiveRecordNonce
module Canon = TLS13.Spec.StateMachine.Canonical
module S = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module T = TLS13.Types
module L = FStar.List.Tot

let prior (a:C.aead_alg) (k:C.aead_key a) (iv:C.aead_nonce) (next:nat) (log:list Open.entry) =
  forall (e:Open.entry). L.mem e log ==> Open.authentic a k e /\
    (exists (s:Nonce.sequence). s < next /\ e.packet.nonce == C.tls13_record_nonce iv s)

let message (op:Send.attempt{not (Send.Refused? op)}) = match op with
  | Send.Data bytes wire -> M.TlsApplicationData bytes,wire
  | Send.Close wire -> M.TlsAlert T.Close_notify,wire

let record (st:S.connection_state) (op:Send.attempt{Send.allowed st op /\ not (Send.Refused? op)})
  (key:C.aead_key (Send.writer st).alg{(Send.writer st).key == Some key})
  (iv:C.aead_nonce{(Send.writer st).static_iv == Some iv}) :
  GTot (e:Open.entry{Open.authentic (Send.writer st).alg key e /\
    e.packet.nonce == C.tls13_record_nonce iv (Send.writer st).seq /\
    (let msg,wire = message op in e.inner == Canon.sent_tls_inner_plaintext_fragment msg /\
      W.parse_record wire == Some (T.Application_data,e.packet.ciphertext,B.length wire) /\
      e.packet.aad == Canon.record_header_aad wire)}) =
  Send.wire_image st op;
  let msg,wire = message op in let w = Send.writer st in
  (match op with
   | Send.Data bytes _ -> W.lemma_serialize_tls_message_application_data bytes; assert (B.length bytes <= 16384)
   | Send.Close _ ->
     W.lemma_serialize_tls_message_close_notify ();
     TLS13.Wire.Generated.Alert.alert_bytesize_eqn {TLS13.Wire.Generated.Alert.level=TLS13.Wire.Generated.AlertLevel.Fatal;
       description=T.Close_notify});
  assert (Send.sealed st msg wire);
  let Some (_,ct,_) = W.parse_record wire in
  let inner = Canon.sent_tls_inner_plaintext_fragment msg in
  let typ,frag = W.serialize_tls_message msg in
  TLS13.Wire.Spec.Reveal.Record.lemma_serialize_plaintext_reveal {M.content_type=typ;fragment=frag};
  assert (B.length frag <= 16384);
  assert (B.length inner <= C.aead_max_len);
  assert (B.length (Canon.record_header_aad wire) <= 5);
  {Open.packet=Open.packet_at iv w.seq wire ct;inner}

// Update at the local commit, not when the transport finishes delivering wire.
let commit (st:S.connection_state) (op:Send.attempt{Send.allowed st op})
  (key:C.aead_key (Send.writer st).alg{(Send.writer st).key == Some key})
  (iv:C.aead_nonce{(Send.writer st).static_iv == Some iv})
  (log:list Open.entry{prior (Send.writer st).alg key iv (Send.writer st).seq log}) :
  GTot (out:list Open.entry{let w = Send.writer st in let v = Send.writer (Send.committed st op) in
    v.alg == w.alg /\ v.key == Some key /\ v.static_iv == Some iv /\ prior w.alg key iv v.seq out /\
    (if Send.Refused? op then out == log else
      let e = record st op key iv in out == e::log /\ (forall (old:Open.entry). L.mem old log ==> old.packet.nonce <> e.packet.nonce))}) =
  match op with | Send.Refused -> log | _ ->
    let w = Send.writer st in let v = Send.writer (Send.committed st op) in
    (match op with | Send.Data _ _ | Send.Close _ -> assert (v.seq == w.seq+1 /\ FStar.UInt64.fits v.seq));
    let e = record st op key iv in
    introduce exists (s:Nonce.sequence). s < v.seq /\ e.packet.nonce == C.tls13_record_nonce iv s with w.seq and ();
    let old (x:Open.entry{L.mem x log}) : Lemma (Open.authentic w.alg key x /\ x.packet.nonce <> e.packet.nonce /\
        (exists (s:Nonce.sequence). s < v.seq /\ x.packet.nonce == C.tls13_record_nonce iv s)) =
      assert (Open.authentic w.alg key x /\ (exists (s:Nonce.sequence). s < w.seq /\ x.packet.nonce == C.tls13_record_nonce iv s));
      eliminate exists (s:Nonce.sequence). s < w.seq /\ x.packet.nonce == C.tls13_record_nonce iv s with (
        if x.packet.nonce = e.packet.nonce then Nonce.injective iv s w.seq;
        introduce exists (i:Nonce.sequence). i < v.seq /\ x.packet.nonce == C.tls13_record_nonce iv i with s and ()) in
    introduce forall (x:Open.entry). L.mem x log ==> Open.authentic w.alg key x /\ x.packet.nonce <> e.packet.nonce /\
      (exists (s:Nonce.sequence). s < v.seq /\ x.packet.nonce == C.tls13_record_nonce iv s)
    with (if L.mem x log then old x);
    e::log

// Between key changes the receiver cannot authenticate the same logged
// packet at two sequence numbers, even if the attacker reorders the wire.
let accepted (sender receiver:S.connection_state)
  (key:C.aead_key (Send.writer sender).alg)
  (iv:C.aead_nonce{(Send.writer sender).static_iv == Some iv})
  (log:list Open.entry{prior (Send.writer sender).alg key iv (Send.writer sender).seq log})
  (msg:M.tls_message) (wire ct:B.bytes) :
  Lemma (requires (let w = Open.reader receiver in w.alg == (Send.writer sender).alg /\
      w.key == Some key /\ w.static_iv == Some iv /\ FStar.UInt64.fits w.seq) /\
    Canon.received_single_protected_message_decode receiver.cs_model msg wire /\
    W.parse_record_wire wire == Some (T.Application_data,ct,B.length wire))
    (ensures (let w = Open.reader receiver in let p = Open.packet_at iv w.seq wire ct in
      match Open.lookup p log with
      | None -> (forall (e:Open.entry). L.mem e log ==> e.packet <> p) /\ Some? (C.aead_open w.alg key p.nonce p.aad ct)
      | Some e -> L.mem e log /\ Open.decoded msg e.inner /\ w.seq < (Send.writer sender).seq /\
        (forall (other:Nonce.sequence). other <> w.seq ==> Open.packet_at iv other wire ct <> e.packet))) =
  let w = Open.reader receiver in let p = Open.packet_at iv w.seq wire ct in
  Open.origin receiver msg wire ct key iv log;
  match Open.lookup p log with | None -> () | Some e ->
    assert (L.mem e log /\ e.packet == p);
    eliminate exists (s:Nonce.sequence). s < (Send.writer sender).seq /\ e.packet.nonce == C.tls13_record_nonce iv s
      with (Nonce.injective iv s w.seq);
    introduce forall (other:Nonce.sequence). other <> w.seq ==> Open.packet_at iv other wire ct <> e.packet
      with (if Open.packet_at iv other wire ct = e.packet then Nonce.injective iv other w.seq)
