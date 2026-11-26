module Atlas.KeySchedule.ActiveRecordIntegrityCommit

module I = Atlas.KeySchedule.ActiveRecordIntegrityGame
module O = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module P = Atlas.KeySchedule.ActiveRecordOpening
module J = Atlas.KeySchedule.ActiveRecordSendLog
module S = Atlas.KeySchedule.ActiveRecordCommit
module D = SSProve.Distribution
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Canon = TLS13.Spec.StateMachine.Canonical
module W = TLS13.Wire.Spec
module L = FStar.List.Tot

private let rec unused (log:list P.entry) (nonce:C.aead_nonce) :
  Lemma (requires forall (e:P.entry). L.mem e log ==> e.packet.nonce <> nonce)
    (ensures not (I.used nonce log)) (decreases log) =
  match log with | [] -> () | _::tl -> unused tl nonce

let request (e:P.entry{B.length e.packet.aad <= C.aead_max_len /\ B.length e.inner <= C.aead_max_len}) : O.req =
  {nonce=e.packet.nonce;aad=e.packet.aad;msg=e.inner}

let seal (st:CS.connection_state) (op:S.attempt{S.allowed st op /\ not (S.Refused? op)})
  (key:C.aead_key (S.writer st).alg{(S.writer st).key == Some key})
  (iv:C.aead_nonce{(S.writer st).static_iv == Some iv})
  (f:O.primitive (S.writer st).alg key)
  (log:list P.entry{J.prior (S.writer st).alg key iv (S.writer st).seq log}) :
  Lemma (let e = J.record st op key iv in let r = request e in
    O.handler f r log == D.Return (e.packet.ciphertext,J.commit st op key iv log)) =
  let e = J.record st op key iv in let r = request e in
  let out = J.commit st op key iv log in unused log e.packet.nonce;
  assert (P.authentic (S.writer st).alg key e /\ O.entry r (f r) == e)

let refused (st:CS.connection_state)
  (key:C.aead_key (S.writer st).alg{(S.writer st).key == Some key})
  (iv:C.aead_nonce{(S.writer st).static_iv == Some iv})
  (log:list P.entry{J.prior (S.writer st).alg key iv (S.writer st).seq log}) :
  Lemma (J.commit st S.Refused key iv log == log) = ()

let open_fresh (sender receiver:CS.connection_state)
  (key:C.aead_key (S.writer sender).alg) (iv:C.aead_nonce{(S.writer sender).static_iv == Some iv})
  (log:list P.entry{J.prior (S.writer sender).alg key iv (S.writer sender).seq log})
  (msg:TLS13.Messages.tls_message) (wire ct:B.bytes) :
  Lemma (requires (let rd = P.reader receiver in rd.alg == (S.writer sender).alg /\ rd.key == Some key /\
      rd.static_iv == Some iv /\ FStar.UInt64.fits rd.seq) /\
    Canon.received_single_protected_message_decode receiver.cs_model msg wire /\
    W.parse_record_wire wire == Some (TLS13.Types.Application_data,ct,B.length wire))
    (ensures (let p = P.packet_at iv (P.reader receiver).seq wire ct in
      match P.lookup p log with | Some e -> P.decoded msg e.inner
      | None -> O.valid (S.writer sender).alg key (Some p,log))) =
  J.accepted sender receiver key iv log msg wire ct
