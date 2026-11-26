module Atlas.KeySchedule.ActiveRecordDuplexCommit

module X = Atlas.KeySchedule.ActiveRecordDuplex
module K = Atlas.KeySchedule.ActiveRecordIntegrityCommit
module I = Atlas.KeySchedule.ActiveRecordIntegrityGame
module O = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module J = Atlas.KeySchedule.ActiveRecordSendLog
module P = Atlas.KeySchedule.ActiveRecordOpening
module S = Atlas.KeySchedule.ActiveRecordCommit
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Canon = TLS13.Spec.StateMachine.Canonical
module W = TLS13.Wire.Spec
module B = TLS13.Bytes

let send (st:CS.connection_state) (op:S.attempt{S.allowed st op /\ not (S.Refused? op)})
  (key:C.aead_key (S.writer st).alg{(S.writer st).key == Some key})
  (iv:C.aead_nonce{(S.writer st).static_iv == Some iv})
  (dir:bool) (logs:bool -> list P.entry)
  : Lemma (requires J.prior (S.writer st).alg key iv (S.writer st).seq (logs dir))
    (ensures (let a = (S.writer st).alg in let e = J.record st op key iv in let r = K.request e in
      let out,next = X.endpoint a (key,iv) false (I.Seal r.nonce r.aad r.msg) (logs dir) in
      out == Some e.packet.ciphertext /\
      X.update logs dir next dir == J.commit st op key iv (logs dir) /\
      X.update logs dir next (not dir) == logs (not dir))) =
  let a = (S.writer st).alg in let e = J.record st op key iv in let r = K.request e in
  let f = O.concrete a key in K.seal st op key iv f (logs dir);
  if I.used r.nonce (logs dir) then assert False

let receive (st:CS.connection_state) (key:C.aead_key (P.reader st).alg{(P.reader st).key == Some key})
  (iv:C.aead_nonce{(P.reader st).static_iv == Some iv})
  (msg:TLS13.Messages.tls_message) (wire ct:B.bytes) (log:list P.entry) :
  Lemma (requires Canon.received_single_protected_message_decode st.cs_model msg wire /\
    W.parse_record_wire wire == Some (TLS13.Types.Application_data,ct,B.length wire))
    (ensures (let rd = P.reader st in let pkt = P.packet_at iv rd.seq wire ct in
      let out,next = X.endpoint rd.alg (key,iv) false (I.Open pkt) log in
      next == log /\ (match out with | None -> False | Some inner -> P.decoded msg inner))) =
  P.acceptance st msg wire ct key iv
