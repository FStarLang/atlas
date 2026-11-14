module TLS13.Impl.Server.SignatureTrace

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module LT = TLS13.Impl.Server.LocalTrace
module SP = TLS13.Impl.Server.SignaturePreservation
module RT = TLS13.Crypto.RandomTrace
module L = FStar.List.Tot

noeq type origin = {
  operation: LT.step;
  prefix: RT.trace;
  suffix: RT.trace;
}

let establishes (identity secret:B.bytes) (after:CS.connection_state)
  (draws:RT.trace) (o:origin) : prop =
  LT.valid identity secret o.operation /\
  o.operation.LT.kind == ST.LocalSignCertificateVerify /\
  o.operation.LT.response.ST.status == ST.StepOk /\
  SP.same o.operation.LT.after after /\
  draws == L.append o.prefix (L.append o.operation.LT.entropy o.suffix)

let recorded (identity secret:B.bytes) (after:CS.connection_state) (draws:RT.trace) : prop =
  exists o. establishes identity secret after draws o

let source (identity secret:B.bytes) (before after:CS.connection_state) (draws:RT.trace) : prop =
  SP.same before after \/ recorded identity secret after draws

val from_journal (identity secret:B.bytes) (before after:CS.connection_state)
  (steps:list LT.step)
  : Lemma
      (requires LT.follows identity secret before after steps)
      (ensures source identity secret before after (LT.draws steps))

val extend (identity secret:B.bytes) (after:CS.connection_state)
  (draws prefix suffix:RT.trace)
  : Lemma
      (requires recorded identity secret after draws)
      (ensures recorded identity secret after (L.append prefix (L.append draws suffix)))

val frame (identity secret:B.bytes) (before after:CS.connection_state) (draws:RT.trace)
  : Lemma
      (requires recorded identity secret before draws /\ SP.same before after)
      (ensures recorded identity secret after draws)

val append (identity secret:B.bytes) (before middle after:CS.connection_state)
  (first rest:RT.trace)
  : Lemma
      (requires source identity secret before middle first /\
        source identity secret middle after rest)
      (ensures source identity secret before after (L.append first rest))
