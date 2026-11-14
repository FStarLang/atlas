module TLS13.Impl.Server.LocalTrace

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module SP = TLS13.Impl.Server.SignaturePreservation
module S = TLS13.Impl.Server
module SA = TLS13.Impl.Server.Auth
module CM = TLS13.Impl.ConnectionState.Model
module ID = FStar.IndefiniteDescription

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

let single identity secret s =
  LP.append_l_nil s.entropy

let unsigned_step identity secret s =
  SP.local s.before s.after s.response s.kind B.empty s.network s.application

let unchanged_step identity secret s =
  if s.kind = ST.LocalSignCertificateVerify then (
    assert (exists output. SA.signing_state s.before s.after identity output None);
    assert (s.after == CM.local_fail_state s.before CM.tls_unexpected_message_error))
  else
    unsigned_step identity secret s

let rec signature_source_follows identity secret before after steps =
  match steps with
  | [] -> ()
  | s::rest ->
    signature_source_follows identity secret s.after after rest;
    if SP.same s.after after then (
      if s.kind = ST.LocalSignCertificateVerify && s.response.ST.status = ST.StepOk then
        assert (L.memP s steps)
      else unchanged_step identity secret s)
    else
      let producer = ID.indefinite_description_ghost step
        (fun producer -> L.memP producer rest /\ valid identity secret producer /\
          producer.kind == ST.LocalSignCertificateVerify /\
          producer.response.ST.status == ST.StepOk /\ SP.same producer.after after) in
      assert (L.memP producer steps)

let rec append identity secret before middle after left right =
  match left with
  | [] -> ()
  | s::rest ->
    append identity secret s.after middle after rest right;
    LP.append_assoc s.entropy (draws rest) (draws right);
    LP.append_length left right
