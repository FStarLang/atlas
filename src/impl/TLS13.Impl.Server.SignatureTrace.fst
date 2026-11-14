module TLS13.Impl.Server.SignatureTrace

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module LT = TLS13.Impl.Server.LocalTrace
module SP = TLS13.Impl.Server.SignaturePreservation
module RT = TLS13.Crypto.RandomTrace
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module ID = FStar.IndefiniteDescription

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

private let rec locate (steps:list LT.step) (s:LT.step{L.memP s steps})
  : GTot (o:origin{o.operation == s /\
      LT.draws steps == L.append o.prefix (L.append s.LT.entropy o.suffix)})
      (decreases steps)
  =
  match steps with
  | [] ->
    assert False;
    {operation=s; prefix=[]; suffix=[]}
  | head::rest ->
    if s == head then
      {operation=s; prefix=[]; suffix=LT.draws rest}
    else
      let o = locate rest s in
      LP.append_assoc head.LT.entropy o.prefix (L.append s.LT.entropy o.suffix);
      {o with prefix=L.append head.LT.entropy o.prefix}

let from_journal identity secret before after steps =
  LT.signature_source_follows identity secret before after steps;
  if SP.same before after then ()
  else
    let s = ID.indefinite_description_ghost LT.step
      (fun s -> L.memP s steps /\ LT.valid identity secret s /\
        s.LT.kind == ST.LocalSignCertificateVerify /\ s.LT.response.ST.status == ST.StepOk /\
        SP.same s.LT.after after) in
    let o = locate steps s in
    assert (establishes identity secret after (LT.draws steps) o)

let extend identity secret after draws prefix suffix =
  let o = ID.indefinite_description_ghost origin
    (establishes identity secret after draws) in
  let extended = {o with prefix=L.append prefix o.prefix; suffix=L.append o.suffix suffix} in
  LP.append_assoc o.operation.LT.entropy o.suffix suffix;
  LP.append_assoc o.prefix (L.append o.operation.LT.entropy o.suffix) suffix;
  LP.append_assoc prefix o.prefix (L.append o.operation.LT.entropy (L.append o.suffix suffix));
  assert (establishes identity secret after (L.append prefix (L.append draws suffix)) extended)

let frame identity secret before after draws =
  let o = ID.indefinite_description_ghost origin
    (establishes identity secret before draws) in
  assert (establishes identity secret after draws o)

let append identity secret before middle after first rest =
  if SP.same middle after then (
    if SP.same before middle then ()
    else (
      extend identity secret middle first [] rest;
      frame identity secret middle after (L.append first rest)))
  else (
    extend identity secret after rest first [];
    LP.append_l_nil rest)
