module Atlas.KeySchedule.ServerHello

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Send = TLS13.Impl.Server.Send
module Group = TLS13.Wire.Generated.NamedGroup
module T = Atlas.KeySchedule.Transcript
module CP = Atlas.KeySchedule.Checkpoints
module Sem = TLS13.Wire.Semantics
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let constructed random key session suite =
  Send.lemma_mk_server_hello_witness_eq_poc Group.X25519 random key session suite;
  T.canonical_no_psk random key session Group.X25519 suite;
  let sh = message random key session suite in
  (match Sem.serverHello_key_share_x25519 sh with
   | None -> ()
   | Some share ->
     Seq.lemma_eq_elim share key);
  assert (CS.server_hello_kex sh == Some (| C.KexX25519, key |));
  CP.supported_server sh key

let length random key session suite =
  Send.lemma_mk_server_hello_witness_bytesize Group.X25519 random key session suite

let sent_state before after random key session suite raw =
  constructed random key session suite
