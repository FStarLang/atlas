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
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module G = TLS13.Wire.Generated.Handshake
module Version = TLS13.Wire.Generated.ProtocolVersion
module Suite = TLS13.Wire.Generated.CipherSuite
module Entry = TLS13.Wire.Generated.KeyShareEntry
module Body = TLS13.Wire.Generated.ServerHelloBody
module R = TLS13.Wire.Spec.Reveal.Handshake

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
  Send.lemma_mk_server_hello_witness_eq_poc Group.X25519 random key session suite;
  let sh = message random key session suite in
  R.lemma_serialize_handshake_server_hello sh;
  G.handshake_bytesize_eq (G.Body_server_hello sh);
  Version.protocolVersion_bytesize_eq Version.TLS_1p2;
  Version.protocolVersion_bytesize_eq Version.TLS_1p3;
  Suite.cipherSuite_bytesize_eq suite;
  Group.namedGroup_bytesize_eq Group.X25519;
  Entry.keyShareEntry_key_exchange_bytesize_eqn key;
  Body.serverHelloBody_legacy_session_id_echo_bytesize_eqn session;
  Body.serverHelloBody_extensions_list_bytesize_nil

let sent_state before after random key session suite raw =
  constructed random key session suite
