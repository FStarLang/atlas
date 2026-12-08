module Atlas.KeySchedule.ClientHelloHybridShare

(* A started ClientHello that offers X25519MLKEM768 carries the start's
   hybrid public as its hybrid key share, and still names X25519 as its
   classical group. *)

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Sem = TLS13.Wire.Semantics

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let hybrid (start:CS.handshake_start{Some? start.start_client_hybrid_private})
  : Lemma
      (CS.client_hello_hybrid_key_share (CM.client_hello_of_start start) ==
         Some start.start_client_hybrid_public /\
       CM.client_hello_kex_group_for (CM.client_hello_of_start start) == C.KexX25519)
  =
  let sk = Some?.v start.start_client_hybrid_private in
  assert_norm (Sem.clientHello_key_share_x25519mlkem768
    (CM.client_hello_of_start {start with start_client_hybrid_private = Some sk}) ==
    Some start.start_client_hybrid_public);
  assert_norm (Sem.clientHello_key_share_x25519
    (CM.client_hello_of_start {start with start_client_hybrid_private = Some sk}) ==
    Some start.start_client_key_share_public);
  assert ({start with start_client_hybrid_private = Some sk} == start)
