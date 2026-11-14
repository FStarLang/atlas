module Atlas.KeySchedule.ServerEntropy

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module Reach = TLS13.Spec.StateMachine.Reachability
module CH = TLS13.Wire.Generated.ClientHello
module SH = TLS13.Wire.Generated.ServerHello
module RT = TLS13.Crypto.RandomTrace
module BW = TLS13.Impl.Server.Driver.BufferedWorkflow
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Selected = Atlas.KeySchedule.SelectedX25519
module List = FStar.List.Tot
module Seq = FStar.Seq
module ID = FStar.IndefiniteDescription
module Repr = TLS13.Impl.ConnectionState.Repr

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

let initial (certificate_chain credential_identity:B.bytes)
  : Lemma
      ((Repr.server_initial_state certificate_chain credential_identity)
        .CS.cs_model.CS.model_handshake.CS.hs_server_selection == None)
= ()

let source (before after:CS.connection_state) (draws:RT.trace)
  (selection:CS.server_handshake_selection) (seed:C.x25519_private)
  : Lemma
      (requires
        before.cs_model.model_handshake.hs_server_selection == None /\
        BW.selection_source before after draws /\
        after.cs_model.model_handshake.hs_server_selection == Some selection /\
        selection.server_key_share_private == Some seed)
      (ensures recorded_seed draws selection seed)
=
  let material = ID.indefinite_description_ghost (B.bytes_of_len 128)
    (fun material ->
      List.memP { RT.width = 128; RT.value = Some material } draws /\
      BH.selected_material_from_payload after material) in
  assert (seed == CL.raw_slice material 32 64);
  assert (CL.raw_slice material 0 32 == Seq.slice material 0 32);
  assert (CL.raw_slice material 32 64 == Seq.slice material 32 64)

let checkpoint (before after:CS.connection_state) (draws:RT.trace)
  (selection:CS.server_handshake_selection)
  (ch:CH.clientHello) (sh:SH.serverHello) (seed:C.x25519_private)
  (own peer:C.x25519_public) (shared:C.secret)
  : Lemma
      (requires
        before.cs_model.model_handshake.hs_server_selection == None /\
        BW.selection_source before after draws /\
        Reach.connection_state_consistent after /\
        Selected.server_snapshot after selection ch sh seed shared /\
        CS.server_hello_kex sh == Some (| C.KexX25519, own |) /\
        CS.client_hello_kex ch C.KexX25519 == Some peer)
      (ensures
        recorded_seed draws selection seed /\
        own == C.x25519_public_from_private seed /\
        C.x25519_shared seed peer == Some shared)
=
  source before after draws selection seed;
  Selected.server after selection ch sh seed own peer shared
