module Atlas.KeySchedule.ActiveClientDerivationLaw

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module F = Atlas.KeySchedule.ActiveClassicalFlight
module DH = Atlas.KeySchedule.ActiveClientDHStep
module X = Atlas.KeySchedule.X25519
module S = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module M = TLS13.Impl.ConnectionState.Model
module C = TLS13.Crypto.Spec
module RT = TLS13.Crypto.RandomTrace
module DS = TLS13.Impl.Client.Driver.State
module B = TLS13.Bytes
module D = SSProve.Distribution
module L = FStar.List.Tot

let selected (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in let ks = h.hs_keys in
  (match ep.pc with | E.Client (K.Tick _) -> true | _ -> false) &&
  m.model_config.config_role = S.ClientEndpoint && m.model_control = S.ControlHandshaking S.HsServerHelloReceived &&
  None? ks.ks_shared_secret && None? ks.ks_handshake_secret && None? ks.ks_client_handshake_traffic &&
  None? ks.ks_server_handshake_traffic && Some? h.hs_start &&
  (match h.hs_server_hello with | None -> false | Some sh -> Some? (S.server_hello_kex sh))

// The DH step also runs on a ServerHello without a usable share (and no
// hybrid seed to decapsulate with); it then fails deterministically.
let ready (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in let ks = h.hs_keys in
  (match ep.pc with | E.Client (K.Tick _) -> true | _ -> false) &&
  m.model_config.config_role = S.ClientEndpoint && m.model_control = S.ControlHandshaking S.HsServerHelloReceived &&
  None? ks.ks_shared_secret && None? ks.ks_handshake_secret && None? ks.ks_client_handshake_traffic &&
  None? ks.ks_server_handshake_traffic &&
  (match h.hs_start,h.hs_server_hello with
   | Some start,Some sh -> Some? (S.server_hello_kex sh) || None? start.S.start_client_hybrid_private
   | _,_ -> false)

let refused (ep:E.local) = ready ep && not (selected ep)

let shared (f:F.functions) (x:X.functions) (ep:E.local{ready ep}) :
  v:option C.kex_shared_secret{DH.enabled ep.conn ==> v == DH.shared x ep.conn} =
  let h = ep.conn.cs_model.model_handshake in let Some start = h.hs_start in
  let Some sh = h.hs_server_hello in
  match S.server_hello_kex sh with | None -> None | Some (|g,peer|) ->
  match S.start_kex_private start g with
  | None -> None
  | Some seed -> if g = C.KexX25519 then x.shared seed peer else f.p256 seed peer

let issue (f:F.functions) (x:X.functions) (ep:E.local{ready ep}) (av cap:nat) :
  q:N.quantum E.local N.Client av cap{q.attempts == []} =
  let E.Client (K.Tick ticks) = ep.pc in
  let pc,after = match shared f x ep with
    | None -> K.Stop DS.DriverWorkflowStepFailed,M.local_fail_state ep.conn M.tls_unexpected_message_error
    | Some secret -> K.Drain ticks,F.derived f ep.conn secret in
  E.retain ep #av #cap (pc,{N.local'=after;consumed=0;emitted=B.empty;draws=[];attempts=[];milestones=[];outcome=K.public_status pc})

let native (f:F.functions) (x:X.functions{X.realizes x}) (ep:E.local{ready ep /\ E.synchronized ep /\
  Reach.connection_state_consistent ep.conn /\ S.handshake_start_key_share_consistent (Some?.v ep.conn.cs_model.model_handshake.hs_start)})
  (h:RT.trace) (net:B.bytes) (av cap:nat) :
  Lemma (DH.enabled ep.conn /\ issue f x ep av cap == E.client_dh x ep h net av cap) =
  assert (DH.enabled ep.conn);
  let q = E.client_dh x ep h net av cap in
  match shared f x ep with | Some secret -> let _ = F.derived f ep.conn secret in () | None -> ()

let kernel (f:F.functions) (x:X.functions) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (d:N.law (N.quantum E.local role (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (d:N.law (N.quantum E.local r (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist input cap work
    | N.Client -> if work > 0 && ready ep then D.Return (issue f x ep (B.length input) cap)
      else tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}
