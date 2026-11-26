module Atlas.KeySchedule.ActiveClientValidationLaw

module V = Atlas.KeySchedule.ClientCertificate
module Checks = Atlas.KeySchedule.ActivePairClientChecks
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module N = Atlas.KeySchedule.ActiveHandshake
module S = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module M = TLS13.Impl.ConnectionState.Model
module H = TLS13.Impl.Handle.Local
module C = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module Sem = TLS13.Wire.Semantics
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module Bounds = TLS13.Impl.ConnectionState.Bounds
module D = SSProve.Distribution
module L = FStar.List.Tot

type verifier (cfg:S.connection_config) (room:nat) = f:V.verifier{V.realizes V.wire_bound V.wire_bound
  cfg.config_server_name cfg.config_trust_store.anchors cfg.config_validation_time.seconds_since_epoch room f}

let concrete (cfg:S.connection_config) (room:nat) : GTot (verifier cfg room) =
  V.concrete V.wire_bound V.wire_bound cfg.config_server_name cfg.config_trust_store.anchors cfg.config_validation_time.seconds_since_epoch room

let selected (cfg:S.connection_config) (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in
  (match ep.pc with | E.Client (K.Tick _) -> true | _ -> false) && m.model_config = cfg &&
  cfg.config_role = S.ClientEndpoint && m.model_control = S.ControlHandshaking S.HsCertificateReceived &&
  None? h.hs_validated_peer && Some? h.hs_certificate && Some? h.hs_buffers.hb_certificate_leaf_der

let issue (cfg:S.connection_config) (room:nat) (f:verifier cfg room) (ep:E.local{selected cfg ep}) (av cap:nat) :
  q:N.quantum E.local N.Client av cap{q.attempts == []} =
  let h = ep.conn.cs_model.model_handshake in let Some cert = h.hs_certificate in
  let Some leaf = h.hs_buffers.hb_certificate_leaf_der in let E.Client (K.Tick ticks) = ep.pc in
  let ok = f (V.encode_chain (Sem.certificate_entries cert)) in
  let pc,after = if ok then K.Drain ticks,M.validated_certificate_state ep.conn (V.peer cfg.config_server_name leaf)
    else K.Stop DS.DriverWorkflowStepFailed,ep.conn in
  E.retain ep #av #cap (pc,{N.local'=after;attempts=[];draws=[];consumed=0;emitted=B.empty;milestones=[];outcome=K.public_status pc})

let native (cfg:S.connection_config) (room:nat{room <= Bounds.max_public_key_len}) (f:verifier cfg room)
  (ep:E.local{selected cfg ep /\ E.synchronized ep /\ Reach.connection_state_consistent ep.conn})
  (hist:RT.trace) (net:B.bytes) (av cap:nat) :
  Lemma (C.local_action_enabled ep.conn (B.length net) 0 CT.LocalValidateCertificate /\
    issue cfg room f ep av cap == E.client_chain ep hist net room av cap) =
  let E.Client (K.Tick ticks) = ep.pc in let h = ep.conn.cs_model.model_handshake in
  let Some leaf = h.hs_buffers.hb_certificate_leaf_der in let Some cert = h.hs_certificate in
  let entries = Sem.certificate_entries cert in
  Checks.chain_exact ep hist net room av cap f;
  let q = E.client_chain ep hist net room av cap in
  if f (V.encode_chain entries) then (
    assert (q.outcome == N.Running /\ H.validation_ready ep.conn);
    Atlas.KeySchedule.ActiveClientOrigin.reachable ep.conn;
    TLS13.X509.Spec.Def.validate_chain_def cfg.config_server_name cfg.config_validation_time cfg.config_trust_store entries;
    match entries with | [] -> false_elim () | first::_ -> assert (first == leaf))
  else assert (q.outcome == N.Failure)

let kernel (cfg:S.connection_config) (room:nat) (f:verifier cfg room) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (dist:N.law (N.quantum E.local role (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (dist:N.law (N.quantum E.local r (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist input cap work
    | N.Client -> if work > 0 && selected cfg ep then D.Return (issue cfg room f ep (B.length input) cap)
      else tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}

module Repr = TLS13.Impl.ConnectionState.Repr
module F = Atlas.KeySchedule.Finite
module En = Atlas.KeySchedule.Encoding
module SZ = FStar.SizeT

type named (pub:N.public_setup) (time:SZ.t) (names room:nat) = name:B.bytes{B.length name <= names} ->
  Tot (verifier (Repr.configured_connection_config name pub.trust_anchors time) room)

let named_concrete (pub:N.public_setup) (time:SZ.t) (names room:nat) : GTot (named pub time names room) =
  let cfg name = Repr.configured_connection_config name pub.trust_anchors time in
  let t = F.tabulate #V.verifier names (fun name -> concrete (cfg (En.to_bytes name)) room) (fun _ -> false) in
  fun name -> En.bytes_inverse name; let f = t (En.from_bytes name) in
    assert (f == concrete (cfg name) room); f

let by_name (#pub:N.public_setup) (#time:SZ.t) (#names #room:nat) (fs:named pub time names room) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (dist:N.law (N.quantum E.local role (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (dist:N.law (N.quantum E.local r (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist input cap work
    | N.Client -> let name = ep.conn.cs_model.model_config.config_server_name in
      if B.length name > names then tail.drive N.Client ep hist input cap work
      else let cfg = Repr.configured_connection_config name pub.trust_anchors time in
        (kernel cfg room (fs name) tail).drive N.Client ep hist input cap work in
  {tail with N.drive=drive}
