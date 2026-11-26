module Atlas.KeySchedule.ActiveClientInstallLaw

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module Tab = Atlas.KeySchedule.ActiveInstallLaw
module Step = Atlas.KeySchedule.ActiveClientInstallStep
module S = TLS13.Spec.StateMachine
module M = TLS13.Impl.ConnectionState.Model
module Client = TLS13.Impl.Client
module Reach = TLS13.Spec.StateMachine.Reachability
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module D = SSProve.Distribution
module L = FStar.List.Tot

let direction (#a:Type0) (client server:option a) =
  if None? client then Some S.TrafficWrite else if None? server then Some S.TrafficRead else None

let selection (bound:nat) (ep:E.local) : option (S.traffic_epoch & S.traffic_direction) =
  let m = ep.conn.cs_model in let h = m.model_handshake in let keys = h.hs_keys in
  if not (match ep.pc with | E.Client (K.Tick _) -> true | _ -> false) ||
     m.model_config.config_role <> S.ClientEndpoint || B.length h.hs_transcript > bound then None else
  let pick e d = match Tab.parent h e,d with | Some base,Some dir ->
    if B.length base = 32 then Some (e,dir) else None | _ -> None in
  match m.model_control with
  | S.ControlHandshaking S.HsServerHelloReceived ->
    pick S.TrafficHandshake (direction keys.ks_client_handshake_traffic keys.ks_server_handshake_traffic)
  | S.ControlHandshaking S.HsServerFinishedVerified ->
    pick S.TrafficApplication (direction keys.ks_client_application_traffic keys.ks_server_application_traffic)
  | _ -> None

let issue (#n:nat) (f:Tab.tables n) (ep:E.local) (e:S.traffic_epoch)
  (d:S.traffic_direction{selection n ep == Some (e,d)}) (av cap:nat) :
  q:N.quantum E.local N.Client av cap{q.attempts == []} =
  let E.Client (K.Tick ticks) = ep.pc in let h = ep.conn.cs_model.model_handshake in
  let Some base = Tab.parent h e in
  let peer = if d = S.TrafficWrite then S.TrafficRead else S.TrafficWrite in
  let mat = f e peer (S.negotiated_aead_alg h) base h.hs_transcript in
  let payload = {S.install_epoch=e;install_direction=d;install_material=mat} in
  E.retain ep #av #cap (K.Drain ticks,{N.local'=M.installed_traffic_keys_state ep.conn payload;
    consumed=0;emitted=B.empty;draws=[];attempts=[];milestones=[];outcome=N.Running})

let native (#n:nat) (f:Tab.tables n) (ep:E.local{E.synchronized ep /\ Reach.connection_state_consistent ep.conn})
  (e:S.traffic_epoch) (d:S.traffic_direction{selection n ep == Some (e,d)}) (hist:RT.trace) (net:B.bytes) (av cap:nat) :
  Lemma (Client.local_action_enabled ep.conn (B.length net) 0 (Step.kind e d) /\
    issue f ep e d av cap == E.client_install ep e d hist net av cap) =
  let h = ep.conn.cs_model.model_handshake in let Some base = Tab.parent h e in
  let peer = if d = S.TrafficWrite then S.TrafficRead else S.TrafficWrite in
  let mat = f e peer (S.negotiated_aead_alg h) base h.hs_transcript in
  (match e,d with | S.TrafficHandshake,S.TrafficWrite | S.TrafficHandshake,S.TrafficRead
   | S.TrafficApplication,S.TrafficWrite | S.TrafficApplication,S.TrafficRead ->
    assert (Client.local_action_enabled ep.conn (B.length net) 0 (Step.kind e d));
    assert ((Step.install ep.conn e d (B.length net)).install_material == mat));
  let _ = E.client_install ep e d hist net av cap in ()

let kernel (#n:nat) (f:Tab.tables n) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (dist:N.law (N.quantum E.local role (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (dist:N.law (N.quantum E.local r (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist input cap work
    | N.Client -> if work = 0 then tail.drive N.Client ep hist input cap work else
      match selection n ep with
      | Some (e,d) -> D.Return (issue f ep e d (B.length input) cap)
      | None -> tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}
