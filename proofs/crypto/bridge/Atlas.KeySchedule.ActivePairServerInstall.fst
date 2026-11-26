module Atlas.KeySchedule.ActivePairServerInstall

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module I = Atlas.KeySchedule.ActiveServerInstallStep
module KP = Atlas.KeySchedule.ServerKeyInstallation
module K = Atlas.KeySchedule.ActiveServerClock
module Sch = TLS13.Impl.Server.Schedule
module ST = TLS13.Impl.Server.Types
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module R = Atlas.KeySchedule.Records
module B = TLS13.Bytes
module N = Atlas.KeySchedule.ActiveHandshake

let expected (st:CS.connection_state) (dir:CS.traffic_direction) (key:C.secret) =
  CS.expected_traffic_secret_for_role CS.ServerEndpoint st.cs_model.model_handshake CS.TrafficHandshake dir == Some key

let record (alg:C.aead_alg) (key:C.secret) =
  R.traffic_state (CS.traffic_record_epoch CS.TrafficHandshake) alg 0 key

private let remaining (st:CS.connection_state{st.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent})
  (fuel:pos) : Lemma (K.boundary (fuel-1) st == (if fuel = 1 then
    K.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeExhausted else K.Tick (fuel-1))) =
  if fuel = 1 then () else ()

let reader (st:CS.connection_state) (alg:C.aead_alg) (client server:C.secret) =
  let h = st.cs_model.model_handshake in
  Sch.installation_kind st == Some ST.LocalInstallClientHandshakeTrafficKeys /\
  st.cs_model.model_config.config_role == CS.ServerEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent /\
  h.hs_keys.ks_server_handshake_traffic == Some (CS.traffic_key_material_for_secret alg server) /\ h.hs_encrypted_extensions == None /\
  h.hs_certificate == None /\ h.hs_certificate_verify == None /\ not h.hs_certificate_verify_verified /\
  h.hs_buffers.hb_certificate_leaf_der == None /\ h.hs_buffers.hb_certificate_verify_input == None /\
  CS.negotiated_aead_alg st.cs_model.model_handshake == alg /\
  expected st CS.TrafficRead client /\ st.cs_model.model_record.record_write == record alg server

let writer (x:E.local) (fuel:pos) (available cap:nat) (client server:C.secret) :
  Lemma (requires E.synchronized x /\ ST.server_end_to_end_invariant x.conn /\ x.pc == E.Server (K.Tick fuel) /\
    KP.pending x.conn /\ expected x.conn CS.TrafficRead client /\ expected x.conn CS.TrafficWrite server)
    (ensures (Sch.installation_kind x.conn == Some ST.LocalInstallServerHandshakeTrafficKeys /\
      (let q = E.server_install x available cap in
       reader q.local'.conn (CS.negotiated_aead_alg x.conn.cs_model.model_handshake) client server /\
       q.local'.conn.cs_model.model_config == x.conn.cs_model.model_config /\
       q.local'.conn.cs_model.model_handshake.hs_transcript == x.conn.cs_model.model_handshake.hs_transcript /\
       q.local'.pc == E.Server (if fuel = 1 then K.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeExhausted
         else K.Tick (fuel-1))))) =
  let st = x.conn in
  assert (Sch.installation_kind st == Some ST.LocalInstallServerHandshakeTrafficKeys);
  I.generates st B.empty B.empty;
  let l = I.local_step st in
  KP.handshake_write B.empty B.empty l server;
  let q = E.server_install x available cap in
  assert (q.local'.conn == l.after);
  KP.frame B.empty B.empty l;
  remaining q.local'.conn fuel

let read (x:E.local) (fuel:pos) (available cap:nat) (alg:C.aead_alg) (client server:C.secret) :
  Lemma (requires E.synchronized x /\ ST.server_end_to_end_invariant x.conn /\ x.pc == E.Server (K.Tick fuel) /\
    reader x.conn alg client server)
    (ensures (let q = E.server_install x available cap in
      q.local'.conn.cs_model.model_record.record_read == record alg client /\
      q.local'.conn.cs_model.model_record.record_write == record alg server /\
      q.local'.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic ==
        Some (CS.traffic_key_material_for_secret alg server) /\
      q.local'.conn.cs_model.model_config == x.conn.cs_model.model_config /\
      q.local'.conn.cs_model.model_handshake.hs_transcript == x.conn.cs_model.model_handshake.hs_transcript /\
      Atlas.KeySchedule.ServerFlightReplay.at_phase 0 q.local'.conn /\
      q.local'.pc == E.Server (if fuel = 1 then K.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeExhausted
        else K.Tick (fuel-1)))) =
  I.generates x.conn B.empty B.empty;
  let l = I.local_step x.conn in
  KP.handshake_read B.empty B.empty l client;
  let q = E.server_install x available cap in
  assert (q.local'.conn == l.after);
  KP.frame B.empty B.empty l;
  remaining q.local'.conn fuel

module G = Atlas.KeySchedule.ActivePairHelloGame
module H = Atlas.KeySchedule.ActivePairHello
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module M = Atlas.KeySchedule.ActiveMixedRefresh
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module Enc = Atlas.KeySchedule.Encoding
module Keys = Atlas.KeySchedule.ActivePairHandshakeKeys
module Store = TLS.Store

let decode (a:Atlas.KeySchedule.Adaptive.answer) = Enc.decode (fst a).Store.value

let issued (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat) (v:B.bytes_of_len 128)
  (f:X.functions{X.realizes f}) (x:C.x25519_private) :
  Lemma (requires H.classical ep.conn x /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn))
    (ensures (let out = G.native src fuel ep av cap (Some v) in let q = M.issue src fuel ep av cap (Some v) in
      match out.issued with | None -> True | Some (server,raw) ->
        let ss = f.shared x (f.public (G.exponent v)) in Some? ss /\
        (let t = Enc.from_bytes raw in let nodes = Schedule.make_nodes (DH.encode (f.public x)) server t t in
         let kc,ks = Keys.answers nodes (Mat.atlas (Some?.v ss) raw raw) in
         KP.pending q.local'.conn /\ B.length (decode kc) == 32 /\ B.length (decode ks) == 32 /\
         expected q.local'.conn CS.TrafficRead (decode kc) /\ expected q.local'.conn CS.TrafficWrite (decode ks) /\
         (q.outcome == N.Running ==> fuel > 1 /\ q.local'.pc == E.Server (K.Tick (fuel-1)))))) =
  G.agrees src fuel ep av cap f x (H.builder (H.header_of ep.conn)) (Some v);
  match (G.native src fuel ep av cap (Some v)).issued with | None -> () | Some (_,raw) ->
    let shared = Some?.v (f.shared x (f.public (G.exponent v))) in
    let base = TLS13.Keys.handshake_secret (TLS13.Keys.early_secret B.empty) shared in
    Enc.decode_encode (TLS13.Keys.client_handshake_traffic_secret base (C.sha256 raw));
    Enc.decode_encode (TLS13.Keys.server_handshake_traffic_secret base (C.sha256 raw))
