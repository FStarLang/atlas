module Atlas.KeySchedule.ActivePairWriterStart

module G = Atlas.KeySchedule.ActivePairHelloGame
module Hello = Atlas.KeySchedule.ActivePairHello
module M = Atlas.KeySchedule.ActiveMixedRefresh
module Src = Atlas.KeySchedule.ActiveAuthBranches
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module KS = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module Keys = Atlas.KeySchedule.ActivePairHandshakeKeys
module Install = Atlas.KeySchedule.ActivePairServerInstall
module Joined = Atlas.KeySchedule.ActivePairFlightBoundary
module Sign = Atlas.KeySchedule.ActivePairWriterSign
module W = Atlas.KeySchedule.ActivePairWriterSteps
module V = Atlas.KeySchedule.ActivePairWriterState
module N = Atlas.KeySchedule.ActiveHandshake
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module Stop = Atlas.KeySchedule.ActiveServerRefreshStop
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Trace = Atlas.KeySchedule.ActiveTraceProjection

#set-options "--z3rlimit 10"

let issued (src:Src.source) (ticks:pos) (ep:M.endpoint src ticks) (av cap:nat)
  (v:B.bytes_of_len 128) (f:X.functions{X.realizes f}) (x:C.x25519_private) :
  Lemma (requires Hello.classical ep.conn x /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn))
    (ensures (let out = G.native src ticks ep av cap (Some v) in let q = M.issue src ticks ep av cap (Some v) in
      match out.issued with | None -> Joined.after_hello ticks out == V.Closed | Some (server,raw) ->
      let ss = f.shared x (f.public (G.exponent v)) in Some? ss /\
      (let t = Enc.from_bytes raw in let nodes = KS.make_nodes (DH.encode (f.public x)) server t t in
       let kc,ks = Keys.answers nodes (Mat.atlas (Some?.v ss) raw raw) in
       let alg = CS.aead_alg_of_cipher_suite (Hello.header_of ep.conn).suite in
       B.length raw <= 16762 /\ B.length (Install.decode kc) == 32 /\ B.length (Install.decode ks) == 32 /\
       Sign.credential src.cred.identity q.local'.conn /\
       W.continues src alg (Install.decode kc) (Install.decode ks) q (Joined.after_hello ticks out)))) =
  let out = G.native src ticks ep av cap (Some v) in let q = M.issue src ticks ep av cap (Some v) in
  G.agrees src ticks ep av cap f x (Hello.builder (Hello.header_of ep.conn)) (Some v);
  Install.issued src ticks ep av cap v f x;
  match out.issued with | None -> () | Some (server,raw) ->
    assert (SH.ready ep.conn /\ SH.send_room ep.conn /\ Stop.reason ep.conn (Some v) == None);
    Hello.native ep.conn x f v cap av ticks;
    Atlas.KeySchedule.ActivePairCheckpoint.hello_bound ep.conn (TLS13.ConnectionLog.raw_slice v 0 32) (f.public (G.exponent v));
    assert (Some? (SH.quantum ep.conn v ticks av cap));
    let Some (pc,base) = SH.quantum ep.conn v ticks av cap in
    let Some (sent,wire) = SH.produce ep.conn v in
    assert (q.local'.conn == sent);
    Sign.selected ep.conn src.cred.identity v;
    let ss = Some?.v (f.shared x (f.public (G.exponent v))) in
    let t = Enc.from_bytes raw in let nodes = KS.make_nodes (DH.encode (f.public x)) server t t in
    let kc,ks = Keys.answers nodes (Mat.atlas ss raw raw) in
    let alg = CS.aead_alg_of_cipher_suite (Hello.header_of ep.conn).suite in
    assert (out.reply == N.Output q.emitted q.outcome);
    match q.outcome with
    | N.Running ->
      let w:V.writer = {phase=V.InstallWrite;ticks=ticks-1;transcript=raw} in
      assert (Joined.after_hello ticks out == V.Live w);
      assert (E.synchronized q.local' /\ q.local'.conn.cs_model.model_config == src.cfg);
      Atlas.KeySchedule.ActivePairCheckpoint.fresh_server_hello q.local'.conn;
      assert (q.local'.conn.cs_model.model_handshake.hs_transcript == raw /\
        CS.negotiated_aead_alg q.local'.conn.cs_model.model_handshake == alg);
      assert (W.aligned src alg (Install.decode kc) (Install.decode ks) w q.local')
        by (FStar.Tactics.norm [delta_only [`%W.aligned]; iota; zeta]; FStar.Tactics.smt ())
    | N.Failure -> ()
    | _ -> false_elim ()

module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module P = Atlas.KeySchedule.ClientInstallationPrefix
module CK = Atlas.KeySchedule.ActivePairClientKeys

let paired (src:Src.source) (ticks:pos) (ep:M.endpoint src ticks) (av cap:nat)
  (material:B.bytes_of_len 128) (f:X.functions{X.realizes f}) (x:C.x25519_private)
  (origin:CS.connection_state{P.pending origin}) :
  Lemma (requires (let out = G.native src ticks ep av cap (Some material) in
    Hello.classical ep.conn x /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\
    (match out.issued with | None -> False | Some (server,raw) ->
      Corr.transcript_checkpoint_bytes Id.TH_SH origin.cs_model.model_handshake == Some raw /\
      (let ss = f.shared x (f.public (G.exponent material)) in Some? ss /\
       (let t = Enc.from_bytes raw in let nodes = KS.make_nodes (DH.encode (f.public x)) server t t in
        let kc,ks = Keys.answers nodes (Mat.atlas (Some?.v ss) raw raw) in
        CK.material origin CS.TrafficWrite == Install.decode kc /\ CK.material origin CS.TrafficRead == Install.decode ks)))))
    (ensures (let out = G.native src ticks ep av cap (Some material) in let q = M.issue src ticks ep av cap (Some material) in
      let alg = CS.aead_alg_of_cipher_suite (Hello.header_of ep.conn).suite in
      let client = origin.cs_model.model_handshake in let server = q.local'.conn.cs_model.model_handshake in
      client.hs_client_hello == server.hs_client_hello /\ client.hs_server_hello == server.hs_server_hello /\
      CS.negotiated_aead_alg client == alg /\
      W.continues src alg (CK.material origin CS.TrafficWrite) (CK.material origin CS.TrafficRead) q (Joined.after_hello ticks out))) =
  G.agrees src ticks ep av cap f x (Hello.builder (Hello.header_of ep.conn)) (Some material);
  issued src ticks ep av cap material f x;
  let Some (_,raw) = (G.native src ticks ep av cap (Some material)).issued in
  let q = M.issue src ticks ep av cap (Some material) in
  Atlas.KeySchedule.ActiveFlightEncoding.hello_agreement origin.cs_model.model_handshake q.local'.conn.cs_model.model_handshake
