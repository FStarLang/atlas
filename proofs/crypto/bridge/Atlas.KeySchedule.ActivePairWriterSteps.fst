module Atlas.KeySchedule.ActivePairWriterSteps

module V = Atlas.KeySchedule.ActivePairWriterState
module W = Atlas.KeySchedule.ActivePairEncryptedFlight
module I = Atlas.KeySchedule.ActivePairServerInstall
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Src = Atlas.KeySchedule.ActiveAuthBranches
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module K = Atlas.KeySchedule.ActiveServerClock
module N = Atlas.KeySchedule.ActiveHandshake
module F = Atlas.KeySchedule.ServerFlightReplay
module Flight = Atlas.KeySchedule.ServerFlight
module Rec = TLS13.Record.Spec
module R = Atlas.KeySchedule.Records
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Sig = Atlas.KeySchedule.Signing
module Call = Atlas.KeySchedule.ActiveSigningCall
module SQ = Atlas.KeySchedule.ActiveServerSignQuantum
module Signed = Atlas.KeySchedule.ActiveBufferedSigner
module Gen = Atlas.KeySchedule.ActiveSignGeneration
module P = Atlas.KeySchedule.ActivePrefix
module S = Atlas.KeySchedule.ActiveServerFlightStep
module SF = Atlas.KeySchedule.ActiveServerFinishedWrite

#set-options "--z3rlimit 10"

let stage (p:V.phase) : F.phase = match p with
  | V.Extensions -> 0 | V.Certificate -> 1 | V.Sign -> 2
  | V.CertificateVerify _ -> 3 | V.Finished -> 4 | _ -> 0

let sequence (p:V.phase) = match p with
  | V.Certificate -> 1 | V.Sign | V.CertificateVerify _ -> 2 | V.Finished -> 3 | _ -> 0

let aligned (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (v:V.writer) (x:E.local) : prop =
  let st = x.conn in let hs = st.cs_model.model_handshake in
  E.synchronized x /\ x.pc == E.Server (K.Tick v.ticks) /\ ST.server_end_to_end_invariant st /\
  st.cs_model.model_config == src.cfg /\ v.transcript == hs.hs_transcript /\
  Atlas.KeySchedule.ServerKeyInstallation.application_uninstalled st /\ hs.hs_client_finished == None /\
  (match v.phase with
   | V.InstallWrite -> Atlas.KeySchedule.ServerKeyInstallation.pending st /\
     CS.negotiated_aead_alg hs == alg /\ I.expected st CS.TrafficRead kc /\ I.expected st CS.TrafficWrite ks
   | V.InstallRead -> I.reader st alg kc ks
   | _ -> F.at_phase (stage v.phase) st /\ st.cs_model.model_record.record_read == I.record alg kc /\
     hs.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret alg kc) /\
     st.cs_model.model_record.record_write == R.traffic_state Rec.Handshake alg (sequence v.phase) ks /\
     hs.hs_keys.ks_server_handshake_traffic == Some (CS.traffic_key_material_for_secret alg ks) /\
     (match v.phase with | V.CertificateVerify bytes -> hs.hs_certificate_verify == Some (Flight.certificate_verify bytes)
      | _ -> True))

let continues (#n #cap:nat) (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret)
  (q:N.quantum E.local N.Server n cap) (next:V.progress) =
  match next with | V.Live w -> q.outcome == N.Running /\ aligned src alg kc ks w q.local'
  | V.Closed -> q.outcome == N.Failure | _ -> False

let install (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (v:V.writer) (x:E.local) (n cap:nat) :
  Lemma (requires aligned src alg kc ks v x /\ (v.phase == V.InstallWrite \/ v.phase == V.InstallRead))
    (ensures (Atlas.KeySchedule.ActiveServerInstallStep.enabled x.conn /\
      (let q = E.server_install x n cap in let next = if v.phase = V.InstallWrite then V.InstallRead else V.Extensions in
       q.outcome == (if v.ticks = 1 then N.Failure else N.Running) /\
       continues src alg kc ks q (V.advance v next v.transcript q.outcome)))) =
  (if v.phase = V.InstallWrite then I.writer x v.ticks n cap kc ks else I.read x v.ticks n cap alg kc ks);
  Atlas.KeySchedule.ActiveServerInstallStep.generates x.conn B.empty B.empty;
  Atlas.KeySchedule.ServerKeyInstallation.frame B.empty B.empty (Atlas.KeySchedule.ActiveServerInstallStep.local_step x.conn);
  let q = E.server_install x n cap in
  if v.ticks = 1 then assert (q.outcome == N.Failure)
  else (
    assert (q.outcome == N.Running /\ q.local'.pc == E.Server (K.Tick (v.ticks-1)));
    if v.phase = V.InstallWrite then
      assert (aligned src alg kc ks {V.phase=V.InstallRead;ticks=v.ticks-1;transcript=v.transcript} q.local')
    else
      assert (aligned src alg kc ks {V.phase=V.Extensions;ticks=v.ticks-1;transcript=v.transcript} q.local'))

let unsigned (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (v:V.writer) (x:E.local)
  (chain:Flight.chain) (n cap:nat) :
  Lemma (requires aligned src alg kc ks v x /\ (v.phase == V.Extensions \/ v.phase == V.Certificate) /\ V.ready v /\
    (match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False))
    (ensures (let p:W.unsigned = if v.phase = V.Extensions then 0 else 1 in S.enabled p x.conn /\
      (let q = E.server_flight_write src p x n cap in
       let out = W.write (W.formatter p alg chain) v.transcript v.ticks cap (Tr.native alg ks Tr.RecordKey) (Tr.native alg ks Tr.RecordIV) in
       out.reply == N.Output q.emitted q.outcome /\
       continues src alg kc ks q (V.advance v (if p = 0 then V.Certificate else V.Sign) out.transcript q.outcome)))) =
  let p:W.unsigned = if v.phase = V.Extensions then 0 else 1 in
  W.ready src p x.conn chain; W.exact src p alg ks chain x v.ticks n cap;
  let q = E.server_flight_write src p x n cap in
  let out = W.write (W.formatter p alg chain) v.transcript v.ticks cap (Tr.native alg ks Tr.RecordKey) (Tr.native alg ks Tr.RecordIV) in
  if q.outcome = N.Running then (
    let st = q.local'.conn in
    assert (out.seq == p+1);
    assert (F.at_phase (p+1) st /\ st.cs_model.model_record.record_write == R.traffic_state Rec.Handshake alg (p+1) ks);
    assert (F.retained x.conn st /\ st.cs_model.model_handshake.hs_transcript == out.transcript);
    assert (v.ticks > 1 /\ q.local'.pc == E.Server (K.Tick (v.ticks-1)));
    if p = 0 then assert (aligned src alg kc ks {V.phase=V.Certificate;transcript=out.transcript;ticks=v.ticks-1} q.local')
    else (
      assert (p == 1 /\ v.phase == V.Certificate);
      assert (st.cs_model.model_record.record_read == I.record alg kc /\
        st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == Some (CS.traffic_key_material_for_secret alg ks));
      assert (aligned src alg kc ks {V.phase=V.Sign;transcript=out.transcript;ticks=v.ticks-1} q.local')
        by (FStar.Tactics.norm [delta_only [`%aligned;`%stage;`%sequence]; iota;zeta]; FStar.Tactics.smt ())))
  else assert (q.outcome == N.Failure)

let signed (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (v:V.writer) (x:E.local)
  (bytes:Flight.signature) (chain:Flight.chain) (n cap:nat) :
  Lemma (requires aligned src alg kc ks v x /\ v.phase == V.CertificateVerify bytes /\ V.ready v /\
    (match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False))
    (ensures (S.enabled 3 x.conn /\
      (let q = E.server_flight_write src 3 x n cap in
       let out = W.write (W.cv_format alg bytes) v.transcript v.ticks cap (Tr.native alg ks Tr.RecordKey) (Tr.native alg ks Tr.RecordIV) in
       out.reply == N.Output q.emitted q.outcome /\ continues src alg kc ks q (V.advance v V.Finished out.transcript q.outcome)))) =
  F.public_gate 3 x.conn (B.length bytes);
  W.verify_exact src alg ks bytes x v.ticks n cap;
  let q = E.server_flight_write src 3 x n cap in
  let out = W.write (W.cv_format alg bytes) v.transcript v.ticks cap (Tr.native alg ks Tr.RecordKey) (Tr.native alg ks Tr.RecordIV) in
  if q.outcome = N.Running then (
    let st = q.local'.conn in
    assert (out.seq == 3 /\ st.cs_model.model_record.record_write == R.traffic_state Rec.Handshake alg 3 ks);
    assert (F.at_phase 4 st /\ F.retained x.conn st /\ st.cs_model.model_handshake.hs_transcript == out.transcript);
    assert (st.cs_model.model_record.record_read == I.record alg kc /\
      st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic == Some (CS.traffic_key_material_for_secret alg ks));
    assert (aligned src alg kc ks {V.phase=V.Finished;transcript=out.transcript;ticks=v.ticks-1} q.local')
      by (FStar.Tactics.norm [delta_only [`%aligned;`%stage;`%sequence]; iota;zeta]; FStar.Tactics.smt ()))
  else assert (q.outcome == N.Failure)

private let sign_clock (ticks:pos) (st:CS.connection_state{F.at_phase 3 st}) :
  Lemma (K.boundary (ticks-1) st == (if ticks = 1 then K.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeExhausted
    else K.Tick (ticks-1))) =
  if ticks = 1 then () else ()

let sign (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (v:V.writer) (x:Signed.endpoint)
  (chain:B.bytes{Signed.ready x v.ticks src chain}) (nonce:option Sig.nonce) (n cap:nat) :
  Lemma (requires aligned src alg kc ks v x /\ v.phase == V.Sign)
    (ensures (let reply = Call.observed src.signer (P.input_spec v.transcript) nonce in
      match Signed.resume x (SQ.concrete x.conn v.ticks n cap) reply with
      | None -> False | Some q -> q.outcome == Atlas.KeySchedule.ActivePairSigningCommit.outcome v.ticks reply /\
        continues src alg kc ks q (V.sign_next v reply))) =
  let t = v.transcript in let msg = P.input_spec t in let reply = Call.observed src.signer msg nonce in
  let r = SQ.concrete x.conn v.ticks n cap in
  Signed.actual x v.ticks src chain n cap r nonce;
  Gen.produces src.cred src.signer x.conn chain nonce v.ticks n cap;
  let Some u = Atlas.KeySchedule.ActiveServerSignStep.resume t reply in
  let Some q = Signed.resume x r reply in
  let l = Gen.local x.conn u (Gen.draws nonce) in
  Gen.valid_local src.cred src.signer x.conn chain nonce;
  match snd reply with
  | None -> assert (q.outcome == N.Failure)
  | Some bytes ->
    let Some seed = nonce in TLS13.Crypto.P256Signing.successful src.cred.identity src.cred.scalar msg seed bytes;
    F.public_gate 2 x.conn 0;
    F.advance_phase 2 src.cred.identity src.cred.scalar l;
    assert (q.local'.conn == l.after);
    assert (l.after.cs_model.model_handshake.hs_certificate_verify == Some (Flight.certificate_verify bytes));
    assert (q.local'.pc == E.Server (K.boundary (v.ticks-1) l.after));
    sign_clock v.ticks l.after;
    assert (q.outcome == E.status q.local'.pc);
    if v.ticks = 1 then assert (q.outcome == N.Failure)
    else (
      assert (q.local'.pc == E.Server (K.Tick (v.ticks-1)) /\ q.outcome == N.Running);
      assert (F.retained x.conn l.after /\ l.after.cs_model.model_record.record_write == x.conn.cs_model.model_record.record_write);
      let post:V.writer = {phase=V.CertificateVerify bytes;transcript=t;ticks=v.ticks-1} in
      assert (V.sign_next v reply == V.Live post);
      assert (aligned src alg kc ks post q.local')
        by (FStar.Tactics.norm [delta_only [`%aligned;`%stage;`%sequence]; iota;zeta]; FStar.Tactics.smt ()))

let finished (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (v:V.writer) (x:E.local) :
  Lemma (requires aligned src alg kc ks v x /\ v.phase == V.Finished /\ V.ready v)
    (ensures SF.enabled x.conn /\ (SF.writer x.conn).alg == alg /\ (SF.writer x.conn).seq == 3) =
  F.public_gate 4 x.conn 0

module J = Atlas.KeySchedule.ActivePairJournalCut
module Chron = Atlas.KeySchedule.ActiveChronology
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module D = SSProve.Distribution
module History = Atlas.KeySchedule.ActivePairControllerHistory
module Addr = Atlas.KeySchedule.ActiveReportHandle
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module PC = Atlas.KeySchedule.ActivePairProductionCommit
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Inter = Atlas.KeySchedule.ActivePairInterleaving

let at_drive (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (post:V.progress) (x:E.local) =
  match post with | V.Live w -> aligned src alg kc ks w x | _ -> False

let offered_length (offered:nat) (fifo:B.bytes) :
  n:nat{n == min offered (B.length fifo) /\ n <= B.length fifo /\ B.length (B.take n fifo) == n} =
  min offered (B.length fifo)

let interleave (client server:N.sid) (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (st:Chron.state E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat)
  (q:N.quantum E.local N.Server (min offered (B.length c.pending)) cap)
  (post:V.progress{continues src alg kc ks q post}) (h:H.handle) (seen:list C.digest32{History.covered h st.past seen}) :
  Lemma (let n = min offered (B.length c.pending) in
    let u = Chron.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
    D.supported (J.until (Pair.pair client server) b k a remaining u)
      (fun z -> J.at_drive server (at_drive src alg kc ks post) z /\ History.boundary h seen z)) =
  let n = offered_length offered c.pending in let work = min b.per_drive st.world.work_left in
  let u = Chron.driven k st server c n cap work (N.Drive server offered cap) q in
  let mask = Pair.pair client server in
  assert (J.last server u == Some (N.Server,c.intended,q.local',q.outcome = N.Running));
  (match post with | V.Live _ | V.Closed -> () | _ -> false_elim ());
  J.retained mask server b k a remaining u (at_drive src alg kc ks post);
  History.unchanged h (Atlas.KeySchedule.ActiveCut.Ran server c (B.take n c.pending) cap work q) st.past seen;
  History.interleave h mask b k a remaining u seen;
  D.supported_conj (J.until mask b k a remaining u) (J.at_drive server (at_drive src alg kc ks post)) (History.boundary h seen)

let production (client server:N.sid) (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (st:Chron.state E.local)
  (shadow:N.world E.local{Inter.agrees (Pair.pair client server) (Mon.erase st.world) shadow}) (blank:E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live})
  (v:V.writer{aligned src alg kc ks v c.local /\ v.phase == V.Finished /\ V.ready v})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat)
  (h:H.handle{Addr.address c.local.conn.cs_model.model_handshake == Some h})
  (hash:Hash.hash{Hash.realizes hash}) (seen:list C.digest32{History.covered h st.past seen}) :
  Lemma (SF.enabled c.local.conn /\
    (let n = offered_length offered c.pending in let q = E.server_finished_write src c.local n cap in
     let u = Chron.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
     N.Output q.emitted q.outcome == PC.public_reply v.ticks cap (B.take (min cap 58) (SF.wire c.local.conn)) /\
     Some? (shadow.at server) /\
     Inter.agrees (Pair.pair client server) (Mon.erase u.world)
       (PC.shadow b server blank shadow (Some?.v (shadow.at server)) offered cap v.ticks
         (B.take (min cap 58) (SF.wire c.local.conn))) /\
     History.covered h u.past (hash v.transcript::seen) /\
     D.supported (J.until (Pair.pair client server) b k a remaining u)
       (History.boundary h (hash v.transcript::seen)))) =
  finished src alg kc ks v c.local;
  let mask = Pair.pair client server in let n = offered_length offered c.pending in
  let q = E.server_finished_write src c.local n cap in let work = min b.per_drive st.world.work_left in
  let u = Chron.driven k st server c n cap work (N.Drive server offered cap) q in
  PC.production client server b k st shadow blank c offered cap v.ticks src;
  History.produced h server c v.ticks src (B.take n c.pending) cap work st.past seen hash v.transcript;
  History.interleave h mask b k a remaining u (hash v.transcript::seen)
