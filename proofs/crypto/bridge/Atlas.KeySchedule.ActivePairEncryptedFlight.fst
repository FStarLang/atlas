module Atlas.KeySchedule.ActivePairEncryptedFlight

module F = Atlas.KeySchedule.ServerFlightReplay
module Flight = Atlas.KeySchedule.ServerFlight
module Step = Atlas.KeySchedule.ActiveServerFlightStep
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module N = Atlas.KeySchedule.ActiveHandshake
module Src = Atlas.KeySchedule.ActiveAuthBranches
module Sib = Atlas.KeySchedule.ActiveSiblingRecords
module T = Atlas.KeySchedule.ActiveTrafficFinished
module R = Atlas.KeySchedule.Records
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module Send = TLS13.Impl.Server.Send
module Enc = Atlas.KeySchedule.Encoding
module Rec = TLS13.Record.Spec
module Flow = TLS13.Impl.Server.Driver.BufferedWorkflow

type unsigned = p:Atlas.KeySchedule.ActiveFlightWrite.phase{p = 0 \/ p = 1}
let fragment (p:unsigned) (chain:Flight.chain) : GTot B.bytes =
  W.serialize_handshake (if p = 0 then M.EncryptedExtensions [] else M.Certificate (Send.mk_cert_witness chain))

noeq type format (alg:C.aead_alg) = {
  sequence:nat;
  bytes:B.bytes;
  seal:Sib.operation alg B.bytes
}

let formatter (p:unsigned) (alg:C.aead_alg) (chain:Flight.chain) : GTot (format alg) =
  {sequence=p;bytes=fragment p chain;seal=Sib.seal_record alg p 16640}

type result = {reply:r:N.reply{N.Output? r}; transcript:B.bytes; seq:nat}

let written (#alg:C.aead_alg) (fmt:format alg) (prior:B.bytes) (ticks:pos) (cap:nat) (raw:B.bytes) : result =
  let status = if cap < B.length raw || ticks = 1 then N.Failure else N.Running in
  {reply=N.Output (B.take (min cap (B.length raw)) raw) status; transcript=B.append prior fmt.bytes; seq=fmt.sequence+1}

let write (#alg:C.aead_alg) (fmt:format alg) (prior:B.bytes) (ticks:pos) (cap:nat)
  (key:C.aead_key alg) (iv:C.aead_nonce) : result =
  written fmt prior ticks cap (fmt.seal key iv (Enc.from_bytes fmt.bytes))

let gate (p:unsigned) (prior:B.bytes) = F.public_ready p p (B.length prior) 0

let ready (src:Src.source) (p:unsigned) (st:CS.connection_state) (chain:Flight.chain) :
  Lemma (requires TLS13.Impl.Server.Types.server_end_to_end_invariant st /\ F.at_phase p st /\
    st.cs_model.model_config == src.cfg /\ st.cs_model.model_record.record_write.seq == p /\
    (match src.cfg.config_server with | None -> False | Some cfg -> cfg.server_certificate_chain == chain))
    (ensures (Step.enabled p st <==> gate p st.cs_model.model_handshake.hs_transcript)) =
  F.public_gate p st 0

private let clock (st:CS.connection_state{st.cs_model.model_control == CS.ControlHandshaking CS.HsServerEncryptedFlightSent})
  (raw:B.bytes) (ticks:pos) (cap:nat) :
  Lemma (let pc = if cap >= B.length raw then K.boundary (ticks-1) st else K.Stop Flow.HandshakeTransportFailed in
    E.status (E.Server pc) == (if cap < B.length raw || ticks = 1 then N.Failure else N.Running) /\
    (E.status (E.Server pc) == N.Running ==> ticks > 1 /\ pc == K.Tick (ticks-1))) =
  if cap < B.length raw then () else if ticks = 1 then () else ()

let exact (src:Src.source) (p:unsigned) (alg:C.aead_alg) (traffic:C.secret) (chain:Flight.chain)
  (x:E.local) (ticks:pos) (available cap:nat) :
  Lemma (requires E.synchronized x /\ x.pc == E.Server (K.Tick ticks) /\ Step.enabled p x.conn /\
    x.conn.cs_model.model_config == src.cfg /\ chain == Step.chain #p x.conn /\ Step.traffic #p x.conn == traffic /\
    x.conn.cs_model.model_record.record_write == R.traffic_state Rec.Handshake alg p traffic)
    (ensures (let q = E.server_flight_write src p x available cap in
      let v = write (formatter p alg chain) x.conn.cs_model.model_handshake.hs_transcript ticks cap
        (T.native alg traffic T.RecordKey) (T.native alg traffic T.RecordIV) in
      v.reply == N.Output q.emitted q.outcome /\ q.local'.conn.cs_model.model_handshake.hs_transcript == v.transcript /\
      q.local'.conn.cs_model.model_record.record_write == R.traffic_state Rec.Handshake alg v.seq traffic /\
      F.retained x.conn q.local'.conn /\
      F.at_phase (p+1) q.local'.conn /\ (q.outcome == N.Running ==> ticks > 1 /\ q.local'.pc == E.Server (K.Tick (ticks-1))))) =
  let st = x.conn in let id = src.cred.identity in let sk = src.cred.scalar in let l = Step.local p st cap in
  Step.generates p st cap id sk;
  F.advance_phase p id sk l;
  if p = 0 then F.extensions_step id sk Rec.Handshake alg p traffic l
  else F.certificate_step chain id sk Rec.Handshake alg p traffic (Some?.v src.cfg.config_server) l;
  assert (fragment p chain == W.serialize_handshake (Step.msg p st));
  Sib.server_write p st ticks available cap;
  clock l.after (Step.wire p st) ticks cap

module Commit = Atlas.KeySchedule.ActivePairInstallCommit

let cv_format (alg:C.aead_alg) (signature:Flight.signature) : GTot (format alg) =
  {sequence=2; bytes=W.serialize_handshake (M.CertificateVerify (Flight.certificate_verify signature)); seal=Sib.seal_record alg 2 16640}

let verify_exact (src:Src.source) (alg:C.aead_alg) (traffic:C.secret) (signature:Flight.signature)
  (x:E.local) (ticks:pos) (available cap:nat) :
  Lemma (requires E.synchronized x /\ x.pc == E.Server (K.Tick ticks) /\ Step.enabled 3 x.conn /\
    x.conn.cs_model.model_config == src.cfg /\ Step.traffic #3 x.conn == traffic /\
    x.conn.cs_model.model_handshake.hs_certificate_verify == Some (Flight.certificate_verify signature) /\
    x.conn.cs_model.model_record.record_write == R.traffic_state Rec.Handshake alg 2 traffic)
    (ensures (let q = E.server_flight_write src 3 x available cap in
      let v = write (cv_format alg signature) x.conn.cs_model.model_handshake.hs_transcript ticks cap
        (T.native alg traffic T.RecordKey) (T.native alg traffic T.RecordIV) in
      v.reply == N.Output q.emitted q.outcome /\ q.local'.conn.cs_model.model_handshake.hs_transcript == v.transcript /\
      q.local'.conn.cs_model.model_record.record_write == R.traffic_state Rec.Handshake alg v.seq traffic /\
      F.retained x.conn q.local'.conn /\ F.at_phase 4 q.local'.conn /\
      (q.outcome == N.Running ==> ticks > 1 /\ q.local'.pc == E.Server (K.Tick (ticks-1))))) =
  let st = x.conn in let id = src.cred.identity in let sk = src.cred.scalar in let l = Step.local 3 st cap in
  Step.generates 3 st cap id sk;
  F.advance_phase 3 id sk l;
  F.verify_step signature id sk Rec.Handshake alg 2 traffic l;
  assert ((cv_format alg signature).bytes == W.serialize_handshake (Step.msg 3 st));
  Sib.server_write 3 st ticks available cap;
  clock l.after (Step.wire 3 st) ticks cap

module Suffix = Atlas.KeySchedule.ActivePairFlightSuffix
module I = Atlas.KeySchedule.ActivePairInterleaving
module Chron = Atlas.KeySchedule.ActiveChronology
module A = Atlas.KeySchedule.Adaptive
module S = SSProve.Stopped
module D = SSProve.Distribution
module Ghost = Atlas.KeySchedule.ActiveGhostScore
open FStar.Real

let committed (#local:Type0) (b:N.limits) (server:N.sid) (blank:local) (u:N.world local)
  (cell:N.cell local) (offered:nat) (cap:nat{cap <= u.output_left}) (v:result) =
  Commit.output u server cell offered cap (min b.per_drive u.work_left) v.reply blank

let turn (#s:Type0) (#alg:C.aead_alg) (client server:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (w:N.world s) (c:N.cell s) (offered:nat) (cap:nat{cap <= w.output_left}) (remaining:nat)
  (fmt:format alg) (prior:B.bytes) (ticks:pos) (key:C.aead_key alg) (iv:C.aead_nonce)
  (go:result -> I.boundary s -> A.code) =
  let v = write fmt prior ticks cap key iv in
  let u = committed b server blank w c offered cap v in
  Suffix.run client server b k a remaining u (Suffix.next client server blank (go v))

let resumes (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat)
  (st:Chron.state E.local) (u:N.world E.local{I.agrees (Suffix.pair client server) st.world u}) (blank:E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (src:Src.source) (p:unsigned) (alg:C.aead_alg)
  (traffic:C.secret) (chain:Flight.chain) (prior:B.bytes) (ticks:pos)
  (go:result -> I.boundary E.local -> A.code) (step:S.handler TLS.Core.request TLS.Core.response TLS.Components.state)
  (state:TLS.Components.state) (test:S.result (bool & TLS.Components.state) -> Tot real) :
  Lemma (requires (let x = c.local in E.synchronized x /\ x.pc == E.Server (K.Tick ticks) /\ Step.enabled p x.conn /\
    x.conn.cs_model.model_config == src.cfg /\ chain == Step.chain #p x.conn /\ Step.traffic #p x.conn == traffic /\
    x.conn.cs_model.model_handshake.hs_transcript == prior /\
    x.conn.cs_model.model_record.record_write == R.traffic_state Rec.Handshake alg p traffic))
    (ensures (Some? (u.at server) /\ (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
      let q = E.server_flight_write src p c.local n cap in
      let w = (Chron.driven k st server c n cap work (N.Drive server offered cap) q).world in
      let fmt = formatter p alg chain in let key = T.native alg traffic T.RecordKey in let iv = T.native alg traffic T.RecordIV in
      let v = write fmt prior ticks cap key iv in
      let code = turn client server blank b k a u (Some?.v (u.at server)) offered cap remaining fmt prior ticks key iv go in
      D.expect (S.run code step state) test == Ghost.expect (I.until (Suffix.pair client server) b k a remaining w)
        (Suffix.score (Suffix.next client server blank (go v)) step state test)))) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
  let q = E.server_flight_write src p c.local n cap in
  exact src p alg traffic chain c.local ticks n cap;
  Commit.emitted client server b k st u blank c offered cap q;
  let real = (Chron.driven k st server c n cap work (N.Drive server offered cap) q).world in
  let v = write (formatter p alg chain) prior ticks cap (T.native alg traffic T.RecordKey) (T.native alg traffic T.RecordIV) in
  let shadow = Commit.output u server (Some?.v (u.at server)) offered cap work v.reply blank in
  Suffix.replay client server blank b k a remaining real shadow (go v) step state test
