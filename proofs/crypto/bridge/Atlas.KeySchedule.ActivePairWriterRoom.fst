module Atlas.KeySchedule.ActivePairWriterRoom

module V = Atlas.KeySchedule.ActivePairWriterState
module O = Atlas.KeySchedule.ActivePairWriterOutputRound
module I = Atlas.KeySchedule.ActivePairWriterInstallRound
module Out = Atlas.KeySchedule.ActivePairEncryptedFlight
module Flight = Atlas.KeySchedule.ServerFlight
module Bounds = TLS13.Impl.ConnectionState.Bounds
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module N = Atlas.KeySchedule.ActiveHandshake
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module Boundary = Atlas.KeySchedule.ActivePairFlightBoundary
module Call = Atlas.KeySchedule.ActiveSigningCall

let ceiling (p:V.phase) : nat =
  match p with
  | V.InstallWrite | V.InstallRead | V.Extensions -> 16762
  | V.Certificate -> 16762 + 6
  | V.Sign | V.CertificateVerify _ -> 16762 + 19 + Bounds.max_server_certificate_chain_len
  | V.Finished -> 16762 + Flight.suffix_bound

let room (w:V.writer) = B.length w.transcript <= ceiling w.phase
let retained (p:V.progress) : prop = match p with | V.Live w -> room w | _ -> True

let ready (w:V.writer) : Lemma (requires room w) (ensures V.ready w) =
  match w.phase with
  | V.InstallWrite | V.InstallRead | V.Extensions | V.Certificate | V.Sign | V.CertificateVerify _ | V.Finished -> ()

let issued (ticks:pos) (out:Hello.receipt) :
  Lemma (requires (match out.issued with | None -> True | Some (_,raw) -> B.length raw <= 16762))
    (ensures retained (Boundary.after_hello ticks out)) =
  match out.issued,out.reply with | Some (_,raw),N.Output _ N.Running -> () | _ -> ()

let install (w:I.install) : Lemma (requires room w) (ensures retained (I.successor w)) =
  match w.phase with | V.InstallWrite | V.InstallRead -> ()

let sign (w:V.writer{V.Sign? w.phase}) (reply:Call.reply) :
  Lemma (requires room w) (ensures retained (V.sign_next w reply)) =
  match snd reply with | None -> () | Some bytes -> ()

let write (w:O.writing) (alg:C.aead_alg) (chain:Flight.chain) (cap:nat)
  (key:C.aead_key alg) (iv:C.aead_nonce) :
  Lemma (requires room w)
    (ensures retained (O.successor w (Out.write (O.format w alg chain) w.transcript w.ticks cap key iv))) =
  Flight.unsigned_length chain;
  match w.phase with
  | V.Extensions -> ()
  | V.Certificate -> ()
  | V.CertificateVerify bytes -> Flight.length chain bytes

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module W = Atlas.KeySchedule.ActivePairWriterSteps
module Sign = Atlas.KeySchedule.ActivePairWriterSign
module Src = Atlas.KeySchedule.ActiveAuthBranches
module Tail = Atlas.KeySchedule.ActivePairServerTail
module Addr = Atlas.KeySchedule.ActiveReceiptFrame
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Inst = Atlas.KeySchedule.ActiveServerInstallStep
module Step = Atlas.KeySchedule.ActiveServerFlightStep
module Tr = Atlas.KeySchedule.ActiveTrafficFinished

// Only pre-signing phases need to retain the credential selection. The handle
// and unread transport state are still needed when Finished is produced.
let context (src:Src.source) (h:H.handle) (input:Tail.ingress) (w:V.writer) (x:E.local) : prop =
  room w /\ Addr.address x.conn == Some h /\ input.physical == x.physical /\ input.ahead == x.ahead /\
  (match w.phase with | V.CertificateVerify _ | V.Finished -> True | _ -> Sign.credential src.cred.identity x.conn)

let framed (src:Src.source) (h:H.handle) (input:Tail.ingress) (p:V.progress) (x:E.local) : prop =
  match p with | V.Live w -> context src h input w x | V.Closed -> True | _ -> False

let installing (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (h:H.handle) (input:Tail.ingress)
  (w:I.install) (x:E.local{W.aligned src alg kc ks w x /\ context src h input w x}) (n cap:nat) :
  Lemma (Inst.enabled x.conn /\ (let q = E.server_install x n cap in framed src h input (I.successor w) q.local')) =
  W.install src alg kc ks w x n cap; install w;
  Inst.generates x.conn B.empty B.empty;
  Addr.nonflight B.empty B.empty (Inst.step x.conn);
  let q = E.server_install x n cap in
  assert (q.local'.conn.cs_model.model_handshake.hs_server_selection == x.conn.cs_model.model_handshake.hs_server_selection);
  match w.phase with | V.InstallWrite | V.InstallRead -> ()

let sealing (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (h:H.handle) (input:Tail.ingress)
  (chain:Flight.chain{match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False})
  (w:O.writing) (x:E.local{W.aligned src alg kc ks w x /\ context src h input w x}) (n cap:nat) :
  Lemma (let q = O.native src alg kc ks chain w x n cap in
    let out = Out.write (O.format w alg chain) w.transcript w.ticks cap (Tr.native alg ks Tr.RecordKey) (Tr.native alg ks Tr.RecordIV) in
    framed src h input (O.successor w out) q.local') =
  let q = O.native src alg kc ks chain w x n cap in let p = W.stage w.phase in
  write w alg chain cap (Tr.native alg ks Tr.RecordKey) (Tr.native alg ks Tr.RecordIV);
  Step.generates p x.conn cap src.cred.identity src.cred.scalar;
  Addr.nonflight src.cred.identity src.cred.scalar (Step.step p x.conn cap);
  match w.phase with | V.Extensions | V.Certificate | V.CertificateVerify _ -> ()

module Signed = Atlas.KeySchedule.ActiveBufferedSigner
module SQ = Atlas.KeySchedule.ActiveServerSignQuantum
module Prefix = Atlas.KeySchedule.ActivePrefix
module Sig = Atlas.KeySchedule.Signing
module Trace = TLS13.Impl.Server.HandshakeTrace

let signing (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (h:H.handle) (input:Tail.ingress)
  (chain:Flight.chain{match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False})
  (w:V.writer{V.Sign? w.phase}) (x:Signed.endpoint{W.aligned src alg kc ks w x /\ context src h input w x})
  (#n #cap:nat) (q:Signed.result n cap) (pc:V.progress{Sign.generated src w x q pc}) :
  Lemma (framed src h input pc q.local') =
  ready w; Sign.ready src alg kc ks w x chain;
  eliminate exists (nonce:option Sig.nonce).
    (let reply = Call.observed src.signer (Prefix.input_spec w.transcript) nonce in
     Signed.resume x (SQ.concrete x.conn w.ticks n cap) reply == Some q /\ pc == V.sign_next w reply)
  with (
    let reply = Call.observed src.signer (Prefix.input_spec w.transcript) nonce in
    Signed.actual x w.ticks src chain n cap (SQ.concrete x.conn w.ticks n cap) nonce;
    sign w reply;
    eliminate exists (s:Trace.step). Trace.valid src.cred.identity src.cred.scalar s /\ s.before == x.conn /\ s.after == q.local'.conn
      with (Addr.server src.cred.identity src.cred.scalar s);
    match snd reply with | None -> () | Some bytes -> ())

module TS = Atlas.KeySchedule.ActivePairServerTailSteps
module Cut = Atlas.KeySchedule.ActivePairJournalCut
module Chron = Atlas.KeySchedule.ActiveChronology
module Chain = Atlas.KeySchedule.ActiveSessionChain

let active (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (h:H.handle)
  (input:Tail.ingress) (pc:V.progress) (x:E.local) : prop =
  match pc with
  | V.Live w -> W.aligned src alg kc ks w x /\ context src h input w x
  | _ -> (match V.tail_cursor input pc with | Some v -> TS.aligned alg kc v x | None -> False)

// A disconnect between selected drives can make a cell dead, but cannot turn
// a terminal journal entry back into a live server operation.
let recorded (server:N.sid) (pt:option N.point) (ok:E.local -> prop) (st:Chron.state E.local) : prop =
  match Cut.last server st with
  | Some (N.Server,who,x,live) -> pt == who /\ (live ==> ok x)
  | _ -> False

let selected (server:N.sid) (pt:option N.point) (ok:E.local -> prop)
  (post:Chron.state E.local{recorded server pt ok post})
  (st:Chron.state E.local{Cut.last server st == Cut.last server post})
  (cell:N.cell E.local{st.world.at server == Some cell /\ cell.live}) :
  Lemma (cell.side == N.Server /\ cell.intended == pt /\ ok cell.local) =
  assert (Chain.slot st.world st.past server);
  match Cut.last server post with | Some (N.Server,_,_,_) -> () | _ -> false_elim ()

module Start = Atlas.KeySchedule.ActivePairWriterStart
module Mixed = Atlas.KeySchedule.ActiveMixedRefresh
module Hdr = Atlas.KeySchedule.ActivePairHello
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module Nodes = Atlas.KeySchedule.NoPSKExecution
module Key = Atlas.KeySchedule.ActivePairHandshakeKeys
module Mat = Atlas.KeySchedule.Derivations
module Install = Atlas.KeySchedule.ActivePairServerInstall
module CS = TLS13.Spec.StateMachine

let refresh (src:Src.source) (ticks:pos) (ep:Mixed.endpoint src ticks)
  (av cap:nat) (draw:B.bytes_of_len 128) (f:X.functions{X.realizes f}) (sk:C.x25519_private) :
  Lemma (requires Hdr.classical ep.conn sk /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn))
    (ensures (let out = Hello.native src ticks ep av cap (Some draw) in
      match out.issued with | None -> True | Some (y,raw) ->
      let ss = f.shared sk (f.public (Hello.exponent draw)) in Some? ss /\
      (let u = DH.encode (f.public sk) in let args = Enc.from_bytes raw in
       let kc,ks = Key.answers (Nodes.make_nodes u y args args) (Mat.atlas (Some?.v ss) raw raw) in
       let alg = CS.aead_alg_of_cipher_suite (Hdr.header_of ep.conn).suite in
       let q = Mixed.issue src ticks ep av cap (Some draw) in
       B.length (Install.decode kc) == 32 /\ B.length (Install.decode ks) == 32 /\
       (q.outcome == N.Running ==> active src alg (Install.decode kc) (Install.decode ks) (H.address u y args)
         {Tail.physical=ep.physical;ahead=ep.ahead} (Boundary.after_hello ticks out) q.local')))) =
  Start.issued src ticks ep av cap draw f sk;
  Hello.agrees src ticks ep av cap f sk (Hdr.builder (Hdr.header_of ep.conn)) (Some draw);
  let out = Hello.native src ticks ep av cap (Some draw) in
  let q = Mixed.issue src ticks ep av cap (Some draw) in
  match out.issued with | None -> () | Some (y,raw) ->
    issued ticks out;
    if q.outcome = N.Running then (
      let w:V.writer = {phase=V.InstallWrite;ticks=ticks-1;transcript=raw} in
      assert (Boundary.after_hello ticks out == V.Live w);
      let u = DH.encode (f.public sk) in let args = Enc.from_bytes raw in
      let ss = Some?.v (f.shared sk (f.public (Hello.exponent draw))) in
      let kc,ks = Key.answers (Nodes.make_nodes u y args args) (Mat.atlas ss raw raw) in
      let alg = CS.aead_alg_of_cipher_suite (Hdr.header_of ep.conn).suite in
      let input:Tail.ingress = {physical=ep.physical;ahead=ep.ahead} in
      assert (W.aligned src alg (Install.decode kc) (Install.decode ks) w q.local');
      assert (context src (H.address u y args) input w q.local'))

let running (#n #cap:nat) (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (h:H.handle)
  (input:Tail.ingress) (pc:V.progress) (q:N.quantum E.local N.Server n cap) : prop =
  q.outcome == N.Running ==> active src alg kc ks h input pc q.local'

let live (#n #cap:nat) (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (h:H.handle)
  (input:Tail.ingress) (pc:V.progress) (q:N.quantum E.local N.Server n cap) :
  Lemma (requires W.continues src alg kc ks q pc /\ framed src h input pc q.local')
    (ensures running src alg kc ks h input pc q) =
  match pc with | V.Live _ | V.Closed -> () | _ -> false_elim ()

let finish (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (h:H.handle) (input:Tail.ingress)
  (w:V.writer{V.Finished? w.phase}) (x:E.local{active src alg kc ks h input (V.Live w) x}) (n cap:nat) :
  Lemma (Atlas.KeySchedule.ActiveServerFinishedWrite.enabled x.conn /\
    (let q = E.server_finished_write src x n cap in
     let tag = Atlas.KeySchedule.ActiveServerFinishedWrite.tag x.conn in
     running src alg kc ks h input (V.Produced w.transcript tag (if cap < 58 then 0 else w.ticks-1)) q)) =
  ready w; TS.start src alg kc ks w x n cap input

let journal (server:N.sid) (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (h:H.handle)
  (input:Tail.ingress) (pc:V.progress) (b:N.limits) (k:N.kernel E.local) (st:Chron.state E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live})
  (o:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Server (min o (B.length c.pending)) cap{running src alg kc ks h input pc q}) :
  Lemma (let n = min o (B.length c.pending) in
    let post = Chron.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server o cap) q in
    recorded server c.intended (active src alg kc ks h input pc) post) =
  let n = W.offered_length o c.pending in let work = min b.per_drive st.world.work_left in
  let post = Chron.driven k st server c n cap work (N.Drive server o cap) q in
  assert (Cut.last server post == Some (N.Server,c.intended,q.local',q.outcome = N.Running))
