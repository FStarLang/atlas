module Atlas.KeySchedule.ActivePairWriterDispatch

module Room = Atlas.KeySchedule.ActivePairWriterRoom
module V = Atlas.KeySchedule.ActivePairWriterState
module W = Atlas.KeySchedule.ActivePairWriterSteps
module F = Atlas.KeySchedule.ServerFlightReplay
module ST = TLS13.Impl.Server.Types
module Sch = TLS13.Impl.Server.Schedule
module CS = TLS13.Spec.StateMachine
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module C = TLS13.Crypto.Spec
module Src = Atlas.KeySchedule.ActiveAuthBranches
module B = TLS13.Bytes

let kind (phase:V.phase) = match phase with
  | V.InstallWrite -> ST.LocalInstallServerHandshakeTrafficKeys
  | V.InstallRead -> ST.LocalInstallClientHandshakeTrafficKeys
  | _ -> F.phase_kind (W.stage phase)

let decision (st:CS.connection_state) (a:ST.next_local_action) =
  Sch.flight_decision st a /\ ST.next_local_action_sound st a

private let unique (p:F.phase) (st:CS.connection_state{F.at_phase p st /\ F.phase_gate p st})
  (a:ST.next_local_action{decision st a}) :
  Lemma (a.next_local_ready /\ a.next_local_kind == F.phase_kind p) =
  assert (Sch.local_available st);
  match a.next_local_kind with
  | ST.LocalStartServer | ST.LocalSelectServerParameters | ST.LocalDeriveSharedSecret | ST.LocalSendServerHello
  | ST.LocalInstallServerHandshakeTrafficKeys | ST.LocalInstallClientHandshakeTrafficKeys
  | ST.LocalInstallServerApplicationTrafficKeys | ST.LocalInstallClientApplicationTrafficKeys
  | ST.LocalSendEncryptedExtensions | ST.LocalSendCertificate | ST.LocalSignCertificateVerify
  | ST.LocalSendCertificateVerify | ST.LocalSendServerFinished -> ()

// Quantifies over the result of the Pulse scheduler, not a choice provided
// by the reduction. In particular the second key install precedes Extensions.
let exact (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (w:V.writer{Room.room w})
  (ep:E.local{W.aligned src alg kc ks w ep}) (a:ST.next_local_action{decision ep.conn a}) :
  Lemma (a.next_local_ready /\ a.next_local_kind == kind w.phase) =
  Room.ready w;
  match w.phase with
  | V.InstallWrite ->
    assert (Sch.installation_kind ep.conn == Some ST.LocalInstallServerHandshakeTrafficKeys)
  | V.InstallRead ->
    assert (Sch.installation_kind ep.conn == Some ST.LocalInstallClientHandshakeTrafficKeys)
  | V.Extensions -> F.public_gate 0 ep.conn 0; unique 0 ep.conn a
  | V.Certificate -> F.public_gate 1 ep.conn 0; unique 1 ep.conn a
  | V.Sign -> F.public_gate 2 ep.conn 0; unique 2 ep.conn a
  | V.CertificateVerify bytes -> F.public_gate 3 ep.conn (B.length bytes); unique 3 ep.conn a
  | V.Finished -> F.public_gate 4 ep.conn 0; unique 4 ep.conn a

module Tail = Atlas.KeySchedule.ActivePairServerTail
module TS = Atlas.KeySchedule.ActivePairServerTailSteps
module K = Atlas.KeySchedule.ActiveServerClock

let tail (alg:C.aead_alg) (kc:C.secret) (v:Tail.cursor)
  (ep:E.local{TS.aligned alg kc v ep}) (a:ST.next_local_action{decision ep.conn a}) :
  Lemma (match v.phase with
    | Tail.Install -> ep.pc == E.Server (K.Tick v.ticks) /\ a.next_local_ready /\
        a.next_local_kind == ST.LocalInstallServerApplicationTrafficKeys
    | Tail.Probe -> ep.pc == E.Server (K.Tick v.ticks) /\ not a.next_local_ready
    | Tail.Read -> ep.pc == E.Server (K.Read v.ticks) /\ E.reads ep) =
  match v.phase with
  | Tail.Install -> assert (Sch.installation_kind ep.conn == Some ST.LocalInstallServerApplicationTrafficKeys)
  | Tail.Read -> ()
  | Tail.Probe ->
    assert (ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent);
    if a.next_local_ready then match a.next_local_kind with
    | ST.LocalStartServer | ST.LocalSelectServerParameters | ST.LocalDeriveSharedSecret | ST.LocalSendServerHello
    | ST.LocalInstallServerHandshakeTrafficKeys | ST.LocalInstallClientHandshakeTrafficKeys
    | ST.LocalInstallServerApplicationTrafficKeys | ST.LocalInstallClientApplicationTrafficKeys
    | ST.LocalSendEncryptedExtensions | ST.LocalSendCertificate | ST.LocalSignCertificateVerify
    | ST.LocalSendCertificateVerify | ST.LocalSendServerFinished -> false_elim ()

module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module Flight = Atlas.KeySchedule.ServerFlight
module Out = Atlas.KeySchedule.ActivePairWriterOutputRound
module Sign = Atlas.KeySchedule.ActiveBufferedSigner
module SQ = Atlas.KeySchedule.ActiveServerSignQuantum
module Inst = Atlas.KeySchedule.ActiveServerInstallStep
module Seal = Atlas.KeySchedule.ActiveServerFlightStep
module Finish = Atlas.KeySchedule.ActiveServerFinishedWrite
module Prefix = Atlas.KeySchedule.ActivePrefix
module Limit = Atlas.KeySchedule.ActiveTranscriptBounds
module IO = Atlas.KeySchedule.ActiveReadSchedule
module RT = TLS13.Crypto.RandomTrace
module SZ = FStar.SizeT

type op = | Install | Write : Atlas.KeySchedule.ActiveFlightWrite.phase -> op | Sign | Finish | Probe | Read

let select (ep:E.local) (a:ST.next_local_action) =
  match ep.pc with
  | E.Server (K.Read _) -> Some Read
  | E.Server (K.Tick _) ->
    if not a.next_local_ready then Some Probe else
    (match a.next_local_kind with
     | ST.LocalInstallServerHandshakeTrafficKeys | ST.LocalInstallClientHandshakeTrafficKeys
     | ST.LocalInstallServerApplicationTrafficKeys -> Some Install
     | ST.LocalSendEncryptedExtensions -> Some (Write 0)
     | ST.LocalSendCertificate -> Some (Write 1)
     | ST.LocalSignCertificateVerify -> Some Sign
     | ST.LocalSendCertificateVerify -> Some (Write 3)
     | ST.LocalSendServerFinished -> Some Finish
     | _ -> None)
  | _ -> None

let enabled (src:Src.source) (chain:Flight.chain) (ep:Sign.endpoint) (op:op) : prop =
  E.synchronized ep /\
  (match ep.pc,op with
   | E.Server (K.Read _),Read -> E.reads ep
   | E.Server (K.Tick ticks),_ -> ticks > 0 /\
     (match op with
      | Install -> Inst.enabled ep.conn
      | Write p -> Seal.enabled p ep.conn /\ ep.conn.cs_model.model_config == src.cfg
      | Finish -> Finish.enabled ep.conn /\ ep.conn.cs_model.model_config == src.cfg
      | Sign -> Sign.ready ep ticks src chain /\ B.length ep.conn.cs_model.model_handshake.hs_transcript <= Limit.limit
      | Probe -> IO.read_phase ep.conn /\ not (Sch.local_available ep.conn)
      | Read -> False)
   | _ -> False)

let drive (src:Src.source) (chain:Flight.chain) (ep:Sign.endpoint) (which:op{enabled src chain ep which})
  (input:B.bytes) (cap:nat) (history:RT.trace) (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0})
  (net app:B.bytes) (cv:Prefix.cv_input Limit.limit{forall t. cv t == Prefix.input_spec t}) (fail:D.weight) :
  GTot (N.law (N.quantum E.local N.Server (B.length input) cap)) =
  let n = B.length input in
  match which with
  | Install -> D.Return (E.server_install ep n cap)
  | Write p -> D.Return (E.server_flight_write src p ep n cap)
  | Finish -> D.Return (E.server_finished_write src ep n cap)
  | Probe -> D.Return (E.server_probe ep n cap)
  | Read -> D.Return (E.read ep history input cap width fuel net app)
  | Sign ->
    let E.Server (K.Tick ticks) = ep.pc in
    Sign.native ep ticks src chain n cap (SQ.concrete ep.conn ticks n cap) cv fail

let writer_op (p:V.phase) = match p with
  | V.InstallWrite | V.InstallRead -> Install | V.Extensions -> Write 0 | V.Certificate -> Write 1
  | V.Sign -> Sign | V.CertificateVerify _ -> Write 3 | V.Finished -> Finish

let writer (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (h:Atlas.KeySchedule.ActiveFinishedInstall.handle)
  (input:Tail.ingress) (w:V.writer) (ep:Sign.endpoint{Room.active src alg kc ks h input (V.Live w) ep})
  (a:ST.next_local_action{decision ep.conn a})
  (chain:Flight.chain{match src.cfg.config_server with | Some c -> c.server_certificate_chain == chain | None -> False}) :
  Lemma (select ep a == Some (writer_op w.phase) /\ enabled src chain ep (writer_op w.phase)) =
  exact src alg kc ks w ep a; Room.ready w;
  match w.phase with
  | V.InstallWrite | V.InstallRead -> W.install src alg kc ks w ep 0 0
  | V.Sign -> Atlas.KeySchedule.ActivePairWriterSign.ready src alg kc ks w ep chain
  | V.Finished -> W.finished src alg kc ks w ep
  | V.Extensions | V.Certificate | V.CertificateVerify _ ->
    let _ = Out.native src alg kc ks chain w ep 0 0 in ()

module I = Atlas.KeySchedule.ActivePairWriterInstallRound
module Enc = Atlas.KeySchedule.ActivePairEncryptedFlight
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Gen = Atlas.KeySchedule.ActivePairWriterSign

let flight (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (h:Atlas.KeySchedule.ActiveFinishedInstall.handle)
  (saved:Tail.ingress) (w:V.writer) (ep:Sign.endpoint{Room.active src alg kc ks h saved (V.Live w) ep})
  (a:ST.next_local_action{decision ep.conn a})
  (chain:Flight.chain{match src.cfg.config_server with | Some c -> c.server_certificate_chain == chain | None -> False})
  (input:B.bytes) (cap:nat) (history:RT.trace) (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (cv:Prefix.cv_input Limit.limit{forall t. cv t == Prefix.input_spec t}) (fail:D.weight) :
  Lemma (V.ready w /\ (match select ep a with | None -> False | Some which ->
    enabled src chain ep which /\
    (let d = drive src chain ep which input cap history width fuel net app cv fail in let n = B.length input in
     let ok = Room.running src alg kc ks h saved in
     match w.phase with
     | V.InstallWrite | V.InstallRead -> Inst.enabled ep.conn /\ (let q = E.server_install ep n cap in
       d == D.Return q /\ ok (I.successor w) q)
     | V.Extensions | V.Certificate | V.CertificateVerify _ ->
       let q = Out.native src alg kc ks chain w ep n cap in
       let out = Enc.write (Out.format w alg chain) w.transcript w.ticks cap (Tr.native alg ks Tr.RecordKey) (Tr.native alg ks Tr.RecordIV) in
       d == D.Return q /\ ok (Out.successor w out) q
     | V.Finished -> Finish.enabled ep.conn /\ (let q = E.server_finished_write src ep n cap in
       d == D.Return q /\ ok (V.Produced w.transcript (Finish.tag ep.conn) (if cap < 58 then 0 else w.ticks-1)) q)
     | V.Sign -> Sign.ready ep w.ticks src chain /\
       d == Sign.native ep w.ticks src chain n cap (SQ.concrete ep.conn w.ticks n cap) cv fail /\
       (forall q pc. Gen.generated src w ep q pc /\ W.continues src alg kc ks q pc ==> ok pc q)))) =
  Room.ready w; writer src alg kc ks h saved w ep a chain;
  let n = B.length input in
  match w.phase with
  | V.InstallWrite | V.InstallRead ->
    W.install src alg kc ks w ep n cap; Room.installing src alg kc ks h saved w ep n cap;
    Room.live src alg kc ks h saved (I.successor w) (E.server_install ep n cap)
  | V.Extensions | V.Certificate | V.CertificateVerify _ ->
    let q = Out.native src alg kc ks chain w ep n cap in
    let out = Enc.write (Out.format w alg chain) w.transcript w.ticks cap (Tr.native alg ks Tr.RecordKey) (Tr.native alg ks Tr.RecordIV) in
    Room.sealing src alg kc ks h saved chain w ep n cap;
    Room.live src alg kc ks h saved (Out.successor w out) q
  | V.Finished -> Room.finish src alg kc ks h saved w ep n cap
  | V.Sign ->
    introduce forall (q:Sign.result n cap) (pc:V.progress).
      Gen.generated src w ep q pc /\ W.continues src alg kc ks q pc ==> Room.running src alg kc ks h saved pc q
    with (if Gen.generated src w ep q pc /\ W.continues src alg kc ks q pc then (
      Room.signing src alg kc ks h saved chain w ep q pc; Room.live src alg kc ks h saved pc q))

let after_finished (src:Src.source) (alg:C.aead_alg) (kc:C.secret) (v:Tail.cursor)
  (ep:Sign.endpoint{TS.aligned alg kc v ep})
  (a:ST.next_local_action{v.phase <> Tail.Read ==> decision ep.conn a}) (chain:Flight.chain)
  (input:B.bytes) (cap:nat) (history:RT.trace) (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (cv:Prefix.cv_input Limit.limit{forall t. cv t == Prefix.input_spec t}) (fail:D.weight) :
  Lemma (match select ep a with | None -> False | Some which -> enabled src chain ep which /\
    drive src chain ep which input cap history width fuel net app cv fail ==
    D.Return (TS.native alg kc v ep history input cap width fuel net app)) =
  match v.phase with | Tail.Read -> () | Tail.Install | Tail.Probe -> tail alg kc v ep a
