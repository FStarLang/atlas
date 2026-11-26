module Atlas.KeySchedule.ActivePairWriterState

module N = Atlas.KeySchedule.ActiveHandshake
module SC = Atlas.KeySchedule.ActivePairSigningCommit
module W = Atlas.KeySchedule.ActivePairEncryptedFlight
module TW = Atlas.KeySchedule.ActiveTrafficWriter
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Call = Atlas.KeySchedule.ActiveSigningCall
module Sig = Atlas.KeySchedule.Signing
module P = Atlas.KeySchedule.ActivePrefix
module Flight = Atlas.KeySchedule.ServerFlight
module Replay = Atlas.KeySchedule.ServerFlightReplay
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

type phase =
  | InstallWrite | InstallRead | Extensions | Certificate | Sign
  | CertificateVerify : Flight.signature -> phase
  | Finished

type writer = {phase:phase; ticks:pos; transcript:B.bytes}
type progress =
  | Live : writer -> progress
  | Produced : B.bytes -> C.digest32 -> nat -> progress
  | AwaitClient : Atlas.KeySchedule.ActivePairServerTail.cursor -> progress
  | Closed

noeq type tools (alg:C.aead_alg) = {
  unsigned:W.unsigned -> W.format alg;
  signed:Flight.signature -> W.format alg;
  finished:TW.format alg;
  input:P.cv_input Atlas.KeySchedule.ActiveTranscriptBounds.limit;
  signer:Sig.functions;
  policy:Atlas.KeySchedule.RandomTrace.failure_policy
}

let provision (alg:C.aead_alg) (chain:Flight.chain) (signer:Sig.functions)
  (policy:Atlas.KeySchedule.RandomTrace.failure_policy) : GTot (f:tools alg{
    (forall p. f.unsigned p == W.formatter p alg chain) /\
    (forall sigbytes. f.signed sigbytes == W.cv_format alg sigbytes) /\
    TW.correct alg 3 f.finished /\ (forall t. f.input t == P.input_spec t) /\ f.signer == signer /\ f.policy == policy}) =
  let ee = W.formatter 0 alg chain in let cert = W.formatter 1 alg chain in
  let seal = Atlas.KeySchedule.ActiveSiblingRecords.seal_record alg 2 16640 in
  let encode = Atlas.KeySchedule.Finite.tabulate 72 (fun xs ->
    let bytes = Atlas.KeySchedule.Encoding.to_bytes xs in
    if 8 <= B.length bytes && B.length bytes <= 72 then (W.cv_format alg bytes).bytes else B.empty) B.empty in
  let signed (bytes:Flight.signature) : W.format alg =
    {W.sequence=2;bytes=encode (Atlas.KeySchedule.Encoding.from_bytes bytes);seal} in
  let exact (bytes:Flight.signature) : Lemma (signed bytes == W.cv_format alg bytes) =
    Atlas.KeySchedule.Encoding.bytes_inverse bytes in
  FStar.Classical.forall_intro exact;
  {unsigned=(fun p -> if p = 0 then ee else cert);signed;
   finished=TW.provision alg 3;input=P.concrete_input Atlas.KeySchedule.ActiveTranscriptBounds.limit;signer;policy}

let advance (w:writer) (phase:phase) (transcript:B.bytes) (status:N.status) =
  if w.ticks > 1 && status = N.Running then Live {phase;ticks=w.ticks-1;transcript} else Closed

let sign_next (w:writer) (reply:Call.reply) =
  match snd reply with
  | Some bytes -> if 8 <= B.length bytes && B.length bytes <= 72 then
      advance w (CertificateVerify bytes) w.transcript (SC.outcome w.ticks reply) else Closed
  | None -> Closed

let ready (w:writer) =
  let n = B.length w.transcript in
  match w.phase with
  | InstallWrite | InstallRead -> true
  | Extensions -> W.gate 0 w.transcript
  | Certificate -> W.gate 1 w.transcript
  | Sign -> n <= Atlas.KeySchedule.ActiveTranscriptBounds.limit
  | CertificateVerify sigbytes -> Replay.public_ready 3 2 n (B.length sigbytes)
  | Finished -> n <= Atlas.KeySchedule.ActiveTranscriptBounds.limit && Replay.public_ready 4 3 n 0

module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module IC = Atlas.KeySchedule.ActivePairInstallCommit
module PC = Atlas.KeySchedule.ActivePairProductionCommit

let scheduled (#l #s:Type0) (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (remaining:nat) (resume:I.boundary l -> s) (shadow:N.world l) : D.dist s =
  D.map (fun cut -> resume (Mon.boundary (Mask.redact client server blank cut)))
    (I.until (Mask.pair client server) b k a remaining shadow)

let sign_branch (#l #s:Type0) (#alg:C.aead_alg) (b:N.limits) (server:N.sid) (blank:l)
  (f:tools alg) (w:writer{w.phase == Sign /\ ready w}) (u:N.world l) (cell:N.cell l)
  (offered:nat) (cap:nat{cap <= u.output_left}) (schedule:progress -> N.world l -> s) (nonce:option Sig.nonce) =
  let reply = Call.observed f.signer (f.input w.transcript) nonce in
  schedule (sign_next w reply) (SC.commit u server cell offered cap (min b.per_drive u.work_left)
    blank w.ticks w.transcript reply)

let signing (#l #s:Type0) (#alg:C.aead_alg) (b:N.limits) (server:N.sid) (blank:l)
  (f:tools alg) (w:writer{w.phase == Sign /\ ready w}) (u:N.world l) (cell:N.cell l)
  (offered:nat) (cap:nat{cap <= u.output_left}) (schedule:progress -> N.world l -> s) :
  d:D.dist s{d == D.map (sign_branch b server blank f w u cell offered cap schedule)
    (Atlas.KeySchedule.ActiveCredentialProgram.signing_draw P.signing_nonces (f.policy u.rng 32))} =
  let draws = Atlas.KeySchedule.ActiveCredentialProgram.signing_draw P.signing_nonces (f.policy u.rng 32) in
  D.map (sign_branch b server blank f w u cell offered cap schedule) draws

let signing_expect (#l #s:Type0) (#alg:C.aead_alg) (b:N.limits) (server:N.sid) (blank:l)
  (f:tools alg) (w:writer{w.phase == Sign /\ ready w}) (u:N.world l) (cell:N.cell l)
  (offered:nat) (cap:nat{cap <= u.output_left}) (schedule:progress -> N.world l -> s)
  (test:s -> Tot FStar.Real.real) (value:option Sig.nonce -> Tot FStar.Real.real) :
  Lemma (requires forall nonce. test (sign_branch b server blank f w u cell offered cap schedule nonce) == value nonce)
    (ensures D.expect (signing b server blank f w u cell offered cap schedule) test ==
      D.expect (Atlas.KeySchedule.ActiveCredentialProgram.signing_draw P.signing_nonces (f.policy u.rng 32)) value) =
  D.expect_map_as (Atlas.KeySchedule.ActiveCredentialProgram.signing_draw P.signing_nonces (f.policy u.rng 32))
    (sign_branch b server blank f w u cell offered cap schedule) test value

let installation (#l #s:Type0) (b:N.limits) (server:N.sid) (blank:l) (w:writer)
  (u:N.world l) (cell:N.cell l) (offered:nat) (cap:nat{cap <= u.output_left})
  (schedule:progress -> N.world l -> s) =
  let next = if InstallWrite? w.phase then InstallRead else Extensions in
  let N.Output _ status = IC.reply w.ticks in
  schedule (advance w next w.transcript status)
    (IC.commit u server cell offered cap (min b.per_drive u.work_left) w.ticks blank)

let produced (#l #s:Type0) (b:N.limits) (server:N.sid) (blank:l) (w:writer)
  (u:N.world l) (cell:N.cell l) (offered:nat) (cap:nat{cap <= u.output_left})
  (schedule:progress -> N.world l -> s) (tag:C.digest32) (prefix:B.bytes) =
  schedule (Produced w.transcript tag (if cap < 58 then 0 else w.ticks-1))
    (PC.shadow b server blank u cell offered cap w.ticks prefix)

let finished_input (w:writer{ready w /\ Finished? w.phase}) : t:Hash.input{t == w.transcript} = w.transcript

let written (#l #s:Type0) (b:N.limits) (server:N.sid) (blank:l) (w:writer)
  (u:N.world l) (cell:N.cell l) (offered:nat) (cap:nat{cap <= u.output_left}) (schedule:progress -> N.world l -> s)
  (next:phase) (v:W.result) =
  let N.Output _ status = v.reply in
  schedule (advance w next v.transcript status) (W.committed b server blank u cell offered cap v)

let selected_turn (#l #s #turn:Type0) (#alg:C.aead_alg) (b:N.limits) (server:N.sid) (blank:l) (f:tools alg) (w:writer{ready w})
  (u:N.world l) (cell:N.cell l) (offered:nat) (cap:nat{cap <= u.output_left}) (schedule:progress -> N.world l -> s)
  (move:s -> turn) (draw:D.dist s -> turn) (seal:W.format alg -> (W.result -> s) -> turn)
  (send:Hash.input -> (C.digest32 -> B.bytes -> s) -> turn) (t:turn) : prop =
  let write next = written b server blank w u cell offered cap schedule next in
  match w.phase with
  | InstallWrite | InstallRead -> t == move (installation b server blank w u cell offered cap schedule)
  | Finished -> t == send (finished_input w) (produced b server blank w u cell offered cap schedule)
  | Extensions -> t == seal (f.unsigned 0) (write Certificate)
  | Certificate -> t == seal (f.unsigned 1) (write Sign)
  | Sign -> t == draw (signing b server blank f w u cell offered cap schedule)
  | CertificateVerify bytes -> t == seal (f.signed bytes) (write Finished)

let dispatch (#l #s #turn:Type0) (#alg:C.aead_alg)
  (b:N.limits) (server:N.sid) (blank:l) (f:tools alg) (w:writer{ready w})
  (u:N.world l) (cell:N.cell l) (offered:nat) (cap:nat{cap <= u.output_left})
  (schedule:progress -> N.world l -> s)
  (move:s -> turn) (draw:D.dist s -> turn)
  (seal:W.format alg -> (W.result -> s) -> turn)
  (send:Hash.input -> (C.digest32 -> B.bytes -> s) -> turn) :
  t:turn{selected_turn b server blank f w u cell offered cap schedule move draw seal send t} =
  let write fmt next = seal fmt (written b server blank w u cell offered cap schedule next) in
  match w.phase with
  | InstallWrite | InstallRead ->
    move (installation b server blank w u cell offered cap schedule)
  | Extensions -> write (f.unsigned 0) Certificate
  | Certificate -> write (f.unsigned 1) Sign
  | Sign -> draw (signing b server blank f w u cell offered cap schedule)
  | CertificateVerify sigbytes -> write (f.signed sigbytes) Finished
  | Finished ->
    send (finished_input w) (produced b server blank w u cell offered cap schedule)

let select (#l #s:Type0) (client server:N.sid) (blank:l) (w:writer) (cut:I.boundary l)
  (drive:(w:writer{ready w} -> u:N.world l -> N.cell l -> nat -> cap:nat{cap <= u.output_left} -> nat -> s)) =
  match Mon.boundary (Mask.redact client server blank cut) with
  | I.DriveAt u i offered cap remaining ->
    if i <> server || cap > u.output_left || u.work_left = 0 || not (ready w) then None else
    (match u.at i with
     | Some cell -> if cell.live && cell.side = N.Server then Some (drive w u cell offered cap remaining) else None
     | None -> None)
  | I.Ended _ -> None

let selected_drive (#l #s:Type0) (client server:N.sid) (blank:l) (w:writer{ready w}) (cut:I.boundary l)
  (drive:(w:writer{ready w} -> u:N.world l -> N.cell l -> nat -> cap:nat{cap <= u.output_left} -> nat -> s))
  (u:N.world l{u.work_left > 0}) (cell:N.cell l{u.at server == Some cell /\ cell.live /\ cell.side == N.Server})
  (offered:nat) (cap:nat{cap <= u.output_left}) (remaining:nat) :
  Lemma (requires Mon.boundary (Mask.redact client server blank cut) == I.DriveAt u server offered cap remaining)
    (ensures select client server blank w cut drive == Some (drive w u cell offered cap remaining)) = ()

module Tail = Atlas.KeySchedule.ActivePairServerTail
module Cmt = Atlas.KeySchedule.ActivePairClientCommit

let tail_cursor (input:Tail.ingress) (state:progress) : option Tail.cursor =
  match state with | Produced raw tag ticks -> if ticks > 0 then Some {Tail.phase=Tail.Install;ticks;raw=Tail.through raw tag;input} else None
  | AwaitClient v -> Some v | _ -> None

let tail_schedule (#l:Type0) (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (fuel:pos) (input:Tail.ingress) (rd:Atlas.KeySchedule.RecordRead.message_decoder)
  (finished:Atlas.KeySchedule.Finished.builder) (kc:TLS.Secrets.secret) (state:progress) (cut:I.boundary l) :
  option (progress & D.dist (I.boundary l)) =
  match cut,tail_cursor input state with | I.DriveAt w id offered cap remaining,Some v ->
    if id <> server || cap > w.output_left || w.work_left = 0 then None else
    (match w.at server with | None -> None | Some cell ->
      if not cell.live || cell.side <> N.Server then None else
      let n = min offered (B.length cell.pending) in
      let reply = Tail.drive rd finished kc width fuel v (B.take n cell.pending) in
      let next = match reply.next with | None -> Closed | Some pc -> AwaitClient pc in
      let shadow = Cmt.commit b server blank w cell offered cap reply.used reply.status in
      let cuts = I.until (Mask.pair client server) b k a remaining shadow in
      Some (next,D.map (fun z -> Mon.boundary (Mask.redact client server blank z)) cuts))
  | _ -> None

