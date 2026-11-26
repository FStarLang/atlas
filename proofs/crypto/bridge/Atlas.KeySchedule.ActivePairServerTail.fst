module Atlas.KeySchedule.ActivePairServerTail

module N = Atlas.KeySchedule.ActiveHandshake
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finished
module R = Atlas.KeySchedule.RecordRead
module S = Atlas.KeySchedule.ServerInput
module A = Atlas.KeySchedule.ActiveServerInput
module RR = Atlas.KeySchedule.ReadReplay
module IO = Atlas.KeySchedule.ActiveReadSchedule
module M = TLS13.Messages
module ST = TLS13.Impl.Server.Types
module K = Atlas.KeySchedule.ActiveServerClock
module Flow = TLS13.Impl.Server.Driver.BufferedWorkflow

#set-options "--z3rlimit 10"

type pending = b:B.bytes{B.length b <= A.capacity}
type ingress = {physical:B.bytes; ahead:pending}
type phase = | Install | Probe | Read
type cursor = {phase:phase;ticks:pos;raw:B.bytes;input:ingress}
type receipt = {next:option cursor;status:N.status;used:nat}
let meta:S.metadata = {finished_seen=false;master_present=true;application_present=true}

let finished_builder () : GTot (f:F.builder{F.realizes Atlas.KeySchedule.ActiveTranscriptBounds.limit f}) =
  F.concrete Atlas.KeySchedule.ActiveTranscriptBounds.limit

let record_decoder (alg:C.aead_alg) : GTot (d:R.message_decoder{R.message_realizes A.capacity alg 0 d}) =
  R.message_concrete A.capacity alg 0

let through (raw:B.bytes) (tag:C.digest32) = B.append raw (E.to_bytes (F.wire tag))

let outcome (ticks:pos) (left:nat) (status:ST.server_status) (ccs:bool) =
  if left = 0 then K.Stop Flow.HandshakeExhausted
  else if status <> ST.StepOk then K.Stop Flow.HandshakeStepFailed
  else if ticks = 1 then K.Stop Flow.HandshakeExhausted
  else if ccs then K.Tick (ticks-1) else K.Stop Flow.HandshakeOk

let drive (rd:R.message_decoder) (finished:F.builder) (client:TLS.Secrets.secret)
  (width:nat -> nat) (fuel:pos) (v:cursor) (input:B.bytes) : r:receipt{r.used <= B.length input} =
  match v.phase with
  | Install -> if v.ticks = 1 then {next=None;status=N.Failure;used=0}
    else {next=Some {v with phase=Probe;ticks=v.ticks-1};status=N.Running;used=0}
  | Probe -> {next=Some {v with phase=Read};status=N.Running;used=0}
  | Read ->
    let fifo = IO.receive input v.input.physical v.input.ahead A.capacity fuel width in
    let wire = E.from_bytes fifo.buffered in
    let status,count = if fifo.left = 0 then ST.NeedMoreInput,0 else
      S.dispatch RR.record_more rd finished meta 0 (E.from_bytes v.raw) client wire in
    let ccs = match rd wire client with | Some (_,M.TlsChangeCipherSpec) -> true | _ -> false in
    let pc = outcome v.ticks fifo.left status ccs in
    {used=fifo.used;status=K.public_status pc;next=(match pc with
      | K.Tick t -> if t > 0 then Some {raw=v.raw;phase=Probe;ticks=t;
        input={physical=fifo.physical;ahead=B.drop (min count (B.length fifo.buffered)) fifo.buffered}} else None
      | _ -> None)}
