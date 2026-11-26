module Atlas.KeySchedule.ReadReplay

module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module Write = Atlas.KeySchedule.WriteReplay
module BS = Common.BufferedStream
module W = TLS13.Wire.Spec
module L = FStar.List.Tot
module Seq = FStar.Seq
module U8 = FStar.UInt8

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type classifier = TLS.Types.bytes -> Tot bool
type reader = nat -> TLS.Types.bytes -> TLS.Types.bytes -> Tot TLS.Types.bytes
type status = | InputReady | ReadExhausted

type result = {
  received: TLS.Types.bytes;
  pending: TLS.Types.bytes;
  chunks: list TLS.Types.bytes;
  fuel_left: nat;
  status: status
}

let realizes (more:classifier) : prop =
  forall input. more input <==> W.record_prefix_incomplete (E.to_bytes input)

let record_more (input:TLS.Types.bytes) : bool =
  let bytes = E.to_bytes input in
  if B.length bytes < 5 then true
  else
    let b0 = Seq.index bytes 0 in
    let b1 = Seq.index bytes 1 in
    let b2 = Seq.index bytes 2 in
    let fragment = 256 * U8.v (Seq.index bytes 3) + U8.v (Seq.index bytes 4) in
    b1 = 0x03uy && (b2 = 0x03uy || (b0 = 0x16uy && b2 = 0x01uy)) &&
    fragment <= 16640 &&
    (b0 = 0x14uy || b0 = 0x15uy || b0 = 0x16uy || b0 = 0x17uy) &&
    B.length bytes < 5 + fragment

val record_more_realizes : unit -> Lemma (realizes record_more)

let rec run (fuel:nat) (more:classifier) (read:reader) (index:nat)
  (received pending:TLS.Types.bytes) : Tot result (decreases fuel) =
  if fuel = 0 then {received; pending; chunks=[]; fuel_left=0; status=ReadExhausted}
  else if more pending then
    let chunk = read index received pending in
    let rest = run (fuel-1) more read (index+1)
      (Write.extend received chunk) (Write.extend pending chunk) in
    {rest with chunks=chunk::rest.chunks}
  else {received; pending; chunks=[]; fuel_left=fuel; status=InputReady}

let rec policy (read:reader) (index:nat) (received pending:TLS.Types.bytes) (chunks:list B.bytes)
  : Tot prop (decreases chunks) =
  match chunks with
  | [] -> True
  | chunk::rest ->
    read index received pending == E.from_bytes chunk /\
    policy read (index+1) (Write.extend received (E.from_bytes chunk))
      (Write.extend pending (E.from_bytes chunk)) rest

val received_append (prefix pending:B.bytes) (chunks:list B.bytes)
  : Lemma (BS.received_after (B.append prefix pending) chunks ==
      B.append prefix (BS.received_after pending chunks))
      (decreases chunks)

val generate (fuel:nat) (more:classifier{realizes more}) (read:reader) (index:nat)
  (received pending:TLS.Types.bytes)
  : Lemma (let r = run fuel more read index received pending in
      let cs = L.map E.to_bytes r.chunks in
      policy read index received pending cs /\
      BS.reads_authorized W.record_prefix_incomplete (E.to_bytes pending) cs /\
      BS.received_after (E.to_bytes received) cs == E.to_bytes r.received /\
      BS.received_after (E.to_bytes pending) cs == E.to_bytes r.pending /\
      L.length cs + r.fuel_left == fuel)
      (decreases fuel)

val bounded (fuel:nat) (more:classifier) (read:reader) (index:nat)
  (received pending:TLS.Types.bytes)
  : Lemma
      (let result = run fuel more read index received pending in
       L.length result.chunks + result.fuel_left == fuel /\
       (result.status == ReadExhausted <==> result.fuel_left == 0) /\
       (result.status == InputReady ==> not (more result.pending)))
      (decreases fuel)

val journal (fuel left:nat) (more:classifier) (read:reader) (index:nat)
  (received pending:TLS.Types.bytes) (chunks:list B.bytes)
  : Lemma
      (requires realizes more /\ policy read index received pending chunks /\
        BS.reads_authorized W.record_prefix_incomplete (E.to_bytes pending) chunks /\
        L.length chunks + left == fuel /\
        (left > 0 ==> not (W.record_prefix_incomplete (BS.received_after (E.to_bytes pending) chunks))))
      (ensures run fuel more read index received pending ==
        {received=E.from_bytes (BS.received_after (E.to_bytes received) chunks);
         pending=E.from_bytes (BS.received_after (E.to_bytes pending) chunks);
         chunks=L.map E.from_bytes chunks;
         fuel_left=left; status=(if left = 0 then ReadExhausted else InputReady)})
      (decreases chunks)
