module Atlas.KeySchedule.ReadReplay

module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module Write = Atlas.KeySchedule.WriteReplay
module L = FStar.List.Tot
module W = TLS13.Wire.Spec
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let record_more_realizes () =
  let law (input:TLS.Types.bytes)
    : Lemma (record_more input <==> W.record_prefix_incomplete (E.to_bytes input)) =
    if L.length input >= 5 then W.lemma_read_u16_definition (E.to_bytes input) 3 in
  FStar.Classical.forall_intro law

let rec received_append prefix pending chunks =
  match chunks with
  | [] -> ()
  | chunk::rest ->
    Seq.append_assoc prefix pending chunk;
    received_append prefix (B.append pending chunk) rest

let rec generate fuel more read index received pending =
  if fuel > 0 && more pending then (
    let chunk = read index received pending in
    E.bytes_roundtrip chunk;
    E.bytes_inverse (B.append (E.to_bytes received) (E.to_bytes chunk));
    E.bytes_inverse (B.append (E.to_bytes pending) (E.to_bytes chunk));
    generate (fuel-1) more read (index+1) (Write.extend received chunk) (Write.extend pending chunk))

let rec bounded fuel more read index received pending =
  if fuel > 0 && more pending then
    let chunk = read index received pending in
    bounded (fuel-1) more read (index+1) (Write.extend received chunk) (Write.extend pending chunk)

let rec journal fuel left more read index received pending chunks =
  match chunks with
  | [] ->
    E.bytes_roundtrip received;
    E.bytes_roundtrip pending
  | chunk::rest ->
    let remaining_fuel : nat = fuel-1 in
    assert (L.length rest + left == remaining_fuel);
    E.bytes_inverse chunk;
    E.bytes_inverse (B.append (E.to_bytes received) chunk);
    E.bytes_inverse (B.append (E.to_bytes pending) chunk);
    journal remaining_fuel left more read (index+1)
      (Write.extend received (E.from_bytes chunk)) (Write.extend pending (E.from_bytes chunk)) rest
