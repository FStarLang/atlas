module Atlas.KeySchedule.RecordRead

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module L = FStar.List.Tot
module M = TLS13.Messages
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let concrete limit alg sequence =
  let table = F.tabulate2 limit 32
    (fun wire traffic ->
      let key = E.to_bytes traffic in
      if B.length key = 32 then encode (decode alg sequence key (E.to_bytes wire))
      else None) None in
  let f (wire:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : option fragment =
    table wire (E.unbits traffic) in
  let law (wire:TLS.Types.bytes) (traffic:SSProve.Word.word 256)
    : Lemma
        (L.length wire <= limit ==>
          f wire traffic == encode (decode alg sequence (E.decode traffic) (E.to_bytes wire)))
    = () in
  FStar.Classical.forall_intro (fun wire -> FStar.Classical.forall_intro (law wire));
  f

let correspondence limit alg sequence f wire traffic =
  E.bytes_inverse wire;
  E.decode_encode traffic

let rejected limit alg sequence f wire cipher traffic =
  correspondence limit alg sequence f wire traffic

let rejected_prefix limit alg sequence f input cipher consumed traffic =
  Seq.lemma_len_slice input 0 consumed;
  correspondence limit alg sequence f (Seq.slice input 0 consumed) traffic;
  match decode alg sequence traffic (Seq.slice input 0 consumed) with
  | None -> ()
  | Some _ -> ()

let message_concrete limit alg sequence =
  let table = F.tabulate2 limit 32
    (fun input traffic ->
      let key = E.to_bytes traffic in
      if B.length key = 32 then decode_message alg sequence key (E.to_bytes input)
      else None) None in
  let f (input:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : option (nat & M.tls_message) =
    table input (E.unbits traffic) in
  let law (input:TLS.Types.bytes) (traffic:SSProve.Word.word 256)
    : Lemma
        (L.length input <= limit ==>
          f input traffic == decode_message alg sequence (E.decode traffic) (E.to_bytes input))
    = () in
  FStar.Classical.forall_intro (fun input -> FStar.Classical.forall_intro (law input));
  f

let message_correspondence limit alg sequence f input traffic =
  E.bytes_inverse input;
  E.decode_encode traffic

let handshake_concrete limit alg sequence =
  let table = F.tabulate2 limit 32
    (fun input traffic ->
      let key = E.to_bytes traffic in
      if B.length key = 32 then decode_handshake alg sequence key (E.to_bytes input)
      else None) None in
  let f (input:TLS.Types.bytes) (traffic:TLS.Secrets.secret) : option (nat & nat & M.handshake_msg) =
    table input (E.unbits traffic) in
  let law (input:TLS.Types.bytes) (traffic:SSProve.Word.word 256)
    : Lemma
        (L.length input <= limit ==>
          f input traffic == decode_handshake alg sequence (E.decode traffic) (E.to_bytes input))
    = () in
  FStar.Classical.forall_intro (fun input -> FStar.Classical.forall_intro (law input));
  f

let handshake_correspondence limit alg sequence f input traffic =
  E.bytes_inverse input;
  E.decode_encode traffic
