module Common.TCP.History

module Seq = FStar.Seq
module U8 = FStar.UInt8

type bytes = Seq.seq U8.t

noeq
type history = {
  tcp_received: bytes;
  tcp_sent: bytes;
}

let empty_history : history =
  {
    tcp_received = Seq.empty;
    tcp_sent = Seq.empty;
  }

let append_received (h:history) (chunk:bytes) : history =
  { h with tcp_received = Seq.append h.tcp_received chunk }

let append_sent (h:history) (chunk:bytes) : history =
  { h with tcp_sent = Seq.append h.tcp_sent chunk }

let history_equal (h0 h1:history) : prop =
  Seq.equal h0.tcp_received h1.tcp_received /\
  Seq.equal h0.tcp_sent h1.tcp_sent

let bytes_extends (old:bytes) (next:bytes) : prop =
  Seq.length old <= Seq.length next /\
  Seq.equal old (Seq.slice next 0 (Seq.length old))

let history_extends (old next:history) : prop =
  bytes_extends old.tcp_received next.tcp_received /\
  bytes_extends old.tcp_sent next.tcp_sent

let bytes_exact_prefix (prefix full:bytes) : prop =
  Seq.length prefix <= Seq.length full /\
  Seq.equal prefix (Seq.slice full 0 (Seq.length prefix))

let lemma_append_partial
  (before data:bytes)
  (requested:nat{requested <= Seq.length data})
  (written:nat{written <= requested})
  : Lemma
      (let actual = Seq.append before (Seq.slice data 0 written) in
       let produced = Seq.append before (Seq.slice data 0 requested) in
       bytes_exact_prefix actual produced /\
       (Seq.length actual < Seq.length produced <==> written < requested))
  =
  let actual = Seq.append before (Seq.slice data 0 written) in
  let produced = Seq.append before (Seq.slice data 0 requested) in
  assert (forall (i:nat{i < Seq.length actual}).
    Seq.index actual i == Seq.index produced i);
  Seq.lemma_eq_intro actual (Seq.slice produced 0 (Seq.length actual))
