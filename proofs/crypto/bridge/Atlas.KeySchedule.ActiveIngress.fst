module Atlas.KeySchedule.ActiveIngress

module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module R = Atlas.KeySchedule.ReadReplay
module W = Atlas.KeySchedule.WriteReplay
module L = FStar.List.Tot
module S = FStar.Seq
module BS = Common.BufferedStream

private let remaining (n m:nat) : nat = if n < m then 0 else n-m

// The supplied FIFO is only the prefix made available by Drive. base
// counts earlier physical reads, not bytes consumed by the TLS parser.
let reader (input:B.bytes) (base capacity:nat) (width:nat -> nat) : R.reader =
  fun index received pending ->
    let offset = min (B.length input) (remaining (L.length received) base) in
    let room = remaining capacity (L.length pending) in
    let count = min (min room (width index)) (B.length input - offset) in
    E.from_bytes (S.slice input offset (offset+count))

let rec conservation (input:B.bytes) (base capacity:nat) (width:nat -> nat) (index fuel:nat)
  (history buffered:B.bytes) (offset:nat{offset <= B.length input})
  (received pending:TLS.Types.bytes)
  : Lemma (requires B.length history == base /\
      E.to_bytes received == B.append history (B.take offset input) /\
      E.to_bytes pending == B.append buffered (B.take offset input) /\ L.length pending <= capacity)
    (ensures (
      let r = R.run fuel R.record_more (reader input base capacity width) index received pending in
      let used = remaining (L.length r.received) base in
      offset <= used /\ used <= B.length input /\ L.length r.pending <= capacity /\
      E.to_bytes r.received == B.append history (B.take used input) /\
      E.to_bytes r.pending == B.append buffered (B.take used input)))
    (decreases fuel) =
  if fuel > 0 && R.record_more pending then (
    let used = min (min (capacity - L.length pending) (width index)) (B.length input - offset) in
    let slice = S.slice input offset (offset+used) in
    let chunk = E.from_bytes slice in
    E.bytes_inverse slice;
    S.lemma_eq_elim (B.append (B.take offset input) slice) (B.take (offset+used) input);
    S.append_assoc history (B.take offset input) slice;
    S.append_assoc buffered (B.take offset input) slice;
    E.bytes_inverse (B.append (E.to_bytes received) slice);
    E.bytes_inverse (B.append (E.to_bytes pending) slice);
    let read = reader input base capacity width in
    assert (read index received pending == chunk);
    let tail = R.run (fuel-1) R.record_more read (index+1) (W.extend received chunk) (W.extend pending chunk) in
    assert (R.run fuel R.record_more read index received pending == {tail with chunks=chunk::tail.chunks});
    conservation input base capacity width (index+1) (fuel-1) history buffered (offset+used)
      (W.extend received chunk) (W.extend pending chunk))

// A read-ahead suffix stays in the endpoint even if it is not part of
// the record the parser eventually consumes. The unoffered suffix stays
// outside the endpoint; no peer production enters this calculation.
let receive (input history buffered:B.bytes) (capacity:nat{B.length buffered <= capacity})
  (width:nat -> nat) (fuel:nat)
  : Tot (r:R.result{
      let used = remaining (L.length r.received) (B.length history) in
      used <= B.length input /\ L.length r.pending <= capacity /\
      E.to_bytes r.received == B.append history (B.take used input) /\
      E.to_bytes r.pending == B.append buffered (B.take used input) /\
      L.length r.chunks + r.fuel_left == fuel /\
      (r.status == R.ReadExhausted <==> r.fuel_left == 0)}) =
  let received = E.from_bytes history in
  let pending = E.from_bytes buffered in
  let read = reader input (B.length history) capacity width in
  E.bytes_inverse history;
  E.bytes_inverse buffered;
  S.lemma_eq_elim (B.take 0 input) S.empty;
  S.append_empty_r history;
  S.append_empty_r buffered;
  conservation input (B.length history) capacity width 0 fuel history buffered 0 received pending;
  R.bounded fuel R.record_more read 0 received pending;
  R.run fuel R.record_more read 0 received pending

// Widths are transport choices, never TLS-message choices. Conversely a
// finite native delivery determines widths that reproduce precisely its
// chunks (including zero-byte reads) from the attacker's FIFO.
let rec widths (chunks:list B.bytes) (i:nat) : Tot nat (decreases chunks) =
  match chunks with | [] -> 0 | c::cs -> if i = 0 then B.length c else widths cs (i-1)

private let rec matching (input:B.bytes) (base capacity:nat) (width:nat -> nat)
  (i offset:nat{offset <= B.length input}) (received pending:TLS.Types.bytes) (chunks:list B.bytes)
  : Lemma (requires L.length received == base+offset /\
      B.length (BS.received_after (E.to_bytes pending) chunks) <= capacity /\
      (exists tail. input == BS.received_after (B.take offset input) chunks `B.append` tail) /\
      (forall (j:nat{j < L.length chunks}). width (i+j) == widths chunks j))
    (ensures R.policy (reader input base capacity width) i received pending chunks)
    (decreases chunks) =
  match chunks with
  | [] -> ()
  | c::cs ->
    let prefix = B.take offset input in
    let suffix (p:B.bytes) (xs:list B.bytes) : Lemma
      (B.length p <= B.length (BS.received_after p xs) /\
       B.take (B.length p) (BS.received_after p xs) == p) =
      S.lemma_eq_elim B.empty S.empty;
      S.append_empty_r p;
      R.received_append p B.empty xs;
      FStar.Seq.Properties.append_slices p (BS.received_after B.empty xs) in
    suffix (B.append (E.to_bytes pending) c) cs;
    suffix (B.append prefix c) cs;
    let whole = BS.received_after (B.append prefix c) cs in
    eliminate exists tail. input == B.append whole tail
    with (
      assert (B.length (B.append prefix c) <= B.length input);
      R.received_append (B.append prefix c) B.empty cs;
      S.lemma_eq_elim B.empty S.empty;
      S.append_empty_r (B.append prefix c);
      S.append_assoc (B.append prefix c) (BS.received_after B.empty cs) tail;
      FStar.Seq.Properties.append_slices (B.append prefix c) (B.append (BS.received_after B.empty cs) tail);
      S.lemma_eq_elim (B.take (offset+B.length c) input) (B.append prefix c);
      S.lemma_eq_elim (S.slice input offset (offset+B.length c)) c;
      eliminate forall (j:nat{j < L.length chunks}). width (i+j) == widths chunks j with 0;
      E.bytes_inverse c;
      assert (reader input base capacity width i received pending == E.from_bytes c);
      let shorter (j:nat{j < L.length cs}) : Lemma (width ((i+1)+j) == widths cs j) =
        eliminate forall (k:nat{k < L.length chunks}). width (i+k) == widths chunks k with (j+1) in
      FStar.Classical.forall_intro shorter;
      E.bytes_inverse (B.append (E.to_bytes pending) c);
      matching input base capacity width (i+1) (offset+B.length c)
        (W.extend received (E.from_bytes c)) (W.extend pending (E.from_bytes c)) cs)

let native (input history buffered:B.bytes) (capacity:nat{B.length buffered <= capacity})
  (chunks:list B.bytes) (fuel left:nat)
  : Lemma (requires
      (exists tail. input == B.append (BS.received_after B.empty chunks) tail) /\
      B.length (BS.received_after buffered chunks) <= capacity /\
      BS.reads_authorized TLS13.Wire.Spec.record_prefix_incomplete buffered chunks /\
      L.length chunks + left == fuel /\
      (left > 0 ==> not (TLS13.Wire.Spec.record_prefix_incomplete (BS.received_after buffered chunks))))
    (ensures receive input history buffered capacity (widths chunks) fuel ==
      {R.received=E.from_bytes (BS.received_after history chunks);
       pending=E.from_bytes (BS.received_after buffered chunks);
       chunks=L.map E.from_bytes chunks; fuel_left=left;
       status=(if left = 0 then R.ReadExhausted else R.InputReady)}) =
  E.bytes_inverse history;
  E.bytes_inverse buffered;
  S.lemma_eq_elim (B.take 0 input) B.empty;
  matching input (B.length history) capacity (widths chunks) 0 0
    (E.from_bytes history) (E.from_bytes buffered) chunks;
  R.record_more_realizes ();
  R.journal fuel left R.record_more (reader input (B.length history) capacity (widths chunks))
    0 (E.from_bytes history) (E.from_bytes buffered) chunks
