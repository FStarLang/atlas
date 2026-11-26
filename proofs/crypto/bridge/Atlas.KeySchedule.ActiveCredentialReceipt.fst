module Atlas.KeySchedule.ActiveCredentialReceipt

module B = TLS13.Bytes
module G = TLS13.Wire.Generated.Handshake
module F = Atlas.KeySchedule.ActiveFlightEncoding
module P = Atlas.KeySchedule.ActivePrefix
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module Prefix = Atlas.KeySchedule.ActiveReceiptPrefix
module J = Atlas.KeySchedule.ActiveClientJournal
module CS = TLS13.Spec.StateMachine
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Sem = TLS13.Wire.Semantics
module CV = TLS13.Wire.Generated.CertificateVerify
module S = FStar.Seq
module SP = FStar.Seq.Properties
module L = FStar.List.Tot
module E = Atlas.KeySchedule.Encoding

// Read at most five frames. Stop at the CV even when later messages were
// processed by the same drive; no key, event log or journal index is input.
let rec read (fuel:nat) (done_:P.transcript Bounds.limit) (bytes:B.bytes)
  : GTot (option (P.candidate Bounds.limit)) (decreases fuel) =
  if fuel = 0 then None else
  match LowParse.Spec.parse G.handshake_parser bytes with
  | Some (G.Body_certificate_verify cv,_) ->
    Some (done_,cv.signature)
  | Some (_,n) -> if n <= B.length bytes && B.length done_ + n <= Bounds.limit then
      read (fuel-1) (B.append done_ (B.take n bytes)) (B.drop n bytes)
    else None
  | None -> None

type reader = P.transcript Bounds.limit -> Tot (option (P.candidate Bounds.limit))
let faithful (r:reader) = forall b. r b == read 5 B.empty b
let concrete () : GTot (r:reader{faithful r}) =
  let table = Atlas.KeySchedule.Finite.tabulate Bounds.limit (fun xs -> read 5 B.empty (E.to_bytes xs)) None in
  let r (b:P.transcript Bounds.limit) = table (E.from_bytes b) in
  FStar.Classical.forall_intro (fun (b:P.transcript Bounds.limit) -> E.bytes_inverse b);
  r

let clipped (b:B.bytes) : P.transcript Bounds.limit = B.take (min (B.length b) Bounds.limit) b
let candidate (r:reader) (st:CS.connection_state) =
  r (clipped st.cs_model.model_handshake.hs_transcript)

private let split (x y:B.bytes) : Lemma (
  B.take (B.length x) (B.append x y) == x /\ B.drop (B.length x) (B.append x y) == y) =
  SP.append_slices x y;
  S.lemma_eq_elim x (B.take (B.length x) (B.append x y));
  S.lemma_eq_elim y (B.drop (B.length x) (B.append x y))

private let rec frames (xs:list G.handshake) (cv:CV.certificateVerify) (suffix:B.bytes)
  (before:P.transcript Bounds.limit) (fuel:nat)
  : Lemma (requires L.length xs < fuel /\ B.length before + B.length (F.wire xs) <= Bounds.limit /\
    (forall m. L.memP m xs ==> not (G.Body_certificate_verify? m)))
    (ensures (let post = B.append (F.raw (G.Body_certificate_verify cv)) suffix in
      read fuel before (B.append (F.wire xs) post) == Some (B.append before (F.wire xs),cv.signature)))
    (decreases xs) =
  let post = B.append (F.raw (G.Body_certificate_verify cv)) suffix in
  match xs with
  | [] -> F.wire_nil (); F.parse_head (G.Body_certificate_verify cv) suffix;
    S.lemma_eq_elim (B.append B.empty post) post;
    S.lemma_eq_elim (B.append before B.empty) before
  | h::tl ->
    F.wire_cons h tl;
    let raw = F.raw h in let rest = B.append (F.wire tl) post in
    S.append_assoc raw (F.wire tl) post;
    F.parse_head h rest; split raw rest;
    S.append_assoc before raw (F.wire tl);
    frames tl cv suffix (B.append before raw) (fuel-1)

let accepted (r:reader{faithful r}) (st:CS.connection_state{J.exact st}) (i:nat) (m:CS.connection_model)
  (t:P.transcript Bounds.limit) (cv:CV.certificateVerify)
  : Lemma (requires J.journal st == Some (st.cs_model,Some (i,m)) /\
    Corr.transcript_checkpoint_bytes Id.TH_before_CV m.model_handshake == Some t /\
    m.model_handshake.hs_certificate_verify == Some cv)
    (ensures candidate r st == Some (t,Sem.certificateVerify_signature_bytes cv)) =
  let hs = m.model_handshake in
  let Some sf = Corr.transcript_checkpoint_bytes Id.TH_before_SF hs in
  Prefix.accepted st i m Id.TH_before_SF sf;
  Bounds.checkpoint hs Id.TH_before_SF;
  let all = st.cs_model.model_handshake.hs_transcript in
  let cut = clipped all in
  let end_ = min (B.length all) Bounds.limit in
  eliminate exists tail. all == B.append sf tail with (split sf tail);
  assert (B.length sf <= end_);
  S.slice_slice all 0 end_ 0 (B.length sf);
  SP.lemma_split cut (B.length sf);
  S.lemma_eq_elim cut (B.append sf (B.drop (B.length sf) cut));
  F.cv_frames hs t sf cv;
  eliminate exists xs. L.length xs <= 4 /\ (forall h. L.memP h xs ==> not (G.Body_certificate_verify? h)) /\
    t == F.wire xs /\ sf == B.append t (F.raw (G.Body_certificate_verify cv))
  with (let tail = B.drop (B.length sf) cut in
    S.append_assoc t (F.raw (G.Body_certificate_verify cv)) tail;
    frames xs cv tail B.empty 5;
    S.lemma_eq_elim (B.append B.empty t) t)
