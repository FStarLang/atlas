module Atlas.KeySchedule.ActivePrefixTrace

module N = Atlas.KeySchedule.ActiveHandshake
module J = Atlas.KeySchedule.ActiveServerJournal
module Clock = Atlas.KeySchedule.ActiveServerClock
module SM = Atlas.KeySchedule.ActiveServerMilestone
module CJ = Atlas.KeySchedule.ActiveClientJournal
module Origin = Atlas.KeySchedule.ActiveClientOrigin
module Client = Atlas.KeySchedule.ActiveClient
module A = Atlas.KeySchedule.ActivePrefix
module S = Atlas.KeySchedule.Signing
module HT = TLS13.Impl.Server.HandshakeTrace
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module CV = TLS13.Wire.Generated.CertificateVerify
module Sem = TLS13.Wire.Semantics
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module T = TLS13.Types
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription

// Each entry is one server action in the interleaving, not a whole connection
// run placed before the client simply because the server returned first.
noeq type server_action = {
  sid:N.sid;
  cred:c:N.credential{J.profile c};
  signer:f:S.functions{S.realizes cred.identity cred.scalar f};
  native:s:HT.step{HT.valid cred.identity cred.scalar s}
}

let rec find_attempt (t:B.bytes) (rs:list J.receipt)
  : GTot (option B.bytes) (decreases rs) =
  match rs with
  | [] -> None
  | J.Attempt x _ _::tl -> if A.input_spec x = A.input_spec t then Some x else find_attempt t tl
  | _::tl -> find_attempt t tl

private let rec find_spec (t:B.bytes) (rs:list J.receipt)
  : Lemma (match find_attempt t rs with
    | Some x -> A.input_spec x == A.input_spec t /\ (exists out draws. L.memP (J.Attempt x out draws) rs)
    | None -> forall x out draws. L.memP (J.Attempt x out draws) rs ==> A.input_spec x <> A.input_spec t)
    (decreases rs) =
  match rs with
  | [] -> ()
  | J.Attempt _ _ _::tl | J.Production _ _::tl -> find_spec t tl

let receipts (s:server_action) = J.quantum s.cred s.signer s.native

type result =
  | Fresh
  | Collision : other:B.bytes -> result
  | Signed : sid:N.sid -> result

let rec search (p:N.point) (t:B.bytes) (prior:list server_action)
  : GTot result (decreases prior) =
  match prior with
  | [] -> Fresh
  | s::tl -> if s.cred.verification_point <> p then search p t tl else
    match find_attempt t (receipts s) with
    | None -> search p t tl
    | Some x -> if x = t then Signed s.sid else Collision x

let rec queried (p:N.point) (prior:list server_action) (sid:N.sid) (x:B.bytes) : prop =
  match prior with
  | [] -> False
  | s::tl -> (s.sid == sid /\ s.cred.verification_point == p /\
      (exists out draws. L.memP (J.Attempt x out draws) (receipts s))) \/ queried p tl sid x

let explains (r:result) (p:N.point) (t:B.bytes) (prior:list server_action) : prop =
  match r with
    | Signed i -> queried p prior i t
    | Collision x -> x <> t /\ C.sha256 x == C.sha256 t /\ (exists i. queried p prior i x)
    | Fresh -> forall i x. queried p prior i x ==> A.input_spec x <> A.input_spec t

private let skip (p:N.point) (t:B.bytes) (s:server_action) (tl:list server_action) (r:result)
  : Lemma (requires explains r p t tl /\
      (s.cred.verification_point == p ==> find_attempt t (receipts s) == None))
    (ensures explains r p t (s::tl)) =
  match r with
  | Signed _ | Collision _ -> ()
  | Fresh ->
    find_spec t (receipts s);
    let one (i:N.sid) (x:B.bytes) : Lemma (queried p (s::tl) i x ==> A.input_spec x <> A.input_spec t) =
      if queried p tl i x then ()
      else if queried p (s::tl) i x then (
        eliminate exists out draws. L.memP (J.Attempt x out draws) (receipts s)
        with (eliminate forall y o ds. L.memP (J.Attempt y o ds) (receipts s) ==>
          A.input_spec y <> A.input_spec t with x out draws)) in
    FStar.Classical.forall_intro_2 one

let rec search_spec (p:N.point) (t:B.bytes) (prior:list server_action)
  : Lemma (explains (search p t prior) p t prior)
    (decreases prior) =
  match prior with
  | [] -> ()
  | s::tl ->
    search_spec p t tl;
    if s.cred.verification_point = p then (
      find_spec t (receipts s);
      match find_attempt t (receipts s) with
      | None -> skip p t s tl (search p t tl)
      | Some x -> if x <> t then A.digest_collision x t)
    else skip p t s tl (search p t tl)

// No local DH witness, agreement ledger, CV algorithm or successful-driver
// hypothesis. The certificate signature is from the first accepting prefix,
// even on a connection that subsequently failed.
let classify (st:CS.connection_state) (index:nat) (m:CS.connection_model)
  (cred:N.credential) (prior:list server_action)
  : Ghost (B.bytes & CV.certificateVerify)
    (requires CJ.exact st /\ CJ.journal st == Some (st.cs_model,Some (index,m)) /\
      Client.binds_name st.cs_model.model_config cred.identity)
    (ensures fun (t,cv) ->
      m.model_handshake.hs_certificate_verify == Some cv /\
      Corr.transcript_checkpoint_bytes Id.TH_before_CV m.model_handshake == Some t /\
      C.verify_signature T.Ecdsa_secp256r1_sha256 cred.identity (A.input_spec t) (Sem.certificateVerify_signature_bytes cv) /\
      (match search cred.verification_point t prior with
       | Signed i -> queried cred.verification_point prior i t
       | Collision x -> x <> t /\ C.sha256 x == C.sha256 t /\ (exists i. queried cred.verification_point prior i x)
       | Fresh -> forall i x. queried cred.verification_point prior i x ==> A.input_spec x <> A.input_spec t)) =
  let past = ID.indefinite_description_ghost CS.connection_state (fun past ->
    Reach.connection_state_consistent past /\ past.cs_model == m) in
  let t,cv = Origin.signed_prefix past cred in
  search_spec cred.verification_point t prior;
  t,cv

type stamped = N.sid & N.point & N.signing_attempt

let rec stamp (s:server_action) (xs:list N.signing_attempt) : Tot (list stamped) (decreases xs) =
  match xs with | [] -> [] | a::tl -> (s.sid,s.cred.verification_point,a)::stamp s tl

private let rec stamp_exact (s:server_action) (xs:list N.signing_attempt)
  (i:N.sid) (p:N.point) (a:N.signing_attempt)
  : Lemma (L.memP (i,p,a) (stamp s xs) <==>
      i == s.sid /\ p == s.cred.verification_point /\ L.memP a xs) (decreases xs) =
  match xs with | [] -> () | _::tl -> stamp_exact s tl i p a

// Append in scheduler order; do not concatenate per-connection journals at
// completion. In particular a later corruption selects neither the source
// credential nor the public identity associated with an earlier attempt.
let rec ledger (prior:list server_action) : GTot (list stamped) (decreases prior) =
  match prior with
  | [] -> []
  | s::tl -> L.append (stamp s (J.signing_attempts (receipts s))) (ledger tl)

let rec member (p:N.point) (i:N.sid) (t:B.bytes) (prior:list server_action)
  : Lemma (queried p prior i t <==>
    (exists out. L.memP (i,p,({N.transcript=t; result=out} <: N.signing_attempt)) (ledger prior)))
    (decreases prior) =
  match prior with
  | [] -> ()
  | s::tl ->
    member p i t tl;
    let xs = J.signing_attempts (receipts s) in
    let one (out:option B.bytes) : Lemma (
      let a = {N.transcript=t; result=out} in
      L.memP (i,p,a) (ledger prior) <==>
        (i == s.sid /\ p == s.cred.verification_point /\
          (exists draws. L.memP (J.Attempt t out draws) (receipts s))) \/
        L.memP (i,p,a) (ledger tl)) =
      let a : N.signing_attempt = {N.transcript=t; result=out} in
      J.attempts_exact a (receipts s);
      stamp_exact s xs i p a;
      FStar.List.Tot.Properties.append_memP (stamp s xs) (ledger tl) (i,p,a) in
    FStar.Classical.forall_intro one

private let rec stamp_map (s:server_action) (xs:list N.signing_attempt)
  : Lemma (stamp s xs == N.tag_attempts s.sid s.cred.verification_point xs) (decreases xs) =
  match xs with | [] -> () | _::tl -> stamp_map s tl

let server_quantum (s:server_action) (input:B.bytes) (cap:nat)
  (pc:Clock.cursor{Some? (Clock.advance pc s.native)})
  : Ghost (N.quantum CS.connection_state N.Server (B.length input) cap)
    (requires (
      let received = HT.step_received B.empty s.native.action in
      B.length received <= B.length input /\ received == B.take (B.length received) input /\
      B.length (HT.step_sent B.empty s.native.action) <= cap))
    (ensures fun q ->
      q.local' == s.native.after /\ B.take q.consumed input == HT.step_received B.empty s.native.action /\
      q.emitted == HT.step_sent B.empty s.native.action /\
      q.draws == TLS13.Crypto.RandomTrace.public_history (HT.step_draws s.native.action) /\
      q.attempts == J.signing_attempts (receipts s) /\ L.length q.attempts <= 1 /\
      q.outcome == Clock.public_status (Some?.v (Clock.advance pc s.native)) /\
      q.milestones == SM.milestones s.cred s.signer s.native) =
  J.quantum_budget s.cred s.signer s.native;
  { N.local'=s.native.after; consumed=B.length (HT.step_received B.empty s.native.action);
    emitted=HT.step_sent B.empty s.native.action; draws=TLS13.Crypto.RandomTrace.public_history (HT.step_draws s.native.action);
    attempts=J.signing_attempts (receipts s); outcome=Clock.public_status (Some?.v (Clock.advance pc s.native));
    milestones=SM.milestones s.cred s.signer s.native }

private let rec frames (#a:Type0) (w:N.world a) (i:N.sid) (p:option N.point) (#r:N.role)
  (ms:list (N.milestone r))
  : Lemma (let next = N.record_many w i p ms in
    next.signatures == w.signatures /\ next.rng == w.rng /\ next.public_log == w.public_log) (decreases ms) =
  match ms with
  | [] -> ()
  | m::tl -> (match m with
    | N.ProducedServerFinished _ | N.VerifiedClientFinished
    | N.VerifiedServerFinished _ | N.VerifiedOutsideProfile _ -> frames (N.record w i p (Some m)) i p tl)

let commit (s:server_action) (w:N.world CS.connection_state) (cell:N.cell CS.connection_state)
  (n:nat{n <= B.length cell.pending}) (cap:nat{cap <= w.output_left}) (fuel:nat{fuel <= w.work_left})
  (pc:Clock.cursor{Some? (Clock.advance pc s.native)})
  : Ghost (N.world CS.connection_state)
    (requires (
      let bytes = HT.step_received B.empty s.native.action in
      cell.side == N.Server /\ cell.intended == Some s.cred.verification_point /\
      cell.local == s.native.before /\ w.at s.sid == Some cell /\ cell.live /\
      B.length bytes <= n /\ bytes == B.take (B.length bytes) (B.take n cell.pending) /\
      B.length (HT.step_sent B.empty s.native.action) <= cap))
    (ensures fun next ->
      next.signatures == L.append w.signatures (stamp s (J.signing_attempts (receipts s))) /\
      next.rng == L.append w.rng (TLS13.Crypto.RandomTrace.public_history (HT.step_draws s.native.action)) /\
      (let recorded = N.record_many w s.sid cell.intended
         (SM.milestones s.cred s.signer s.native) in
       next.events == recorded.events /\ next.server_accepts == recorded.server_accepts) /\
      next.public_log == w.public_log /\
      next.at s.sid == Some {cell with local=s.native.after; live=(Clock.public_status (Some?.v (Clock.advance pc s.native)) = N.Running);
        pending=B.drop (B.length (HT.step_received B.empty s.native.action)) cell.pending}) =
  let q = server_quantum s (B.take n cell.pending) cap pc in
  let ms = q.milestones in
  stamp_map s q.attempts;
  let updated = {w with output_left=w.output_left-cap; work_left=w.work_left-fuel;
    signatures=L.append w.signatures (stamp s q.attempts); rng=L.append w.rng q.draws} in
  let rec same (u v:N.world CS.connection_state) (es:list (N.milestone N.Server))
    : Lemma (requires u.events == v.events /\ u.server_accepts == v.server_accepts)
      (ensures (let a = N.record_many u s.sid cell.intended es in
                let b = N.record_many v s.sid cell.intended es in
                a.events == b.events /\ a.server_accepts == b.server_accepts)) (decreases es) =
    match es with
    | [] -> ()
    | e::tl -> (match e with | N.ProducedServerFinished _ | N.VerifiedClientFinished ->
      same (N.record u s.sid cell.intended (Some e)) (N.record v s.sid cell.intended (Some e)) tl) in
  same w updated ms;
  frames updated s.sid cell.intended ms;
  N.finish_drive w s.sid cell n cap fuel q

let accepted_origin (st:CS.connection_state) (index:nat) (m:CS.connection_model)
  (cred:N.credential) (prior:list server_action)
  : Ghost (B.bytes & CV.certificateVerify)
    (requires CJ.exact st /\ CJ.journal st == Some (st.cs_model,Some (index,m)) /\
      Client.binds_name st.cs_model.model_config cred.identity)
    (ensures fun (t,cv) ->
      m.model_handshake.hs_certificate_verify == Some cv /\
      Corr.transcript_checkpoint_bytes Id.TH_before_CV m.model_handshake == Some t /\
      C.verify_signature T.Ecdsa_secp256r1_sha256 cred.identity (A.input_spec t) (Sem.certificateVerify_signature_bytes cv) /\
      (match search cred.verification_point t prior with
       | Signed i -> exists out. L.memP (i,cred.verification_point,{N.transcript=t; result=out}) (ledger prior)
       | Collision x -> x <> t /\ C.sha256 x == C.sha256 t
       | Fresh -> forall i a. L.memP (i,cred.verification_point,a) (ledger prior) ==>
         A.input_spec a.N.transcript <> A.input_spec t)) =
  let t,cv = classify st index m cred prior in
  (match search cred.verification_point t prior with
   | Signed i -> member cred.verification_point i t prior
   | Collision _ -> ()
   | Fresh ->
     let p : N.point = cred.verification_point in
     let one (i:N.sid) (a:N.signing_attempt) : Lemma
       (L.memP (i,p,a) (ledger prior) ==> A.input_spec a.transcript <> A.input_spec t) =
       member p i a.transcript prior;
       if L.memP (i,p,a) (ledger prior) then (
         introduce exists out. L.memP (i,p,({N.transcript=a.transcript;result=out} <: N.signing_attempt)) (ledger prior)
         with a.result and ();
         eliminate forall i x. queried p prior i x ==> A.input_spec x <> A.input_spec t with i a.transcript) in
     FStar.Classical.forall_intro_2 one);
  t,cv
