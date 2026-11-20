module Atlas.KeySchedule.ActiveNativeReport

module N = Atlas.KeySchedule.ActiveHandshake
module P = Atlas.KeySchedule.ActivePrefixTrace
module A = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
module J = Atlas.KeySchedule.ActiveClientJournal
module O = Atlas.KeySchedule.ActiveClientOrigin
module C = Atlas.KeySchedule.ActiveClient
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Sem = TLS13.Wire.Semantics
module B = TLS13.Bytes
module L = FStar.List.Tot

let rec fits (n:nat) (xs:list P.stamped) : prop =
  match xs with | [] -> True | (_,_,a)::tl -> B.length a.N.transcript <= n /\ fits n tl

let rec seen (n:nat) (p:N.point) (xs:list P.stamped{fits n xs}) (acc:A.calls n)
  : Tot (A.calls n) (decreases xs) =
  match xs with
  | [] -> acc
  | (_,k,a)::tl -> seen n p tl (if k = p then a.transcript::acc else acc)

let rec member (n:nat) (p:N.point) (t:A.transcript n) (xs:list P.stamped{fits n xs}) (acc:A.calls n)
  : Lemma (L.mem t (seen n p xs acc) <==>
      L.mem t acc \/ (exists sid out. L.memP (sid,p,({N.transcript=t; result=out} <: N.signing_attempt)) xs))
    (decreases xs) =
  match xs with
  | [] -> ()
  | (sid,k,a)::tl ->
    member n p t tl (if k = p then a.transcript::acc else acc);
    if k = p && a.transcript = t then (
      introduce exists i out. L.memP (i,p,({N.transcript=t;result=out} <: N.signing_attempt)) xs
      with sid a.result and ())

// Use the very CV verified at the first accepting prefix. A collision
// with a different transcript does not mask an unmatched report, and
// an earlier failed query on this exact transcript still counts as seen.
let report (st:CS.connection_state) (index:nat) (m:CS.connection_model)
  (cred:N.credential) (n:nat) (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{V.realizes (B.length cred.identity) 130 A.signature_limit v})
  (prior:list P.stamped{fits n prior})
  : Ghost (A.candidate n)
    (requires J.exact st /\ J.journal st == Some (st.cs_model,Some (index,m)) /\
      C.binds_name st.cs_model.model_config cred.identity /\ B.length m.model_handshake.hs_transcript <= n)
    (ensures fun (t,sigbytes) ->
      Corr.transcript_checkpoint_bytes Id.TH_before_CV m.model_handshake == Some t /\
      (exists cv. m.model_handshake.hs_certificate_verify == Some cv /\ Sem.certificateVerify_signature_bytes cv == sigbytes) /\
      A.valid input cred.identity v (t,sigbytes) /\
      (A.unmatched input cred.identity v (Some (t,sigbytes),seen n cred.verification_point prior []) <==>
        ~(exists sid out. L.memP (sid,cred.verification_point,({N.transcript=t;result=out} <: N.signing_attempt)) prior))) =
  let past = FStar.IndefiniteDescription.indefinite_description_ghost CS.connection_state (fun past ->
    Reach.connection_state_consistent past /\ past.cs_model == m) in
  let t,cv = O.signed_prefix past cred in
  TLS13.ConnectionState.Lemmas.lemma_accepted_client_checkpoint past;
  let h = m.model_handshake in
  (match h.hs_client_hello,h.hs_server_hello,h.hs_encrypted_extensions,h.hs_certificate,h.hs_server_finished with
   | Some _,Some _,Some _,Some _,Some _ -> assert (B.length t <= B.length h.hs_transcript)
   | _ -> false_elim ());
  let sigbytes = Sem.certificateVerify_signature_bytes cv in
  V.correspondence (B.length cred.identity) 130 A.signature_limit v cred.identity (input t) sigbytes;
  member n cred.verification_point t prior [];
  t,sigbytes
