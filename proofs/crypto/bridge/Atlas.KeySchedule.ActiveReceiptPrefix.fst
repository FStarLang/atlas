module Atlas.KeySchedule.ActiveReceiptPrefix

friend TLS13.ConnectionState.Lemmas
module Lem = TLS13.ConnectionState.Lemmas
module B = TLS13.Bytes
module S = FStar.Seq
module CS = TLS13.Spec.StateMachine
module J = Atlas.KeySchedule.ActiveClientJournal
module Log = TLS13.Spec.StateMachine.Log
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Corr = TLS13.Spec.StateMachine.Correspondence
module W = TLS13.Wire.Spec
module M = TLS13.Messages
module L = FStar.List.Tot

private let refl (x:B.bytes) : Lemma (prefix x x) =
  S.lemma_eq_elim B.empty S.empty; S.append_empty_r x;
  introduce exists tail. x == B.append x tail with B.empty and ()

private let trans (x y z:B.bytes) : Lemma (requires prefix x y /\ prefix y z) (ensures prefix x z) =
  eliminate exists a. y == B.append x a with (
    eliminate exists b. z == B.append y b with (S.append_assoc x a b;
      introduce exists t. z == B.append x t with (B.append a b) and ()))

private let step (x y:CS.connection_model) (e:CS.conn_event) : Lemma
  (requires CS.step_model x e == Some y) (ensures prefix x.model_handshake.hs_transcript y.model_handshake.hs_transcript) =
  Lem.lemma_step_model_transcript_delta x e y;
  let t = Log.conn_event_transcript_delta e in
  S.lemma_eq_elim y.model_handshake.hs_transcript (B.append x.model_handshake.hs_transcript t);
  introduce exists tl. y.model_handshake.hs_transcript == B.append x.model_handshake.hs_transcript tl with t and ()

private let marked (m:CS.connection_model) (seen:option J.receipt) =
  match seen with | None -> True | Some (_,v) -> prefix v.CS.model_handshake.hs_transcript m.model_handshake.hs_transcript

private let rec scan (m:CS.connection_model) (idx:nat) (seen:option J.receipt{marked m seen}) (es:list CS.conn_event)
  : Lemma (match J.scan m idx seen es with | None -> True | Some (last,r) -> marked last r) (decreases es) =
  match es with
  | [] -> ()
  | e::rest -> match CS.step_model m e with
    | None -> ()
    | Some next ->
      step m next e;
      (match seen with | None -> refl next.model_handshake.hs_transcript
       | Some (_,v) -> trans v.model_handshake.hs_transcript m.model_handshake.hs_transcript next.model_handshake.hs_transcript);
      scan next (idx+1) (J.mark seen (idx+1) next) rest

let accepted st i m cp t =
  let hs = m.CS.model_handshake in
  assert (J.witness st (i,m));
  let past = FStar.IndefiniteDescription.indefinite_description_ghost CS.connection_state (fun past ->
    TLS13.Spec.StateMachine.Reachability.connection_state_consistent past /\ past.cs_model == m) in
  Lem.lemma_accepted_client_checkpoint past;
  let cv = Some?.v hs.hs_certificate_verify in let tag = Some?.v hs.hs_server_finished in
  (match hs.hs_client_hello,hs.hs_server_hello,hs.hs_encrypted_extensions,hs.hs_certificate with
  | Some _,Some _,Some _,Some _ ->
    let fin = W.serialize_handshake (M.Finished tag) in
    if cp = Id.TH_before_SF then
      introduce exists tail. hs.hs_transcript == B.append t tail with fin and ()
    else (let sigbytes = W.serialize_handshake (M.CertificateVerify cv) in
      S.append_assoc t sigbytes fin;
      introduce exists tail. hs.hs_transcript == B.append t tail with (B.append sigbytes fin) and ())
  | _ -> false_elim ());
  scan (CS.initial_model st.cs_model.model_config) 0 None st.cs_event_log;
  trans t hs.hs_transcript st.cs_model.model_handshake.hs_transcript
