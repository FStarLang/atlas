module Atlas.KeySchedule.ActiveServerJournal

module N = Atlas.KeySchedule.ActiveHandshake
module A = Atlas.KeySchedule.ActivePrefix
module S = Atlas.KeySchedule.Signing
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module T = TLS13.Types
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module M = TLS13.Messages
module K = TLS13.Keys
module H = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module Auth = TLS13.Impl.Server.Auth
module O = TLS13.Impl.ServerCredentials
module RT = TLS13.Crypto.RandomTrace
module Fin = TLS13.Wire.Generated.Finished
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module SZ = FStar.SizeT
module ID = FStar.IndefiniteDescription

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type receipt =
  | Attempt : transcript:B.bytes -> result:option B.bytes -> draws:RT.trace -> receipt
  | Production : transcript:B.bytes -> tag:Fin.finished -> receipt

let profile (c:N.credential) : prop =
  C.credential_signature_scheme c.identity == T.Ecdsa_secp256r1_sha256

let receipt_of (c:N.credential{profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:LT.step{LT.valid c.identity c.scalar s})
  : GTot (r:option receipt{
     let h = s.before.cs_model.model_handshake in
     match s.kind,r with
     | ST.LocalSignCertificateVerify, Some (Attempt t sigopt draws) ->
       t == h.hs_transcript /\ draws == s.entropy /\
       S.execution f (A.input_spec t) 4096 sigopt draws /\
       (Some? sigopt <==> s.response.status == ST.StepOk)
     | ST.LocalSendServerFinished, Some (Production t fin) ->
       t == h.hs_transcript /\ (exists delta.
         delta.CS.delta_event == CS.ConnNetworkEvent {CL.message_direction=CL.Sent;
           message_value=M.TlsHandshake (M.Finished fin)} /\
         CS.legal_connection_delta s.before delta s.after) /\
       (match h.hs_keys.ks_server_handshake_traffic with
        | Some traffic -> fin == K.finished_verify_data traffic.CS.traffic_secret (C.sha256 t)
        | None -> False)
     | ST.LocalSignCertificateVerify,_ | ST.LocalSendServerFinished,_ -> False
     | _,_ -> r == None}) =
  let t = s.before.cs_model.model_handshake.hs_transcript in
  match s.kind with
  | ST.LocalSignCertificateVerify ->
    let m = A.input_spec t in
    assert (Auth.signing_input s.before == m);
    let len = ID.indefinite_description_ghost (option SZ.t) (fun len ->
      exists out. O.signing_execution c.identity c.scalar m 4096 out len s.entropy /\
        s.response.status == (if Some? len then ST.StepOk else ST.IllegalTransition)) in
    let out = ID.indefinite_description_ghost B.bytes (fun out ->
      O.signing_execution c.identity c.scalar m 4096 out len s.entropy) in
    let result = O.observed_signature out len in
    S.execution_refines c.identity c.scalar f m 4096 result s.entropy;
    Some (Attempt t result s.entropy)
  | ST.LocalSendServerFinished ->
    LT.flight_sent c.identity c.scalar s;
    let delta = ID.indefinite_description_ghost CS.connection_delta (fun d ->
      ST.legal_local_response s.before s.after s.response s.kind B.empty d.CS.delta_event
        d.delta_raw_sent d.delta_raw_received s.network s.application) in
    (match delta.delta_event with
     | CS.ConnNetworkEvent msg -> (match msg.message_value with
       | M.TlsHandshake (M.Finished fin) ->
         assert (CS.legal_connection_delta s.before delta s.after);
         Some (Production t fin)
       | _ -> false_elim ())
     | _ -> false_elim ())
  | _ -> None

let rec local (c:N.credential{profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before after:CS.connection_state) (steps:list LT.step{LT.follows c.identity c.scalar before after steps})
  : GTot (list receipt) (decreases steps) =
  match steps with
  | [] -> []
  | s::tl -> let tail = local c f s.after after tl in
    match receipt_of c f s with | None -> tail | Some e -> e::tail

let quantum (c:N.credential{profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s}) : GTot (list receipt) =
  match s.action with
  | H.Local _ steps -> local c f s.before s.after steps
  | _ -> []

let rec journal (c:N.credential{profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before after:CS.connection_state) (steps:list H.step{H.follows c.identity c.scalar before after steps})
  : GTot (list receipt) (decreases steps) =
  match steps with
  | [] -> []
  | s::tl -> L.append (quantum c f s) (journal c f s.after after tl)

let rec kinds (steps:list LT.step) : list bool =
  match steps with
  | [] -> []
  | s::tl -> (match s.kind with
    | ST.LocalSignCertificateVerify -> false::kinds tl
    | ST.LocalSendServerFinished -> true::kinds tl
    | _ -> kinds tl)

let rec local_exact (c:N.credential{profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before after:CS.connection_state) (steps:list LT.step{LT.follows c.identity c.scalar before after steps})
  : Lemma (L.map Production? (local c f before after steps) == kinds steps) (decreases steps) =
  match steps with
  | [] -> ()
  | s::tl -> local_exact c f s.after after tl;
    match receipt_of c f s with | None | Some (Attempt _ _ _) | Some (Production _ _) -> ()

let rec operations (steps:list H.step) : list bool =
  match steps with
  | [] -> []
  | s::tl -> (match s.action with
    | H.Local _ ls -> L.append (kinds ls) (operations tl)
    | _ -> operations tl)

let rec complete (c:N.credential{profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before after:CS.connection_state) (steps:list H.step{H.follows c.identity c.scalar before after steps})
  : Lemma (L.map Production? (journal c f before after steps) == operations steps) (decreases steps) =
  match steps with
  | [] -> ()
  | s::tl ->
    complete c f s.after after tl;
    LP.map_append Production? (quantum c f s) (journal c f s.after after tl);
    match s.action with
    | H.Local _ ls -> local_exact c f s.before s.after ls
    | _ -> ()

let rec signing_attempts (rs:list receipt) : list N.signing_attempt =
  match rs with
  | [] -> []
  | Attempt t out _::tl -> {N.transcript=t; result=out}::signing_attempts tl
  | Production _ _::tl -> signing_attempts tl

let rec attempts_exact (a:N.signing_attempt) (rs:list receipt)
  : Lemma (L.memP a (signing_attempts rs) <==>
      (exists draws. L.memP (Attempt a.transcript a.result draws) rs)) (decreases rs) =
  match rs with
  | [] -> ()
  | Attempt _ _ _::tl | Production _ _::tl -> attempts_exact a tl

private let rec count_append (xs ys:list receipt)
  : Lemma (L.length (signing_attempts (L.append xs ys)) ==
      L.length (signing_attempts xs) + L.length (signing_attempts ys)) (decreases xs) =
  match xs with | [] -> () | Attempt _ _ _::tl | Production _ _::tl -> count_append tl ys

private let rec local_budget (c:N.credential{profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before after:CS.connection_state) (ss:list LT.step{LT.follows c.identity c.scalar before after ss})
  : Lemma (
      let n = L.length (signing_attempts (local c f before after ss)) in
      n <= L.length (LT.draws ss) /\ n <= L.length ss) (decreases ss) =
  match ss with
  | [] -> ()
  | s::tl ->
    local_budget c f s.after after tl;
    LP.append_length s.entropy (LT.draws tl);
    match receipt_of c f s with
    | Some (Attempt t out draws) ->
      (match s.kind with
       | ST.LocalSignCertificateVerify -> (match draws with | [_] -> () | _ -> false_elim ())
       | _ -> false_elim ())
    | _ -> ()

let quantum_budget (c:N.credential{profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s})
  : Lemma (L.length (signing_attempts (quantum c f s)) <= 1) =
  match s.action with | H.Local _ ls -> local_budget c f s.before s.after ls | _ -> ()

let rec budget (c:N.credential{profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (before after:CS.connection_state) (ss:list H.step{H.follows c.identity c.scalar before after ss})
  : Lemma (L.length (signing_attempts (journal c f before after ss)) <= L.length (H.draws ss)) (decreases ss) =
  match ss with
  | [] -> ()
  | s::tl ->
    budget c f s.after after tl;
    count_append (quantum c f s) (journal c f s.after after tl);
    LP.append_length (H.step_draws s.action) (H.draws tl);
    match s.action with | H.Local _ ls -> local_budget c f s.before s.after ls | _ -> ()
