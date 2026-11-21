module Atlas.KeySchedule.ActiveServerPostHello

module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module J = Atlas.KeySchedule.ActiveServerJournal
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module S = Atlas.KeySchedule.Signing
module I = Atlas.KeySchedule.ActiveServerInstall
module W = Atlas.KeySchedule.ActiveFlightWrite
module Sig = Atlas.KeySchedule.ActiveServerSignQuantum
module Fin = Atlas.KeySchedule.ActiveFinishedWrite
module Call = Atlas.KeySchedule.ActiveSigningCall
module F = Atlas.KeySchedule.ServerFlightReplay
module A = Atlas.KeySchedule.ActivePrefix
module CS = TLS13.Spec.StateMachine
module Sch = TLS13.Impl.Server.Schedule
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module H = TLS13.Impl.Server.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module E = Atlas.KeySchedule.Encoding
module CPI = Common.ProtocolImplementation
module SZ = FStar.SizeT

type action = | Install | Emit : W.phase -> action | Sign | Finish

let select (st:CS.connection_state) : option action =
  let h = st.cs_model.model_handshake in
  if Some? (Sch.installation_kind st) then Some Install else
  match st.cs_model.model_control with
  | CS.ControlHandshaking CS.HsServerHelloSent -> Some (Emit 0)
  | CS.ControlHandshaking CS.HsServerEncryptedFlightSent ->
    if None? h.hs_certificate then Some (Emit 1) else
    if None? h.hs_certificate_verify then Some Sign else
    if not h.hs_certificate_verify_verified then Some (Emit 3) else Some Finish
  | _ -> None

let secret (st:CS.connection_state) : option C.secret =
  match st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic with
  | None -> None
  | Some m -> if B.length m.CS.traffic_secret = 32 then Some m.traffic_secret else None

type result (available cap:nat) = Sig.result available cap
noeq type instruction (available cap:nat) =
  | Done : result available cap -> instruction available cap
  | Attempt : B.bytes -> Sig.replay available cap -> instruction available cap

let issue (point:N.point) (st:CS.connection_state) (fuel:pos) (available cap:nat)
  : GTot (instruction available cap) =
  match select st with
  | Some Install -> Done (I.quantum st fuel available cap)
  | Some Sign -> Attempt st.cs_model.model_handshake.hs_transcript (Sig.concrete st fuel available cap)
  | Some (Emit p) -> Done (match secret st with
      | Some key -> W.quantum p st key fuel available cap | None -> None)
  | Some Finish -> Done (match secret st with
      | Some key -> Fin.quantum point st key fuel available cap | None -> None)
  | None -> Done None

let enabled (st:CS.connection_state) : prop =
  match select st with
  | Some Install -> not (BL.certificate_guard_failed st)
  | Some Sign -> Sig.enabled st
  | Some (Emit p) -> (match secret st with | Some t -> W.enabled p st t | None -> False)
  | Some Finish -> (match secret st with | Some t -> Fin.enabled st t | None -> False)
  | None -> False

let corresponds (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s}) (fuel:pos) (#available #cap:nat) (out:result available cap) : GTot prop =
  match out with
  | None -> False
  | Some (pc,q) -> K.advance (K.Tick fuel) s == Some pc /\ q.local' == s.after /\
    q.consumed == 0 /\ q.outcome == K.public_status pc /\ q.draws == RT.public_history (H.step_draws s.action) /\
    q.milestones == Mil.milestones c f s /\ q.attempts == J.signing_attempts (J.quantum c f s) /\
    (match s.action with | H.Local _ [l] -> q.emitted == CPI.output_prefix l.network l.written | _ -> False)

let native (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s /\ enabled s.before}) (fuel:pos) (available cap:nat)
  : Lemma (requires (match s.action with | H.Local _ [l] -> SZ.v l.written == min cap (SZ.v l.response.network_out_len)
      | _ -> True))
    (ensures (match issue c.verification_point s.before fuel available cap with
      | Done r -> corresponds c f s fuel r /\ H.step_draws s.action == []
      | Attempt t k -> t == s.before.cs_model.model_handshake.hs_transcript /\
        (match H.step_draws s.action with | [e] -> e.RT.width == 32 /\
          (if e.width = 32 then corresponds c f s fuel (k (Call.observed f (A.input_spec t) e.value)) else False)
         | _ -> False))) =
  let st = s.before in
  match select st with
  | None -> false_elim ()
  | Some Install ->
    let l = Atlas.KeySchedule.ServerInstallationPrefix.next c.identity c.scalar s in
    Atlas.KeySchedule.ServerKeyInstallation.next_kind c.identity c.scalar l;
    Atlas.KeySchedule.ServerKeyInstallation.silent c.identity c.scalar l;
    FStar.Seq.lemma_eq_elim (CPI.output_prefix l.network l.written) B.empty;
    I.native c f s fuel available cap
  | Some Sign ->
    Sig.native c f s fuel available cap;
    (match s.action with
     | H.Local _ [l] ->
       F.next_kind 2 c.identity l;
       Atlas.KeySchedule.ActiveServerSignStep.native c f l;
       FStar.Seq.lemma_eq_elim (CPI.output_prefix l.network l.written) B.empty
     | _ -> false_elim ())
  | Some (Emit p) ->
    let t = Some?.v (secret st) in
    W.native p c f s t fuel available cap;
    (match s.action with | H.Local _ [l] ->
      F.next_kind p c.identity l;
      (match p with | 0 | 1 | _ -> assert (J.receipt_of c f l == None))
     | _ -> false_elim ())
  | Some Finish ->
    Fin.native c f s (Some?.v (secret st)) fuel available cap;
    match s.action with | H.Local _ [l] ->
      F.next_kind 4 c.identity l;
      (match J.receipt_of c f l with | Some (J.Production _ _) -> () | _ -> false_elim ())
    | _ -> false_elim ()
