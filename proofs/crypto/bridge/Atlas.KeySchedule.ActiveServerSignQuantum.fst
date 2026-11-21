module Atlas.KeySchedule.ActiveServerSignQuantum

module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module J = Atlas.KeySchedule.ActiveServerJournal
module Mil = Atlas.KeySchedule.ActiveServerMilestone
module S = Atlas.KeySchedule.Signing
module Sig = Atlas.KeySchedule.ActiveServerSignStep
module A = Atlas.KeySchedule.ActivePrefix
module Call = Atlas.KeySchedule.ActiveSigningCall
module F = Atlas.KeySchedule.ServerFlightReplay
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module H = TLS13.Impl.Server.HandshakeTrace
module LT = TLS13.Impl.Server.LocalTrace
module ST = TLS13.Impl.Server.Types
module Sch = TLS13.Impl.Server.Schedule
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module W = TLS13.Impl.Server.Driver.BufferedWorkflow
module RT = TLS13.Crypto.RandomTrace
module I = Atlas.KeySchedule.ActiveCredentialProgram
module P = Atlas.KeySchedule.ActiveCredentialProjection
module D = SSProve.Distribution
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module U = Atlas.KeySchedule.ActiveCredentialUnion
module V = Atlas.KeySchedule.ClientSignature
module E = Atlas.KeySchedule.Encoding

let enabled (st:CS.connection_state) : prop = F.at_phase 2 st /\ not (BL.certificate_guard_failed st)

let quantum (before:CS.connection_state) (fuel:pos) (available cap:nat) (reply:Call.reply)
  : GTot (option (K.cursor & N.quantum CS.connection_state N.Server available cap)) =
  match Sig.resume before.cs_model.model_handshake.hs_transcript reply with
  | None -> None
  | Some u ->
    let after = Sig.state before u in
    let pc = if u.status = ST.StepOk then K.boundary (fuel-1) after else K.Stop W.HandshakeStepFailed in
    Some (pc,{N.local'=after; consumed=0; emitted=B.empty; attempts=[u.attempted]; draws=u.draws;
      outcome=K.public_status pc; milestones=[]})

private let supported (before:CS.connection_state{enabled before}) : Lemma (~(BL.unsupported before)) =
  if BL.unsupported before then
    eliminate exists (a:ST.next_local_action).
      ST.next_local_action_sound before a /\ Sch.flight_decision before a /\
      a.next_local_ready /\ not (BL.supported_kind a.next_local_kind)
    with (F.scheduled 2 before a)

let native (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s /\ enabled s.before}) (fuel:pos) (available cap:nat)
  : Lemma (match H.step_draws s.action with
    | [e] -> e.RT.width == 32 /\ (if e.width = 32 then
      let t = s.before.cs_model.model_handshake.hs_transcript in
      match quantum s.before fuel available cap (Call.observed f (A.input_spec t) e.value) with
      | Some (pc,q) -> K.advance (K.Tick fuel) s == Some pc /\ q.local' == s.after /\
        q.draws == RT.public_history (H.step_draws s.action) /\ q.outcome == K.public_status pc /\
        q.consumed == 0 /\ q.emitted == B.empty /\ q.milestones == Mil.milestones c f s /\
        q.attempts == J.signing_attempts (J.quantum c f s)
      | None -> False else False)
    | _ -> False) =
  F.public_gate 2 s.before 0;
  supported s.before;
  match s.action with
  | H.Local status steps ->
    (match steps with
     | l::[] ->
       F.next_kind 2 c.identity l;
       Sig.native c f l;
       (match l.entropy with
        | [e] ->
          let t = l.before.cs_model.model_handshake.hs_transcript in
          (match Sig.resume t (Call.observed f (A.input_spec t) e.value) with
           | Some u ->
             (match u.cv with | None | Some _ -> ());
             (match status with | BL.LocalStepFailed | BL.LocalProcessed | _ -> ())
           | None -> false_elim ())
        | _ -> false_elim ())
     | [] -> (match status with | BL.LocalStepFailed | BL.LocalNotReady | _ -> false_elim ())
     | _ -> false_elim ())
  | _ -> false_elim ()

type result (available cap:nat) = option (K.cursor & N.quantum CS.connection_state N.Server available cap)
type replay (available cap:nat) = Call.reply -> Tot (result available cap)

let concrete (before:CS.connection_state) (fuel:pos) (available cap:nat)
  : GTot (r:replay available cap{forall reply. r reply == quantum before fuel available cap reply}) =
  let run = quantum before fuel available cap in
  let missing = run (false,None),run (true,None) in
  let table = Atlas.KeySchedule.Finite.tabulate 4096 (fun x -> run (true,Some (E.to_bytes x))) None in
  let r (reply:Call.reply) : result available cap =
    match reply with
    | (ok,None) -> if ok then snd missing else fst missing
    | (ok,Some bytes) -> if ok && B.length bytes <= 4096 then table (E.from_bytes bytes) else None in
  let law (reply:Call.reply) : Lemma (r reply == run reply) =
    match reply with | (_,None) -> () | (_,Some bytes) -> E.bytes_inverse bytes in
  FStar.Classical.forall_intro law;
  r

let instruction (#n:nat) (#c:pos) (#available #cap:nat) (slot:P.index c) (t:A.transcript n)
  (failure:D.weight) (r:replay available cap) (next:result available cap -> I.program n c) : I.program n c =
  O.Call (I.Attempt slot t failure) (fun reply -> next (r reply))

private let branch (#n:nat) (#c:pos) (#available #cap:nat) (slot:P.index c) (t:A.transcript n)
  (failure:D.weight) (r:replay available cap) (next:result available cap -> I.program n c)
  (setup:U.provisioning c) (input:A.cv_input n) (v:V.verifier) (st:U.state n c)
  : Lemma (let st' = U.put st slot {(st slot) with seen=t::(st slot).seen} in
    I.play setup input v (instruction slot t failure r next) st == D.bind (I.signing_draw A.signing_nonces failure)
      (fun nonce -> I.play setup input v (next (r (Call.observed (setup.signer slot) (input t) nonce))) st')) =
  _ by (FStar.Tactics.norm [delta_only [`%I.play; `%instruction]; iota; zeta]; FStar.Tactics.smt ())

let online (#n:nat) (#c:pos) (#available #cap:nat) (slot:P.index c) (t:A.transcript n)
  (failure:D.weight) (r:replay available cap) (next:result available cap -> I.program n c)
  (setup:U.provisioning c) (input:A.cv_input n) (v:V.verifier) (st:U.state n c)
  (test:U.state n c -> Tot FStar.Real.real) (q:nat)
  : Lemma (requires forall x. Q.bounded (next x) q)
    (ensures (let p = instruction slot t failure r next in
      let st' = U.put st slot {(st slot) with seen=t::(st slot).seen} in
      Q.bounded (I.compile p) (q+1) /\
      D.expect (U.run (U.oracle setup) (U.key setup) input (U.public setup) v (I.compile p) st) test ==
      D.expect (D.bind (I.signing_draw A.signing_nonces failure)
        (fun nonce -> I.play setup input v (next (r (Call.observed (setup.signer slot) (input t) nonce))) st')) test)) =
  let p = instruction slot t failure r next in
  I.budget p (q+1);
  I.exact setup input v p st test;
  branch slot t failure r next setup input v st
