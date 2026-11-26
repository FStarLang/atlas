module Atlas.KeySchedule.ActivePairReadCommit

module N = Atlas.KeySchedule.ActiveHandshake
module B = TLS13.Bytes
module K = Atlas.KeySchedule.ActiveClientClock
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module W = Atlas.KeySchedule.ActiveWaitingFinished
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module State = Atlas.KeySchedule.ActivePairDrainState
module Commit = Atlas.KeySchedule.ActivePairClientCommit

type opened_reply = Rd.decision & W.reply

let fresh (v:option opened_reply) (digest:Atlas.KeySchedule.ActiveFinished.word)
  (seen:list Atlas.KeySchedule.ActiveFinished.word) : bool =
  match v with | Some (_,(_,_,Some _)) -> not (FStar.List.Tot.mem digest seen) | _ -> false

let clock (ticks:pos) (v:option opened_reply) : K.cursor =
  match v with | None -> K.Stop DS.DriverWorkflowExhausted
  | Some (_,((status,_),_,_)) -> if status <> CT.StepOk then K.Stop DS.DriverWorkflowStepFailed
    else if ticks = 1 then K.Stop DS.DriverWorkflowExhausted else K.Tick (ticks-1)

let after (t:B.bytes) (seq:nat) (buf:G.buffer) (how:Rd.decision) (reply:W.reply) =
  let r,attempt,tag = reply in
  if fst r <> CT.StepOk then None else
    Some ((if Some? tag then W.accepted else W.waiting), W.through t tag,
      (if Some? tag then 0 else W.sequence seq how), G.residual (W.buffered buf how) attempt)

let pending (wire:B.bytes) (v:option opened_reply) = match v with
  | None -> wire
  | Some (_,((_,n),_,_)) -> B.drop (min n (B.length wire)) wire

let exhausted (ticks:pos) : Lemma (K.public_status (clock ticks None) == N.Failure) = ()

let clock_exact (ticks:pos) (cs:TLS13.Spec.StateMachine.connection_state) (how:Rd.decision) (reply:W.reply) :
  Lemma (requires (let r,_,tag = reply in fst r == CT.StepOk ==>
    cs.cs_model.model_control == (if Some? tag then W.accepted else W.waiting)))
    (ensures (let r,_,_ = reply in clock ticks (Some (how,reply)) ==
      (if fst r = CT.StepOk then K.boundary (ticks-1) cs else K.Stop DS.DriverWorkflowStepFailed))) =
  State.boundary_exact (ticks-1) cs

let shadow (#s:Type0) (b:N.limits) (client:N.sid) (blank:s) (w:N.world s) (c:N.cell s)
  (offered:nat) (cap:nat{cap <= w.output_left}) (used:nat{used <= min offered (B.length c.pending)})
  (ticks:pos) (v:option opened_reply) =
  Commit.commit b client blank w c offered cap used (K.public_status (clock ticks v))
