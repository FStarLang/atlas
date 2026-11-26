module Atlas.KeySchedule.ActivePairReaderBudget

module V = Atlas.KeySchedule.ActivePairReaderState
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module J = Atlas.KeySchedule.ActivePairJournalCut
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Mac = Atlas.KeySchedule.ActiveFinished
module Tools = Atlas.KeySchedule.ActivePairFlightTools
module Plan = Atlas.KeySchedule.ActivePairRefreshSelect
module RNG = Atlas.KeySchedule.RandomTrace
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Ingress = Atlas.KeySchedule.ActiveClientIngress
module K = Atlas.KeySchedule.ActiveClientClock
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module State = Atlas.KeySchedule.ActivePairReceiveState

// A selected drive has already consumed one action; r counts the actions
// after it. Charge at most one increment per drive, not per reader turn.
let fits (b:N.limits) (r:nat) (rd:V.result) : prop =
  match rd.projection with | None -> True | Some pre -> pre.seq + 1 + r <= b.actions

let installed (b:N.limits) (cfg:CS.connection_config) (raw:B.bytes) (pc:K.cursor)
  (physical:B.bytes) (ahead:V.pending) (remaining:nat{remaining < b.actions}) :
  Lemma (fits b remaining (Setup.installed cfg raw pc physical ahead)) = ()

let later (b:N.limits) (client server:N.sid) (j:nat) (h:H.handle) (seen:list Mac.word)
  (remaining:nat) (post:T.state E.local) (u:T.state E.local) (sid:N.sid) (o c r:nat)
  (before:V.result{fits b remaining before}) (next:V.result) :
  Lemma (requires Later.facts client server j h seen remaining post (J.DriveAt u sid o c r) /\
    (match before.projection with | Some pre -> V.sequence_bound (pre.seq+1) next | None -> None? next.projection))
    (ensures fits b r next) =
  match before.projection,next.projection with | Some _,Some _ | _,None -> () | None,Some _ -> false_elim ()

let opener (b:N.limits) (client:N.sid) (k:N.kernel E.local) (plan:Plan.plan) (cfg:CS.connection_config)
  (capacity:nat) (policy:RNG.failure_policy) (remaining:nat) (rd:V.result{fits b remaining rd}) :
  Lemma (match rd.projection,Tools.selected client k plan cfg capacity b.actions policy with
    | Some pre,Some tools -> (match V.prepare rd.pc pre rd.physical' rd.ahead' with
      | None -> True | Some r -> r.pre.seq <= b.actions /\
        tools.Tools.opener r.pre.seq == S.open_record (CS.aead_alg_of_cipher_suite plan.header.suite) r.pre.seq Ingress.capacity)
    | _,_ -> True) =
  match rd.projection,Tools.resolve client k plan with | Some pre,Some m ->
    let alg = CS.aead_alg_of_cipher_suite plan.header.suite in
    let tools = Tools.provision alg cfg capacity b.actions m policy in
    assert (tools.opener pre.State.seq == S.open_record alg pre.State.seq Ingress.capacity);
    (match V.select_operation rd.pc pre with | None | Some (_,_) -> ())
  | _,_ -> ()
