module Atlas.KeySchedule.ActivePairCheckedMachine

module Core = Atlas.KeySchedule.ActivePairControllerFinished
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module M = Atlas.KeySchedule.ActivePairFlightMachine
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module V = Atlas.KeySchedule.ActivePairReaderState
module G = Atlas.KeySchedule.ActiveFragment
module Writer = Atlas.KeySchedule.ActivePairWriterState
module Client = Atlas.KeySchedule.ActivePairClientChecks
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Rd = Atlas.KeySchedule.ActiveClientRecord
module T = Atlas.KeySchedule.ActiveTargetInteraction
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module R = Atlas.KeySchedule.ActivePairIdealReads
module KS = Atlas.KeySchedule.NoPSKExecution
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

type state (l:Type0) (client:N.sid) = R.answer & M.state l client

let retain (#l:Type0) (#client:N.sid) (kc:R.answer) (pc:M.state l client) : state l client = kc,pc

let checked (#l:Type0) (#alg:C.aead_alg) (client server:N.sid) (blank:l) (b:N.limits)
  (k:N.kernel l) (a:N.strategy) (width:nat -> nat) (p:G.parser) (checks:Client.checks)
  (op:nat -> S.operation alg (option Rd.opened)) (tools:Writer.tools alg)
  (other:(r:KS.nodes -> R.answer -> J.boundary l -> T.turn (Sc.server r) alg (M.state l client)))
  (_:Hello.receipt) (r:KS.nodes) ((kc,pc):state l client) =
  Map.map_turn (retain kc) (M.choose client server blank b k a width p checks op tools (other r kc) pc)

let at_issue (#l:Type0) (#alg:C.aead_alg) (client server:N.sid) (blank:l) (b:N.limits)
  (k:N.kernel l) (a:N.strategy) (prior:V.result) (ticks:pos) (weight:D.weight)
  (build:Hello.builder) (ready room:bool) (width:nat -> nat) (p:G.parser) (checks:Client.checks)
  (op:nat -> S.operation alg (option Rd.opened)) (tools:Writer.tools alg)
  (other:(r:KS.nodes -> R.answer -> J.boundary l -> T.turn (Sc.server r) alg (M.state l client)))
  (shadow:N.world l) (cell:N.cell l) (offered:nat) (cap:nat{cap <= shadow.output_left}) (remaining:nat) :
  f:Core.flight (state l client) alg{f.choose == checked client server blank b k a width p checks op tools other} =
  {Core.weight=weight;build;ready;room;cap;fuel=ticks;
   start=(fun out _ kc -> kc,M.Between (J.start client server blank b k a prior ticks remaining shadow cell offered cap out));
   choose=checked client server blank b k a width p checks op tools other}

let flight (#l:Type0) (#alg:C.aead_alg) (client server:N.sid) (blank:l) (b:N.limits)
  (k:N.kernel l) (a:N.strategy) (prior:V.result) (ticks:pos) (weight:D.weight)
  (build:Hello.builder) (ready room:bool) (width:nat -> nat) (p:G.parser) (checks:Client.checks)
  (op:nat -> S.operation alg (option Rd.opened)) (tools:Writer.tools alg)
  (other:(r:KS.nodes -> R.answer -> J.boundary l -> T.turn (Sc.server r) alg (M.state l client)))
  (cut:I.boundary l) : option (f:Core.flight (state l client) alg{
    f.choose == checked client server blank b k a width p checks op tools other}) =
  J.issue client server blank cut (at_issue client server blank b k a prior ticks weight build ready room width p checks op tools other)
