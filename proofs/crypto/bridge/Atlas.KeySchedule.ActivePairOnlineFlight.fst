module Atlas.KeySchedule.ActivePairOnlineFlight

open FStar.Real
module Online = Atlas.KeySchedule.ActivePairOnlineWait
module Prefix = Atlas.KeySchedule.ActivePairOfferWait
module Select = Atlas.KeySchedule.ActivePairRefreshSelect
module Checked = Atlas.KeySchedule.ActivePairCheckedMachine
module Core = Atlas.KeySchedule.ActivePairControllerFinished
module Game = Atlas.KeySchedule.ActivePairControllerGame
module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module W = Atlas.KeySchedule.ActivePairWriterState
module Check = Atlas.KeySchedule.ActivePairClientChecks
module R = Atlas.KeySchedule.ActivePairIdealReads
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module T = Atlas.KeySchedule.ActiveTargetInteraction
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module Nodes = Atlas.KeySchedule.NoPSKExecution
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Label = Atlas.KeySchedule.ActiveTrafficPRF
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module D = SSProve.Distribution
module P = Atlas.KeySchedule.ClientHelloSampling
module RNG = Atlas.KeySchedule.RandomTrace
module Start = Atlas.KeySchedule.ActivePairStartupGame
module Suites = Atlas.KeySchedule.ActivePairNegotiatedFlight
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Turns = Atlas.KeySchedule.ActivePairSetupTurns
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Ser = Atlas.KeySchedule.HelloSerializer
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module Read = Atlas.KeySchedule.RecordRead
module Fin = Atlas.KeySchedule.Finished

#set-options "--z3rlimit 10"

module Tools = Atlas.KeySchedule.ActivePairFlightTools

type state (client:N.sid) = option Setup.cursor & Checked.state E.local client

let installed (#client:N.sid) (v:Checked.state E.local client) : state client = None,v
let pending (#client:N.sid) (pre:Setup.cursor) (v:Checked.state E.local client) : state client = Some pre,v

let forward (#client:N.sid) (#alg:C.aead_alg) (#h:Atlas.KeySchedule.ActiveFinishedInstall.handle)
  (pre:option Setup.cursor) (op:T.turn h alg (Checked.state E.local client)) : T.turn h alg (state client) =
  match pre with | None -> Map.map_turn installed op | Some pc -> Map.map_turn (pending pc) op

let online_choose (#alg:C.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener) (cfg:CS.connection_config) (width:nat -> nat)
  (under:(Hello.receipt -> r:Nodes.nodes -> Checked.state E.local client -> T.turn (Sc.server r) alg (Checked.state E.local client)))
  (out:Hello.receipt) (r:Nodes.nodes) ((pre,(kc,m)):state client) : T.turn (Sc.server r) alg (state client) =
  let dispatch (pre:option Setup.cursor) (m:M.state E.local client) =
    forward pre (under out r (kc,m)) in
  Turns.choose client out pre kc m (Setup.schedule client server blank b k a network ser clear cfg width) dispatch

let wrap (#alg:C.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (x:Prefix.local)
  (v:Core.flight (Checked.state E.local client) alg) : Core.flight (state client) alg =
    let start (out:Hello.receipt) (r:Nodes.nodes) (kc:R.answer) : state client =
      Some (Turns.initial out x),v.start out r kc in
    {Core.weight=v.weight;build=v.build;ready=v.ready;room=v.room;cap=v.cap;fuel=v.fuel;start;
     choose=online_choose #alg client server blank b k a network ser clear cfg width v.choose}

let tail (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (width:nat -> nat) (plan:Select.plan) (server_read_fuel:pos) (rd:Read.message_decoder) (fin:Fin.builder)
  (r:Nodes.nodes) (kc:R.answer) (z:J.boundary E.local) : T.turn (Sc.server r) (CS.aead_alg_of_cipher_suite plan.header.suite) (M.state E.local client) =
  let d = W.tail_schedule client plan.server blank b k a width server_read_fuel plan.ingress rd fin (fst kc).TLS.Store.value z.server_state z.cut in
  Turns.server_tail client z d

let finish (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (x:Prefix.local) (plan:Select.plan)
  (server_read_fuel:pos) (rd:Read.message_decoder) (fin:Fin.builder)
  (tools:Tools.handlers (CS.aead_alg_of_cipher_suite plan.header.suite)) =
  let other = tail client blank b k a width plan server_read_fuel rd fin in
  match Checked.flight client plan.server blank b k a (Prefix.prior cfg x) plan.ticks plan.weight plan.build
    plan.ready plan.room width tools.parser tools.checks tools.opener tools.writer other plan.cut with
  | None -> None | Some v -> Some (wrap client plan.server blank b k a network ser clear cfg width x v)

let pack (#s:Type0) (alg:C.aead_alg) (arg:option (Core.flight s alg)) : option (Suites.packed s) =
  match arg with | None -> None | Some f -> Some {Suites.alg=alg;flight=f}

let build (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (cfg:CS.connection_config)
  (network:nat) (width:nat -> nat) (server_read_fuel:pos) (credential_capacity:nat) (policy:RNG.failure_policy)
  (ser:Ser.client_serializer) (clear:Rd.opener) (fin:Fin.builder) (x:Prefix.local) (plan:Select.plan) (rd:Read.message_decoder) =
  match Tools.selected client k plan cfg credential_capacity b.actions policy with | None -> None | Some tools ->
  let alg = CS.aead_alg_of_cipher_suite plan.header.suite in
  pack alg (finish client blank b k a network ser clear cfg width x plan server_read_fuel rd fin tools)

let flights (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (cfg:CS.connection_config) (p:P.p256_public_function) (network:nat) (ticks:pos)
  (policy:RNG.failure_policy) (width:nat -> nat) (world:N.world E.local)
  (cell:N.cell E.local{world.at client == Some cell /\ cell.live /\ cell.side == N.Client})
  (offered:nat) (cap:nat{cap <= world.output_left}) (skip remaining:nat) (server_read_fuel:pos) (credential_capacity:nat) :
  GTot (Start.receipt -> Tot (D.dist (option (Suites.packed (state client))))) =
  Online.select client blank b k a cfg p network ticks Select.fresh width world cell offered cap skip remaining
    (Online.provision cfg (build client blank b k a cfg network width server_read_fuel credential_capacity policy))
