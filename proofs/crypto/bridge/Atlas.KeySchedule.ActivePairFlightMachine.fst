module Atlas.KeySchedule.ActivePairFlightMachine

module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module V = Atlas.KeySchedule.ActivePairReaderState
module Frame = Atlas.KeySchedule.ActivePairReaderFrame
module Client = Atlas.KeySchedule.ActivePairClientReader
module Checks = Atlas.KeySchedule.ActivePairClientChecks
module Writer = Atlas.KeySchedule.ActivePairWriterState
module Server = Atlas.KeySchedule.ActivePairServerWriter
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module H = Atlas.KeySchedule.ActiveFinishedInstall
module T = Atlas.KeySchedule.ActiveTargetInteraction
module S = Atlas.KeySchedule.ActiveSiblingRecords
module G = Atlas.KeySchedule.ActiveFragment
module Rd = Atlas.KeySchedule.ActiveClientRecord
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Joint = Atlas.KeySchedule.ActivePairFlightBoundary
open Atlas.KeySchedule.ActivePairFlightBoundary

#set-options "--z3rlimit 10"

// Retain the other selected endpoint privately while a reader uses several turns.
noeq type state (l:Type0) (client:N.sid) =
  | Boundary : boundary l -> state l client
  | ClientStep : Writer.progress -> f:Frame.frame l client -> V.reader ->
      pc:V.cursor (boundary l){not (V.Resume? pc)} -> state l client
  | Between : D.dist (boundary l) -> state l client

let reading (#l:Type0) (#client:N.sid) (w:Writer.progress) (v:Frame.machine l (boundary l) client) : state l client =
  match v with | Frame.Outside b -> Boundary b | Frame.Inside f r pc -> ClientStep w f r pc
let writing (#l:Type0) (#client:N.sid) (v:Map.cursor (boundary l)) : state l client =
  match v with | Map.At b -> Boundary b | Map.Between d -> Between d

let sample (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (#client:N.sid) (d:D.dist (boundary l)) :
  T.turn h alg (state l client) =
  T.Draw (D.map Boundary d)

let choose (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (client server:N.sid) (blank:l)
  (b:N.limits) (k:N.kernel l) (a:N.strategy) (width:nat -> nat) (parser:G.parser) (checks:Checks.checks)
  (op:nat -> S.operation alg (option Rd.opened)) (tools:Writer.tools alg)
  (other:boundary l -> T.turn h alg (state l client)) (cur:state l client) : T.turn h alg (state l client) =
  match cur with
  | Between d -> sample d
  | ClientStep w f r pc ->
    Map.map_turn (reading w) (Client.step client server blank b k a width parser checks op (client_next w) f r pc)
  | Boundary raw ->
    Joint.dispatch client server blank raw (fun _ -> T.Stop) other
      (fun w r cut -> match Client.enter client server blank b k a width parser checks op (client_next w) r cut with
        | None -> None | Some turn -> Some (Map.map_turn (reading w) turn))
      (fun c v cut -> match Server.enter client server blank b k a tools v (server_next c) cut with
        | None -> None | Some turn -> Some (Map.map_turn writing turn))
