module Atlas.KeySchedule.ActivePairSetupTurns

module Setup = Atlas.KeySchedule.ActivePairClientSetup
module M = Atlas.KeySchedule.ActivePairFlightMachine
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module Prefix = Atlas.KeySchedule.ActivePairOfferWait
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module T = Atlas.KeySchedule.ActiveTargetInteraction
module H = Atlas.KeySchedule.ActiveFinishedInstall
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution
module B = TLS13.Bytes

let initial = Setup.initial

let resume (#l #a:Type0) (#client:N.sid)
  (z:Atlas.KeySchedule.ActivePairFlightBoundary.boundary l) (kc:a) (pc:Setup.cursor) (cut:I.boundary l)
  : option Setup.cursor & (a & M.state l client) =
  Some pc,(kc,M.Boundary {z with cut=cut})

let scheduled (#l #a:Type0) (#client:N.sid) (#h:H.handle) (#alg:C.aead_alg)
  (z:Atlas.KeySchedule.ActivePairFlightBoundary.boundary l) (kc:a)
  (law:option (Setup.cursor & D.dist (I.boundary l))) :
  T.turn h alg (option Setup.cursor & (a & M.state l client)) =
  match law with | None -> T.Stop | Some v -> T.Draw (D.map (resume #l #a #client z kc (fst v)) (snd v))

let choose (#l #a:Type0) (#h:H.handle) (#alg:C.aead_alg) (client:N.sid)
  (out:Hello.receipt) (pre:option Setup.cursor) (kc:a) (m:M.state l client)
  (schedule:B.bytes -> Setup.cursor -> I.boundary l -> option (Setup.cursor & D.dist (I.boundary l)))
  (forward:option Setup.cursor -> M.state l client -> T.turn h alg (option Setup.cursor & (a & M.state l client))) :
  T.turn h alg (option Setup.cursor & (a & M.state l client)) =
  match pre,m,out.issued with
  | Some Setup.Closed,_,_ -> T.Stop
  | Some (Setup.Installed rd),M.Boundary z,_ -> forward None (M.Boundary {z with client_state=rd})
  | Some pc,M.Boundary z,Some pair ->
    (if not (Setup.selected client z.cut) then forward pre m else
      scheduled z kc (schedule (snd pair) pc z.cut))
  | _ -> forward pre m

let server_tail (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (client:N.sid)
  (z:Atlas.KeySchedule.ActivePairFlightBoundary.boundary l)
  (d:option (Atlas.KeySchedule.ActivePairWriterState.progress & D.dist (I.boundary l))) :
  T.turn h alg (M.state l client) =
  match d with | None -> T.Stop | Some v ->
    T.Draw (D.map (fun cut -> M.Boundary {z with server_state=fst v;cut}) (snd v))


