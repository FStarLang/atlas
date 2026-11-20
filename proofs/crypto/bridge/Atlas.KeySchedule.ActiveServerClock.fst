module Atlas.KeySchedule.ActiveServerClock

module N = Atlas.KeySchedule.ActiveHandshake
module H = TLS13.Impl.Server.HandshakeTrace
module W = TLS13.Impl.Server.Driver.BufferedWorkflow
module BL = TLS13.Impl.Server.Driver.BufferedLocal
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module BN = TLS13.Impl.Server.Driver.BufferedNetwork
module BS = Common.BufferedStream
module CS = TLS13.Spec.StateMachine

// Fuel belongs to the running native invocation, not the scheduler's
// write quota. A not-ready probe and the following read share one tick.
type cursor = | Tick : nat -> cursor | Read : pos -> cursor | Stop : W.handshake_status -> cursor

let boundary (fuel:nat) (st:CS.connection_state) : cursor =
  if fuel = 0 then Stop W.HandshakeExhausted else
  match st.cs_model.model_control with
  | CS.ControlApplicationData -> Stop W.HandshakeOk
  | CS.ControlFailed _ -> Stop W.HandshakeStepFailed
  | _ -> Tick fuel

let advance (pc:cursor) (s:H.step) : option cursor =
  match pc with
  | Stop _ -> None
  | Read fuel ->
    (match s.action with
     | H.Network _ _ _ _ result ->
       (match result.BN.completed_drive_outcome with
        | BS.DriveYield _ _ _ _ | BS.DriveProgress _ _ _ -> Some (boundary (fuel-1) s.after)
        | BS.DriveExhausted -> Some (Stop W.HandshakeExhausted)
        | _ -> Some (Stop W.HandshakeStepFailed))
     | _ -> None)
  | Tick fuel ->
    if fuel = 0 || not (W.entry_active s.before) then None else
    match s.action with
    | H.StartServer | H.Local BL.LocalProcessed _ | H.Flight BH.ServerFlightOk _ _ ->
      Some (boundary (fuel-1) s.after)
    | H.Local BL.LocalNotReady _ -> Some (Read fuel)
    | H.Local BL.LocalTransportFailed _ | H.Flight BH.ServerFlightTransportFailed _ _ ->
      Some (Stop W.HandshakeTransportFailed)
    | H.Local _ _ | H.Flight _ _ _ -> Some (Stop W.HandshakeStepFailed)
    | H.StoppedRefresh H.RefreshRandomFailed _ -> Some (Stop W.HandshakeRandomFailed)
    | H.StoppedRefresh H.RefreshSelectionNotReady _ -> Some (Stop W.HandshakeSelectionNotReady)
    | H.StoppedRefresh H.RefreshSentinelCollision _ -> Some (Stop W.HandshakeSentinelCollision)
    | H.Network _ _ _ _ _ -> None

let public_status (pc:cursor) : N.status =
  match pc with | Stop W.HandshakeOk -> N.Success | Stop _ -> N.Failure | _ -> N.Running

let rec run (pc:cursor) (steps:list H.step) : Tot (option W.handshake_status) (decreases steps) =
  match steps with
  | [] -> (match pc with | Stop last -> Some last | _ -> None)
  | s::tl -> (match advance pc s with | None -> None | Some next -> run next tl)

let rec exact (identity secret:TLS13.Bytes.bytes) (fuel:nat) (before after:CS.connection_state)
  (steps:list H.step{H.follows identity secret before after steps})
  : Lemma (run (boundary fuel before) steps == W.replay_status fuel after steps) (decreases steps) =
  match steps with
  | [] -> ()
  | s::tl ->
    if fuel = 0 || not (W.entry_active before) then () else
    match s.action with
    | H.StartServer | H.Local BL.LocalProcessed _ | H.Flight BH.ServerFlightOk _ _ ->
      exact identity secret (fuel-1) s.after after tl
    | H.Local BL.LocalNotReady _ ->
      (match tl with
       | [] -> ()
       | net::tail -> (match net.action with
         | H.Network _ _ _ _ result -> (match result.BN.completed_drive_outcome with
           | BS.DriveYield _ _ _ _ | BS.DriveProgress _ _ _ -> exact identity secret (fuel-1) net.after after tail
           | _ -> (match tail with | [] | _::_ -> ()))
         | _ -> ()))
    | _ -> (match tl with | [] | _::_ -> ())
