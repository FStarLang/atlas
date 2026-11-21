module Atlas.KeySchedule.ActiveNativeServer

#lang-pulse

open Pulse.Lib.Pervasives
module N = Atlas.KeySchedule.ActiveHandshake
module J = Atlas.KeySchedule.ActiveServerJournal
module Clock = Atlas.KeySchedule.ActiveServerClock
module S = Atlas.KeySchedule.Signing
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module DS = TLS13.Impl.Server.Driver.State
module H = TLS13.Impl.Server.HandshakeTrace
module Output = TLS13.Impl.Server.HandshakeTrace.Output
module Top = TLS13.Impl.Server.Driver.BufferedTopHandshake
module I = TLS13.Impl.Server.Driver.Interrupted
module W = TLS13.Impl.Server.Driver.BufferedWorkflow
module O = TLS13.Impl.ServerCredentials
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module L = FStar.List.Tot
module SZ = FStar.SizeT

noextract
fn handshake
  (#log:GR.ref RT.trace)
  (d:DS.top_server_driver)
  (#cred:erased N.credential)
  (#f:erased S.functions)
  (local_fuel fuel:SZ.t)
  requires GR.pts_to log 'history **
    DS.top_server_driver_connected d 'before 'chain cred.N.identity 'incoming 'sent **
    pure (CM.can_start_server 'before /\ J.profile cred /\ S.realizes cred.N.identity cred.N.scalar f /\
      O.private_material d.DS.top_server_driver_credentials == (cred.N.scalar <: B.bytes))
  returns status:W.handshake_status
  ensures exists* after (steps:list H.step) draws.
    GR.pts_to log (L.append 'history draws) **
    I.top_after_write (status <> W.HandshakeTransportFailed) d after 'chain cred.N.identity
      (H.received 'incoming steps) (H.sent 'before.CS.cs_wire_log.raw_sent steps) **
    pure (J.profile cred /\ S.realizes cred.N.identity cred.N.scalar f /\
      Output.execution 'before after cred.N.identity cred.N.scalar (2 * SZ.v fuel)
        (status = W.HandshakeTransportFailed) (status = W.HandshakeOk) draws steps /\
      H.reads_from 'incoming steps /\ W.read_budget (SZ.v local_fuel) steps /\
      W.replay_status (SZ.v fuel) after steps == Some status /\
      Clock.run (Clock.boundary (SZ.v fuel) 'before) steps == Some status /\
      W.bounded_draws (SZ.v fuel) status draws /\ W.startup_shape (SZ.v fuel) steps /\
      L.length (J.signing_attempts (J.journal cred f 'before after steps)) <= SZ.v fuel /\
      (status == W.HandshakeOk ==> after.CS.cs_model.CS.model_control == CS.ControlApplicationData) /\
      L.map J.Production? (J.journal cred f 'before after steps) == J.operations steps)
{
  let status = Top.run_connected_indexed #log d local_fuel fuel;
  with after. _;
  unfold (Top.current_result_indexed d (SZ.v local_fuel) 'incoming log 'history 'before after 'chain
    cred.N.identity (O.private_material d.DS.top_server_driver_credentials) (SZ.v fuel) status);
  with steps draws. _;
  Clock.exact cred.N.identity cred.N.scalar (SZ.v fuel) 'before after steps;
  J.complete cred f 'before after steps;
  J.budget cred f 'before after steps;
  status
}
