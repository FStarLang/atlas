module TLS13.Impl.Server.Driver.BufferedTopHandshake

#lang-pulse

open Pulse.Lib.Pervasives

module BW = TLS13.Impl.Server.Driver.BufferedWorkflow
module CM = TLS13.Impl.ConnectionState.Model
module CS = TLS13.Spec.StateMachine
module DS = TLS13.Impl.Server.Driver.State
module Interrupted = TLS13.Impl.Server.Driver.Interrupted
module SZ = FStar.SizeT
module RT = TLS13.Crypto.RandomTrace
module GR = Pulse.Lib.GhostReference
module O = TLS13.Impl.ServerCredentials
module B = TLS13.Bytes
module CL = TLS13.ConnectionLog
module HT = TLS13.Impl.Server.HandshakeTrace
module HTO = TLS13.Impl.Server.HandshakeTrace.Output
module SigTrace = TLS13.Impl.Server.SignatureTrace
module List = FStar.List.Tot

let current_result (d:DS.top_server_driver) (log:GR.ref RT.trace)
  (history:RT.trace) (before after:CS.connection_state) (certificate_chain identity secret:B.bytes)
  (fuel:nat) (status:BW.handshake_status) : slprop =
  exists* (steps:list HT.step) received draws.
    GR.pts_to log (List.append history draws) **
    Interrupted.top_after_write (status <> BW.HandshakeTransportFailed)
      d after certificate_chain identity received (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (HTO.execution before after identity secret (2 * fuel)
      (status = BW.HandshakeTransportFailed) (status = BW.HandshakeOk) draws steps /\
      BW.bounded_draws fuel status draws /\ BW.selection_source before after draws /\
      SigTrace.source identity secret before after draws /\ BW.replay_status fuel after steps == Some status)

let current_result_indexed (d:DS.top_server_driver) (read_fuel:nat) (initial_received:B.bytes)
  (log:GR.ref RT.trace) (history:RT.trace) (before after:CS.connection_state)
  (certificate_chain identity secret:B.bytes) (fuel:nat) (status:BW.handshake_status) : slprop =
  exists* (steps:list HT.step) draws.
    GR.pts_to log (List.append history draws) **
    Interrupted.top_after_write (status <> BW.HandshakeTransportFailed)
      d after certificate_chain identity (HT.received initial_received steps)
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) **
    pure (HTO.execution before after identity secret (2 * fuel)
      (status = BW.HandshakeTransportFailed) (status = BW.HandshakeOk) draws steps /\
      HT.reads_from initial_received steps /\ BW.read_budget read_fuel steps /\
      BW.bounded_draws fuel status draws /\ BW.selection_source before after draws /\
      SigTrace.source identity secret before after draws /\ BW.replay_status fuel after steps == Some status /\
      BW.startup_shape fuel steps)

fn run_connected_indexed
  (#log:GR.ref RT.trace)
  (d:DS.top_server_driver)
  (local_fuel:SZ.t)
  (network_fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.top_server_driver_connected
      d 'st0 'certificate_chain 'credential_identity 'received0 'sent0 **
    pure (CM.can_start_server 'st0)
  returns status:BW.handshake_status
  ensures
    exists* st1.
      current_result_indexed d (SZ.v local_fuel) 'received0 log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.top_server_driver_credentials)
        (SZ.v network_fuel) status **
      pure (
        status == BW.HandshakeOk ==>
        st1.CS.cs_model.CS.model_control == CS.ControlApplicationData)

fn run_connected_traced
  (#log:GR.ref RT.trace)
  (d:DS.top_server_driver)
  (local_fuel:SZ.t)
  (network_fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    DS.top_server_driver_connected
      d 'st0 'certificate_chain 'credential_identity 'received0 'sent0 **
    pure (CM.can_start_server 'st0)
  returns status:BW.handshake_status
  ensures
    exists* st1.
      current_result d log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.top_server_driver_credentials)
        (SZ.v network_fuel) status **
      pure (
        status == BW.HandshakeOk ==>
        st1.CS.cs_model.CS.model_control == CS.ControlApplicationData)

fn run_connected
  (d:DS.top_server_driver)
  (local_fuel:SZ.t)
  (network_fuel:SZ.t)
  requires
    DS.top_server_driver_connected
      d
      'st0
      'certificate_chain
      'credential_identity
      'received0
      'sent0 **
    pure (CM.can_start_server 'st0)
  returns status:BW.handshake_status
  ensures
    exists* st1 received1 sent1.
      Interrupted.top_after_write (status <> BW.HandshakeTransportFailed)
        d
        st1
        'certificate_chain
        'credential_identity
        received1
        sent1 **
      pure (
        status == BW.HandshakeOk ==>
        st1.CS.cs_model.CS.model_control == CS.ControlApplicationData)
