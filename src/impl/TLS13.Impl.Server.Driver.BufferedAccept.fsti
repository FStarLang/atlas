module TLS13.Impl.Server.Driver.BufferedAccept

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module BTrans = TLS13.Impl.Server.Driver.BufferedTransport
module BW = TLS13.Impl.Server.Driver.BufferedWorkflow
module CL = TLS13.ConnectionLog
module CM = TLS13.Impl.ConnectionState.Model
module CS = TLS13.Spec.StateMachine
module DS = TLS13.Impl.Server.Driver.State
module GR = Pulse.Lib.GhostReference
module HT = TLS13.Impl.Server.HandshakeTrace
module HTO = TLS13.Impl.Server.HandshakeTrace.Output
module L = FStar.List.Tot
module O = TLS13.Impl.ServerCredentials
module RT = TLS13.Crypto.RandomTrace
module SigTrace = TLS13.Impl.Server.SignatureTrace
module SZ = FStar.SizeT
module U16 = FStar.UInt16
module U8 = FStar.UInt8

type accept_status =
  | BufferedAcceptOk
  | BufferedAcceptListenFailed
  | BufferedAcceptTransportFailed
  | BufferedAcceptExhausted
  | BufferedAcceptHandshakeFailed

let handshake_status (last:BW.handshake_status) : accept_status =
  match last with
  | BW.HandshakeOk -> BufferedAcceptOk
  | BW.HandshakeExhausted -> BufferedAcceptExhausted
  | BW.HandshakeTransportFailed -> BufferedAcceptTransportFailed
  | _ -> BufferedAcceptHandshakeFailed

let execution (before after:CS.connection_state) (identity secret:B.bytes)
  (fuel:nat) (status:accept_status) (last:option BW.handshake_status)
  (steps:list HT.step) (draws:RT.trace) : prop =
  HTO.execution before after identity secret (2 * fuel)
    (not (HT.complete steps)) (status = BufferedAcceptOk) draws steps /\
  BW.selection_source before after draws /\ SigTrace.source identity secret before after draws /\
  (match last with
   | None -> steps == [] /\ draws == [] /\ before == after /\
       (status == BufferedAcceptListenFailed \/ status == BufferedAcceptTransportFailed)
   | Some hs -> status == handshake_status hs /\ BW.bounded_draws fuel hs draws /\
       BW.replay_status fuel after steps == Some hs /\ BW.startup_shape fuel steps /\
       (hs = BW.HandshakeTransportFailed <==> not (HT.complete steps)))

let current_outcome (d:DS.top_server_driver) (st:CS.connection_state)
  (certificate_chain identity received sent:B.bytes) (status:accept_status) : slprop =
  match status with
  | BufferedAcceptOk ->
    DS.top_server_driver_connected d st certificate_chain identity received sent **
    pure (st.CS.cs_model.CS.model_control == CS.ControlApplicationData)
  | _ -> BTrans.closed_indexed d st certificate_chain identity received sent

let current_result (d:DS.top_server_driver) (log:GR.ref RT.trace) (history:RT.trace)
  (before after:CS.connection_state) (certificate_chain identity secret:B.bytes)
  (fuel:nat) (status:accept_status) : slprop =
  exists* (steps:list HT.step) received draws.
    GR.pts_to log (L.append history draws) **
    current_outcome d after certificate_chain identity received
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) status **
    pure (exists last. execution before after identity secret fuel status last steps draws)

let current_result_indexed (d:DS.top_server_driver) (read_fuel:nat) (log:GR.ref RT.trace) (history:RT.trace)
  (before after:CS.connection_state) (certificate_chain identity secret:B.bytes)
  (fuel:nat) (status:accept_status) : slprop =
  exists* (steps:list HT.step) draws.
    GR.pts_to log (L.append history draws) **
    current_outcome d after certificate_chain identity (HT.received B.empty steps)
      (HT.sent before.CS.cs_wire_log.CL.raw_sent steps) status **
    pure (HT.reads_from B.empty steps /\ BW.read_budget read_fuel steps /\
      (exists last. execution before after identity secret fuel status last steps draws))

fn run_indexed
  (#log:GR.ref RT.trace)
  (d:DS.top_server_driver)
  (source:BTrans.server_transport_source)
  (bind_host:array U8.t) (bind_host_len:SZ.t) (port:U16.t)
  (local_fuel network_fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    BTrans.owns_server_transport_source source 'bind_host_bytes port **
    DS.top_server_driver_live d 'st0 'certificate_chain 'credential_identity **
    pts_to bind_host 'bind_host_bytes **
    pure (B.length 'bind_host_bytes == SZ.v bind_host_len /\ CM.can_start_server 'st0)
  returns status:accept_status
  ensures
    BTrans.owns_server_transport_source source 'bind_host_bytes port **
    pts_to bind_host 'bind_host_bytes **
    (exists* st1.
      current_result_indexed d (SZ.v local_fuel) log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.top_server_driver_credentials) (SZ.v network_fuel) status)

fn run_traced
  (#log:GR.ref RT.trace)
  (d:DS.top_server_driver)
  (source:BTrans.server_transport_source)
  (bind_host:array U8.t) (bind_host_len:SZ.t) (port:U16.t)
  (local_fuel network_fuel:SZ.t)
  requires
    GR.pts_to log 'history **
    BTrans.owns_server_transport_source source 'bind_host_bytes port **
    DS.top_server_driver_live d 'st0 'certificate_chain 'credential_identity **
    pts_to bind_host 'bind_host_bytes **
    pure (B.length 'bind_host_bytes == SZ.v bind_host_len /\ CM.can_start_server 'st0)
  returns status:accept_status
  ensures
    BTrans.owns_server_transport_source source 'bind_host_bytes port **
    pts_to bind_host 'bind_host_bytes **
    (exists* st1.
      current_result d log 'history 'st0 st1 'certificate_chain 'credential_identity
        (O.private_material d.DS.top_server_driver_credentials) (SZ.v network_fuel) status)

fn run
  (d:DS.top_server_driver)
  (source:BTrans.server_transport_source)
  (bind_host:array U8.t)
  (bind_host_len:SZ.t)
  (port:U16.t)
  (local_fuel:SZ.t)
  (network_fuel:SZ.t)
  requires
    BTrans.owns_server_transport_source
      source 'bind_host_bytes port **
    DS.top_server_driver_live
      d 'st0 'certificate_chain 'credential_identity **
    pts_to bind_host 'bind_host_bytes **
    pure (
      B.length 'bind_host_bytes == SZ.v bind_host_len /\
      CM.can_start_server 'st0)
  returns status:accept_status
  ensures
    BTrans.owns_server_transport_source
      source 'bind_host_bytes port **
    pts_to bind_host 'bind_host_bytes **
    (match status with
     | BufferedAcceptOk ->
       exists* wire_received wire_sent pending app_log.
         DS.top_server_channel_inv
           d wire_received wire_sent pending app_log
     | _ ->
       exists* st1.
         DS.top_server_driver_closed
           d st1 'certificate_chain 'credential_identity)
