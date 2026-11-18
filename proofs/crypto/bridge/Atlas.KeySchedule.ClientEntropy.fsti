module Atlas.KeySchedule.ClientEntropy

#lang-pulse

open Pulse.Lib.Pervasives
open Pulse.Lib.Array.PtsTo

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module CH = TLS13.Wire.Generated.ClientHello
module SH = TLS13.Wire.Generated.ServerHello
module RT = TLS13.Crypto.RandomTrace
module ST = TLS13.Impl.Client.StartTrace
module DS = TLS13.Impl.Client.Driver.State
module Connect = TLS13.Impl.Client.Driver.Connect
module GR = Pulse.Lib.GhostReference
module Selected = Atlas.KeySchedule.SelectedX25519
module List = FStar.List.Tot
module SZ = FStar.SizeT
module U16 = FStar.UInt16
module U8 = FStar.UInt8
module Repr = TLS13.Impl.ConnectionState.Repr
module Prefix = Atlas.KeySchedule.ClientEntropyPrefix

val initial (server_name trust_anchors:B.bytes) (validation_time:SZ.t)
  : Lemma
      ((Repr.configured_initial_state server_name trust_anchors validation_time)
        .CS.cs_model.CS.model_handshake.CS.hs_start == None)

let recorded_start (history final_history:RT.trace) (start:CS.handshake_start) : prop =
  exists draws. final_history == List.append history draws /\ ST.recorded draws start

val source (before after:CS.connection_state) (history final_history:RT.trace)
  (start:CS.handshake_start)
  : Lemma
      (requires
        before.cs_model.model_handshake.hs_start == None /\
        ST.traced before after history final_history /\
        after.cs_model.model_handshake.hs_start == Some start)
      (ensures recorded_start history final_history start)

val checkpoint (before after:CS.connection_state) (history final_history:RT.trace)
  (start:CS.handshake_start) (ch:CH.clientHello) (sh:SH.serverHello)
  (seed:C.x25519_private) (peer:C.x25519_public) (shared:C.secret)
  : Lemma
      (requires
        before.cs_model.model_handshake.hs_start == None /\
        ST.traced before after history final_history /\
        Reach.connection_state_consistent after /\
        Selected.client_snapshot after start ch sh seed shared /\
        CS.server_hello_kex sh == Some (| C.KexX25519, peer |))
      (ensures
        recorded_start history final_history start /\
        CS.client_hello_kex ch C.KexX25519 == Some (C.x25519_public_from_private seed) /\
        C.x25519_shared seed peer == Some shared)

noextract
fn connect_indexed
  (#log:GR.ref RT.trace)
  (d:DS.client_driver)
  (host:array U8.t) (host_len:SZ.t) (port:U16.t)
  (local_fuel:SZ.t) (fuel:SZ.t)
  requires DS.client_driver_live d 'before **
           GR.pts_to log 'history **
           pts_to host 'host_bytes **
           pure (B.length 'host_bytes == SZ.v host_len /\
             'before.CS.cs_model.CS.model_handshake.CS.hs_start == None)
  returns status:DS.driver_workflow_status
  ensures exists* after final_history.
    GR.pts_to log final_history **
    Connect.current_result_indexed d 'before after 'history final_history (SZ.v fuel) status **
    pts_to host 'host_bytes **
    pure (
      TLS13.Impl.Client.RandomTrace.bounded_trace (SZ.v fuel)
        (status = DS.DriverWorkflowStepFailed) 'history final_history /\
      ST.traced 'before after 'history final_history /\
      (forall start. after.CS.cs_model.CS.model_handshake.CS.hs_start == Some start ==>
        recorded_start 'history final_history start))

noextract
fn connect_initial_indexed
  (#log:GR.ref RT.trace)
  (config:CS.connection_config{config.config_role == CS.ClientEndpoint})
  (d:DS.client_driver)
  (host:array U8.t) (host_len:SZ.t) (port:U16.t)
  (local_fuel:SZ.t) (fuel:SZ.t)
  requires DS.client_driver_live d (CS.initial config) **
           GR.pts_to log 'history **
           pts_to host 'host_bytes **
           pure (B.length 'host_bytes == SZ.v host_len)
  returns status:DS.driver_workflow_status
  ensures exists* after final_history.
    GR.pts_to log final_history **
    Connect.current_result_indexed d (CS.initial config) after 'history final_history (SZ.v fuel) status **
    pts_to host 'host_bytes **
    pure (Prefix.exact_trace 'history final_history /\
      ST.traced (CS.initial config) after 'history final_history /\
      (forall start. after.CS.cs_model.CS.model_handshake.CS.hs_start == Some start ==>
        recorded_start 'history final_history start))

noextract
fn connect
  (#log:GR.ref RT.trace)
  (d:DS.client_driver)
  (host:array U8.t) (host_len:SZ.t) (port:U16.t)
  (local_fuel:SZ.t) (fuel:SZ.t)
  requires DS.client_driver_live d 'before **
           GR.pts_to log 'history **
           pts_to host 'host_bytes **
           pure (B.length 'host_bytes == SZ.v host_len /\
             'before.CS.cs_model.CS.model_handshake.CS.hs_start == None)
  returns status:DS.driver_workflow_status
  ensures exists* after final_history.
    GR.pts_to log final_history **
    Connect.current_result d 'before after 'history final_history (SZ.v fuel) status **
    pts_to host 'host_bytes **
    pure (
      TLS13.Impl.Client.RandomTrace.bounded_trace (SZ.v fuel)
        (status = DS.DriverWorkflowStepFailed) 'history final_history /\
      ST.traced 'before after 'history final_history /\
      (forall start. after.CS.cs_model.CS.model_handshake.CS.hs_start == Some start ==>
        recorded_start 'history final_history start))
