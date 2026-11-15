module Atlas.KeySchedule.Adaptive

open TLS.Types
open FStar.Real
module H = TLS.Handles
module K = TLS.Store
module Core = TLS.Core
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module Plan = Atlas.KeySchedule.Plan
module Schedule = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH

type answer = K.tagged & bool
type code = O.code Core.request Core.response bool

noeq type driver = {
  hello:nat -> nat -> bytes;
  finish_transcript:bytes -> TLS.Secrets.secret -> bytes;
  observe:nat -> nat -> bytes -> bytes ->
    TLS.Secrets.secret -> TLS.Secrets.secret -> TLS.Secrets.secret -> TLS.Secrets.secret -> bool
}

let outputs (left right:H.output_handle) (continue:answer -> answer -> code) : code =
  O.Call (Core.GetOutput left) (fun first ->
    O.Call (Core.GetOutput right) (continue first))

let handshake_commands (r:Schedule.nodes) : list Plan.legal_operation =
  [r.early; r.early_salt; r.handshake; r.handshake_salt; r.master;
   r.client_handshake; r.server_handshake]

let application_commands (r:Schedule.nodes) : list Plan.legal_operation =
  [r.client_application; r.server_application]

let application_outputs (d:driver) (x y:nat) (hello finished:bytes)
  (client_handshake server_handshake:TLS.Secrets.secret) (r:Schedule.nodes) (_:unit) : code =
  outputs (Plan.address r.client_application) (Plan.address r.server_application)
    (fun client server -> O.Ret (d.observe x y hello finished client_handshake server_handshake
      (fst client).value (fst server).value))

let application (d:driver) (x y:nat) (hello finished:bytes)
  (client_handshake server_handshake:TLS.Secrets.secret) : code =
  let r = Schedule.make_nodes x y hello finished in
  O.bind (Plan.program (application_commands r))
    (application_outputs d x y hello finished client_handshake server_handshake r)

let handshake_outputs (d:driver) (x y:nat) (hello:bytes) (r:Schedule.nodes) (_:unit) : code =
  outputs (Plan.address r.client_handshake) (Plan.address r.server_handshake)
    (fun client server ->
      application d x y hello (d.finish_transcript hello (fst server).value)
        (fst client).value (fst server).value)

let schedule (d:driver) (x y:nat) : code =
  let hello = d.hello x y in
  let r = Schedule.make_nodes x y hello [] in
  O.bind (Plan.program (handshake_commands r)) (handshake_outputs d x y hello r)

let combine_schedule (d:driver) (client server:nat) : code =
  O.Call (Core.Combine client server) (fun _ -> schedule d client server)

let server_generation (d:driver) (client:nat) : code =
  O.Call (Core.Generate DH.group_id) (combine_schedule d client)

let program (d:driver) : code =
  O.Call (Core.Generate DH.group_id) (server_generation d)

val outputs_bounded (left right:H.output_handle) (continue:answer -> answer -> code) (budget:nat)
  : Lemma
      (requires forall first second. Q.bounded (continue first second) budget)
      (ensures Q.bounded (outputs left right continue) (budget+2))

val application_bounded (d:driver) (x y:nat) (hello finished:bytes)
  (client_handshake server_handshake:TLS.Secrets.secret)
  : Lemma (Q.bounded (application d x y hello finished client_handshake server_handshake) 4)

val bounded (d:driver) : Lemma (Q.bounded (program d) 16)

val security (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (canonical_limit:nat) (d:driver) (on_win:bool)
  (preprocess:TLS.DPatternReduction.stage -> Tot FStar.Real.real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:FStar.Real.real)
  : Lemma
      (requires 32 <= canonical_limit /\
        TLS.DPatternReduction.assumptions p parse dh 0 canonical_limit (program d) on_win preprocess /\
        (forall bit. TLS.RealHybrid.assumptions
          (TLS.RealHybrid.context p parse dh 0 canonical_limit (program d) on_win bit)
          entry sodh xtr xpd hash) /\
        (forall bit. TLS.EndpointReduction.assumptions
          (TLS.RealHybrid.context p parse dh 0 canonical_limit (program d) on_win bit)
          endpoint_hash early output_cost))
      (ensures SSProve.Game.indistinguishable
        (TLS.Check.observe p parse dh Core.real_policy false 0 (program d) on_win)
        (TLS.OutputSimulator.observe p dh 0 canonical_limit parse (program d) on_win)
        (fun b -> b)
        ((TLS.DPatternReduction.cost preprocess +.
          TLS.RealHybrid.chain_cost canonical_limit entry sodh xtr xpd hash) +.
          (endpoint_hash +. (early +. output_cost))))
