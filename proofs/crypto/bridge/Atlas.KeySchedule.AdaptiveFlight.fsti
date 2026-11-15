module Atlas.KeySchedule.AdaptiveFlight

open TLS.Types
open FStar.Real
module A = Atlas.KeySchedule.Adaptive
module Front = Atlas.KeySchedule.AdaptiveFrontend
module Flight = Atlas.KeySchedule.ServerFlight
module Finished = Atlas.KeySchedule.Finished
module Hello = Atlas.KeySchedule.Hellos
module E = Atlas.KeySchedule.Encoding
module B = TLS13.Bytes
module K = TLS.Store
module Core = TLS.Core
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module Plan = Atlas.KeySchedule.Plan
module Schedule = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH

noeq type driver = {
  hello:Hello.builder;
  flight:Flight.builder;
  finish:Finished.builder;
  failed:nat -> nat -> bytes -> TLS.Secrets.secret -> TLS.Secrets.secret -> bool;
  observe:Front.observer
}

let application_driver (d:driver) : A.driver = {
  A.hello = d.hello;
  A.finish_transcript = d.finish;
  A.observe = d.observe
}

let continue (d:driver) (x y:nat) (hello:bytes)
  (client_handshake server_handshake:TLS.Secrets.secret) : A.code =
  match d.flight hello with
  | None -> O.Ret (d.failed x y hello client_handshake server_handshake)
  | Some tail ->
    let before = E.from_bytes (B.append (E.to_bytes hello) (E.to_bytes tail)) in
    A.application (application_driver d) x y hello (d.finish before server_handshake)
      client_handshake server_handshake

let handshake_outputs (d:driver) (x y:nat) (hello:bytes) (r:Schedule.nodes) (_:unit) : A.code =
  A.outputs (Plan.address r.client_handshake) (Plan.address r.server_handshake)
    (fun client server -> continue d x y hello (fst client).K.value (fst server).K.value)

let schedule (d:driver) (x y:nat) : A.code =
  let hello = d.hello x y in
  let r = Schedule.make_nodes x y hello [] in
  O.bind (Plan.program (A.handshake_commands r)) (handshake_outputs d x y hello r)

let combine_schedule (d:driver) (client server:nat) : A.code =
  O.Call (Core.Combine client server) (fun _ -> schedule d client server)

let server_generation (d:driver) (client:nat) : A.code =
  O.Call (Core.Generate DH.group_id) (combine_schedule d client)

let program (d:driver) : A.code =
  O.Call (Core.Generate DH.group_id) (server_generation d)

val bounded (d:driver) : Lemma (Q.bounded (program d) 16)

val security (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (canonical_limit:nat) (d:driver) (on_win:bool)
  (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early output_cost:real)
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
