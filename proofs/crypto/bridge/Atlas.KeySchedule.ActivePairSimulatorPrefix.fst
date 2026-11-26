module Atlas.KeySchedule.ActivePairSimulatorPrefix

module Scope = Atlas.KeySchedule.ActivePairSimulatorAccess
module Plan = Atlas.KeySchedule.Plan
module N = Atlas.KeySchedule.NoPSKExecution
module Ad = Atlas.KeySchedule.Adaptive
module Core = TLS.Core
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module H = TLS.Handles
module O = SSProve.Oracle
module E = SSProve.Stopped
module X = SSProve.Context
module A = SSProve.Access
module D = SSProve.Distribution
module Ho = SSProve.Hoare

#set-options "--z3rlimit 10"

let none (_:H.output_handle) = false
let unchanged (start:F.state) (s:F.state) : prop = s == start

private let read_only (q:F.request{Scope.output none q}) (s:F.state) :
  Lemma (D.supported (F.step q s) (Ho.outcome (fun _ st -> unchanged s st))) =
  match q with | F.Read h ->
    let d = TLS.Store.get h (s (H.name_of h)) in
    let post = Ho.outcome (fun (_:F.response (F.Read h)) st -> unchanged s st) in
    let wrap (v:F.response (F.Read h)) = E.Normal (v,s) in
    D.supported_all d (fun v -> post (wrap v)); D.supported_map d wrap post

private let remote (#a:Type0) (code:O.code F.request F.response a) (store:F.state) :
  Lemma (requires A.uses code (Scope.output none))
    (ensures D.supported (E.run code F.step store) (Ho.outcome (fun _ st -> unchanged store st))) =
  let inv = unchanged store in
  let law (q:F.request{Scope.output none q}) (s:F.state{inv s}) :
    Lemma (D.supported (F.step q s) (Ho.outcome (fun _ st -> inv st))) = read_only q s in
  Ho.access_invariant code (Scope.output none) F.step (unchanged store) law store;
  Ho.sound code F.step (fun _ st -> unchanged store st) store

let frame (#a:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (parse:TLS.Check.transcript)
  (p:O.code Core.request Core.response a) (local:Sim.state) (store:F.state) :
  Lemma (requires A.uses p (Scope.permits none))
    (ensures (let code = X.reduce p (F.implementation (Sim.simulate pr dh l limit parse)) local in
      D.supported (E.run code F.step store) (Ho.outcome (fun _ st -> unchanged store st)))) =
  Scope.program pr dh l limit parse none p local;
  remote (X.reduce p (F.implementation (Sim.simulate pr dh l limit parse)) local) store

let first (r:N.nodes) : list Plan.legal_operation = [r.early;r.early_salt;r.handshake;r.handshake_salt;r.master]
let last (r:N.nodes) : list Plan.legal_operation = [r.client_handshake;r.server_handshake]

let split (r:N.nodes) : Lemma (Ad.handshake_commands r == FStar.List.Tot.append (first r) (last r)) =
  assert (Ad.handshake_commands r == FStar.List.Tot.append (first r) (last r)) by (FStar.Tactics.trefl ())

private let prepend (op:Plan.legal_operation{not (TLS.Dependencies.is_output (H.name_of (Plan.address op)))})
  (ops:list Plan.legal_operation) :
  Lemma (requires A.uses (Plan.program ops) (Scope.permits none))
    (ensures A.uses (Plan.program (op::ops)) (Scope.permits none)) =
  match op with | Plan.ExtractNode _ _ _ -> () | Plan.ExpandNode n parent args ->
    match Core.label n false with | None | Some _ -> ()

let setup (r:N.nodes) : Lemma (A.uses (Plan.program (first r)) (Scope.permits none)) =
  prepend r.master []; prepend r.handshake_salt [r.master];
  prepend r.handshake [r.handshake_salt;r.master];
  prepend r.early_salt [r.handshake;r.handshake_salt;r.master];
  prepend r.early [r.early_salt;r.handshake;r.handshake_salt;r.master]

let before_outputs (hello:TLS.Types.bytes) : O.code Core.request Core.response unit =
  let g = Core.Generate Atlas.KeySchedule.DH.group_id in
  O.Call g (fun x -> O.Call g (fun y -> O.Call (Core.Combine x y) (fun _ ->
    Plan.program (first (N.make_nodes x y hello [])))))

let prefix_frame (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (parse:TLS.Check.transcript)
  (hello:TLS.Types.bytes) (local:Sim.state) (store:F.state) :
  Lemma (let code = X.reduce (before_outputs hello) (F.implementation (Sim.simulate pr dh l limit parse)) local in
    D.supported (E.run code F.step store) (Ho.outcome (fun _ st -> unchanged store st))) =
  FStar.Classical.forall_intro_2 (fun x y -> setup (N.make_nodes x y hello []));
  frame pr dh l limit parse (before_outputs hello) local store
