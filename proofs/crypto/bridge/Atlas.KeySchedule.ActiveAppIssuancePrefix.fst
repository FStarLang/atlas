module Atlas.KeySchedule.ActiveAppIssuancePrefix

open TLS.Types
module N = Atlas.KeySchedule.NoPSKExecution
module P = Atlas.KeySchedule.Plan
module A = SSProve.Access
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module X = SSProve.Context
module Ho = SSProve.Hoare
module Scope = Atlas.KeySchedule.ActivePairSimulatorAccess
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module H = TLS.Handles
module K = TLS.Store
module Core = TLS.Core
module Slot = Atlas.KeySchedule.ActiveOutputSlots

let other (h:H.output_handle) = H.name_of h <> CAT && H.name_of h <> SAT
let same (start st:F.state) = start CAT == st CAT /\ start SAT == st SAT

private let issue (h:H.output_handle{other h}) (hon:bool) (v:TLS.Secrets.secret) (s:F.state) :
  Lemma (D.supported (F.issue h hon v s) (Ho.outcome #unit (fun _ st -> same s st))) =
  let n = H.name_of h in let tag:K.tagged = {algorithm=H.algorithm h;value=v} in
  let d = K.set true TLS.Log.F TLS.Log.NoMap (Some (H.level h)) h hon tag (s n) in
  let post = Ho.outcome #unit (fun _ st -> same s st) in
  let each (x:E.result (H.handle & K.state n)) : Lemma (post (F.finish s n x)) =
    match x with | E.Win | E.Normal _ -> () in
  Slot.issue_at s n h hon v; FStar.Classical.forall_intro each;
  D.supported_all d (fun x -> post (F.finish s n x)); D.supported_map d (F.finish s n) post

private let step (q:F.request{Scope.output other q}) (s:F.state) :
  Lemma (D.supported (F.step q s) (Ho.outcome #(F.response q) (fun _ st -> same s st))) =
  match q as op returns squash (D.supported (F.step op s) (Ho.outcome #(F.response op) (fun _ st -> same s st))) with
  | F.Fresh h -> (match H.algorithm h with | None -> () | Some a ->
    issue h true (TLS.Secrets.zeros (TLS.Secrets.width a)) s)
  | F.Chosen h v -> issue h false v s
  | F.Read h ->
    let d = K.get h (s (H.name_of h)) in
    let post = Ho.outcome #(K.tagged & bool) (fun _ st -> same s st) in
    let wrap (v:K.tagged & bool) = E.Normal (v,s) in
    D.supported_all d (fun v -> post (wrap v)); D.supported_map d wrap post

let kept (db:F.state) (u:F.state) = same db u /\ Slot.coherent u
private let output_prefix (#a:Type0) (code:O.code F.request F.response a{A.uses code (Scope.output other)})
  (db:F.state{Slot.coherent db}) :
  Lemma (D.supported (E.run code F.step db) (Ho.outcome #a (fun _ u -> kept db u))) =
  let law (q:F.request{Scope.output other q}) (u:F.state{kept db u}) :
    Lemma (D.supported (F.step q u) (Ho.outcome #(F.response q) (fun _ z -> kept db z))) =
    let d = F.step q u in let keep = Ho.outcome #(F.response q) (fun _ z -> same u z) in
    let ok = Ho.outcome #(F.response q) (fun _ z -> Slot.coherent z) in
    let post = Ho.outcome #(F.response q) (fun _ z -> kept db z) in
    step q u; Slot.step_coherent q u; D.supported_conj d keep ok;
    let each (v:E.result (F.response q & F.state)) : Lemma (keep v /\ ok v ==> post v) =
      match v with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro each; D.supported_mono d (fun v -> keep v /\ ok v) post in
  Ho.access_invariant code (Scope.output other) F.step (kept db) law db;
  Ho.sound code F.step (fun _ u -> kept db u) db

let keep (#a:Type0) (db:F.state) (_:a) (u:F.state) = kept db u

let prefix (#a:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (parse:TLS.Check.transcript)
  (prog:O.code Core.request Core.response a{A.uses prog (Scope.permits other)}) (st:Sim.state)
  (db:F.state{Slot.coherent db}) :
  Lemma (let code = X.reduce prog (F.implementation (Sim.simulate pr dh l limit parse)) st in
    D.supported (E.run code F.step db) (Ho.outcome #(E.result (a & Sim.state)) (keep db))) =
  Scope.program pr dh l limit parse other prog st;
  let code = X.reduce prog (F.implementation (Sim.simulate pr dh l limit parse)) st in
  output_prefix code db;
  let post = Ho.outcome #(E.result (a & Sim.state)) (fun _ u -> kept db u) in
  let target = Ho.outcome #(E.result (a & Sim.state)) (keep db) in
  let each (v:E.result (E.result (a & Sim.state) & F.state)) : Lemma (post v ==> target v) =
    match v with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro each; D.supported_mono (E.run code F.step db) post target

let commands (r:N.nodes) = Atlas.KeySchedule.Adaptive.handshake_commands r

let prepend (op:P.legal_operation{H.name_of (P.address op) <> CAT /\ H.name_of (P.address op) <> SAT})
  (tail:list P.legal_operation) :
  Lemma (requires A.uses (P.program tail) (Scope.permits other))
    (ensures A.uses (P.program (op::tail)) (Scope.permits other)) =
  match op with | P.ExtractNode _ _ _ -> () | P.ExpandNode n _ _ ->
    match Core.label n false with | None | Some _ -> ()

let schedule (r:N.nodes) :
  Lemma (A.uses (P.program (commands r)) (Scope.permits other) /\
    N.commands r == FStar.List.Tot.append (commands r) [r.client_application;r.server_application]) =
  let end_ops = [r.client_handshake;r.server_handshake] in
  prepend r.server_handshake []; prepend r.client_handshake [r.server_handshake];
  prepend r.master end_ops; prepend r.handshake_salt (r.master::end_ops);
  prepend r.handshake (r.handshake_salt::r.master::end_ops);
  prepend r.early_salt (r.handshake::r.handshake_salt::r.master::end_ops);
  prepend r.early (r.early_salt::r.handshake::r.handshake_salt::r.master::end_ops);
  assert (N.commands r == FStar.List.Tot.append (commands r) [r.client_application;r.server_application]) by (FStar.Tactics.trefl ())

let first_pair (r:N.nodes) (u:F.state) =
  Slot.coherent u /\
  TLS.Log.query (P.address r.client_application) (u CAT).log == None /\
  TLS.Log.query (P.address r.server_application) (u SAT).log == None

let at_application (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript)
  (r:N.nodes) (st:Sim.state) (db:F.state{first_pair r db}) :
  Lemma (let code = X.reduce (P.program (commands r)) (F.implementation (Sim.simulate pr dh 0 limit parse)) st in
    D.supported (E.run code F.step db) (Ho.outcome #(E.result (unit & Sim.state)) (fun _ u -> first_pair r u))) =
  let prog = P.program (commands r) in
  let code = X.reduce prog (F.implementation (Sim.simulate pr dh 0 limit parse)) st in
  let before = Ho.outcome #(E.result (unit & Sim.state)) (keep db) in
  let after = Ho.outcome #(E.result (unit & Sim.state)) (fun _ u -> first_pair r u) in
  let each (v:E.result (E.result (unit & Sim.state) & F.state)) : Lemma (before v ==> after v) =
    match v with | E.Win | E.Normal _ -> () in
  schedule r; prefix pr dh 0 limit parse prog st db;
  FStar.Classical.forall_intro each; D.supported_mono (E.run code F.step db) before after

let initial (r:N.nodes) : Lemma (first_pair r F.initial) = Slot.coherent_initial ()
