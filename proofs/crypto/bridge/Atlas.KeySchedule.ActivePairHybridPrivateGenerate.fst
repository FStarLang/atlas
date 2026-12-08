module Atlas.KeySchedule.ActivePairHybridPrivateGenerate

(* Core Generate under the simulator's local handler, for the multi-group
   record [DH.record f k pq]: the generic step ([generated_any]: the local
   handler runs [Core.generate] on the components and leaves the mapping
   table alone), and its three instances used by the hybrid pair game:
   group 29 (X25519, 32-byte seed), group 28 (hybrid initiator, 96-byte
   seed) and group 30+client (hybrid responder, 64-byte seed). *)

open TLS.Types
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module DHX = Atlas.KeySchedule.DHExecution
module HDX = Atlas.KeySchedule.HybridDHExecution
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module Share = Atlas.KeySchedule.HybridServerShare
module Entropy = Atlas.KeySchedule.Entropy
module EP = TLS.EndpointPolicies
module M = TLS.MappingSimulation
module J = TLS.MappingCorrespondence
module Map = TLS.Mapping
module B = TLS.Components
module Core = TLS.Core
module C = TLS.Crypto
module E = SSProve.Stopped
module D = SSProve.Distribution
module O = SSProve.Oracle
module CT = SSProve.Context

#set-options "--z3rlimit 10"

private let rec observe (#a:Type0) (d:D.dist (E.result (E.result (a & Map.table) & B.state)))
  (test:E.result (a & TLS.OutputSimulator.state) -> Tot FStar.Real.real) :
  Lemma (ensures D.expect (Cmd.flattened d) test == D.expect d (fun z -> test (CT.merge z))) (decreases d) =
  match d with | D.Abort | D.Return _ -> () | D.Choice l r | D.Weighted _ l r -> observe l test; observe r test

(* The observation of a components result with the table [m] put back. *)
let lift_at (g:nat) (m:Map.table) (test:E.result (Core.response (Core.Generate g) & TLS.OutputSimulator.state) -> Tot FStar.Real.real)
  (z:E.result (Core.response (Core.Generate g) & B.state)) : FStar.Real.real =
  match z with
  | E.Win -> test E.Win
  | E.Normal (v,t) -> test (E.Normal (v,(m,t)))

private let generated_at (pr:C.primitives) (l limit:nat) (dh:Core.dh) (g:nat) (m:Map.table) (s:B.state)
  (test:E.result (Core.response (Core.Generate g) & TLS.OutputSimulator.state) -> Tot FStar.Real.real) :
  Lemma (D.expect (Cmd.local pr dh l limit (Core.Generate g) (m,s)) test ==
    D.expect (Cmd.core pr dh limit (Core.Generate g) s) (lift_at g m test)) =
  let step = Cmd.core pr dh limit in
  assert (Map.implementation l (Core.Generate g) m == CT.forward #Core.request #Map.table #Core.response (Core.Generate g) m)
    by (FStar.Tactics.trefl ());
  let d = E.run (Map.implementation l (Core.Generate g) m) step s in
  assert (Cmd.local pr dh l limit (Core.Generate g) (m,s) == Cmd.flattened d);
  observe #(Core.response (Core.Generate g)) d test;
  assert (d == E.run (CT.forward #Core.request #Map.table #Core.response (Core.Generate g) m) step s);
  assert (D.expect (Cmd.local pr dh l limit (Core.Generate g) (m,s)) test ==
    D.expect (E.run (CT.forward #Core.request #Map.table #Core.response (Core.Generate g) m) step s) (fun z -> test (CT.merge z)));
  CT.forward_sound #Core.request #Map.table #B.state #Core.response (Core.Generate g) m step s test;
  assert (D.expect (E.run (CT.forward #Core.request #Map.table #Core.response (Core.Generate g) m) step s) (fun z -> test (CT.merge z)) ==
    D.expect (step (Core.Generate g) s) (fun x -> match x with | E.Win -> test E.Win
      | E.Normal (value,next) -> test (E.Normal (value,(m,next)))))
    by (FStar.Tactics.apply_lemma (`CT.forward_sound));
  D.expect_ext (step (Core.Generate g) s)
    (fun x -> match x with | E.Win -> test E.Win
      | E.Normal (value,next) -> test (E.Normal (value,(m,next))))
    (lift_at g m test)

let lift (m:Map.table) (test:E.result (nat & TLS.OutputSimulator.state) -> Tot FStar.Real.real)
  (z:E.result (nat & B.state)) : FStar.Real.real =
  match z with
  | E.Win -> test (E.Win #(nat & (Map.table & B.state)))
  | E.Normal (v,t) -> test (E.Normal #(nat & (Map.table & B.state)) (v,(m,t)))

let generated_any (pr:C.primitives) (l limit:nat) (dh:Core.dh) (g:nat) (m:Map.table) (s:B.state)
  (test:E.result (nat & TLS.OutputSimulator.state) -> Tot FStar.Real.real) :
  Lemma (D.expect (Cmd.local pr dh l limit (Core.Generate g) (m,s)) test ==
    D.expect (E.run (Core.generate dh g) (B.step pr (EP.endpoint limit)) s) (lift m test)) =
  generated_at pr l limit dh g m s test;
  D.expect_ext (Cmd.core pr dh limit (Core.Generate g) s) (lift_at g m test) (lift m test);
  assert (Cmd.core pr dh limit (Core.Generate g) s == E.run (Core.generate dh g) (B.step pr (EP.endpoint limit)) s)

(* Group 29 under the multi-group record: the X25519 exponent. *)
let generate_x25519 (pr:C.primitives) (policy:B.policy) (f:X.functions) (k:K.functions) (pq:bool)
  (s:B.state) (test:E.result (nat & B.state) -> Tot FStar.Real.real) :
  Lemma (D.expect (E.run (Core.generate (DH.record f k pq) DH.group_id) (B.step pr policy) s) test ==
    D.expect (Entropy.sample 32) (fun seed -> test (E.Normal (DH.encode (f.X.public seed),DHX.written f seed s)))) =
  let dh = DH.record f k pq in
  M.generate_expect pr policy dh 0 DH.group_id s test;
  D.expect_bind (dh.Core.sample_exponent DH.group_id)
    (fun seed -> M.generate_result dh DH.group_id seed s) test;
  assert (dh.Core.sample_exponent DH.group_id == D.map DH.encode (Entropy.sample 32));
  D.expect_map (Entropy.sample 32) DH.encode
    (fun seed -> D.expect (M.generate_result dh DH.group_id seed s) test);
  let one (seed:TLS13.Crypto.Spec.x25519_private) : Lemma
    (D.expect (M.generate_result dh DH.group_id (DH.encode seed) s) test ==
      test (E.Normal (DH.encode (f.X.public seed),DHX.written f seed s))) =
    DH.public_realizes f seed;
    assert (M.generate_result dh DH.group_id (DH.encode seed) s ==
      M.generate_result (DH.completion f) DH.group_id (DH.encode seed) s);
    assert (J.write_exponent s (DH.encode (f.X.public seed)) (DH.encode seed) ==
      DHX.written f seed s) by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun seed -> D.expect (M.generate_result dh DH.group_id (DH.encode seed) s) test)
    (fun seed -> test (E.Normal (DH.encode (f.X.public seed),DHX.written f seed s)))

let x25519 (pr:C.primitives) (l limit:nat) (f:X.functions) (pq:bool) (m:Map.table) (s:B.state)
  (test:E.result (nat & TLS.OutputSimulator.state) -> Tot FStar.Real.real) :
  Lemma (D.expect (Cmd.local pr (DH.record f f.X.kem pq) l limit (Core.Generate DH.group_id) (m,s)) test ==
    D.expect (Entropy.sample 32) (fun a -> test (E.Normal (DH.encode (f.X.public a),(m,DHX.written f a s))))) =
  generated_any pr l limit (DH.record f f.X.kem pq) DH.group_id m s test;
  generate_x25519 pr (EP.endpoint limit) f f.X.kem pq s (lift m test);
  D.expect_ext (Entropy.sample 32)
    (fun a -> lift m test (E.Normal (DH.encode (f.X.public a),DHX.written f a s)))
    (fun a -> test (E.Normal (DH.encode (f.X.public a),(m,DHX.written f a s))))

let initiator (pr:C.primitives) (l limit:nat) (f:X.functions{X.realizes f}) (pq:bool) (m:Map.table) (s:B.state)
  (test:E.result (nat & TLS.OutputSimulator.state) -> Tot FStar.Real.real) :
  Lemma (D.expect (Cmd.local pr (DH.record f f.X.kem pq) l limit (Core.Generate DH.hybrid_client_group) (m,s)) test ==
    D.expect (Entropy.sample 96) (fun csk ->
      test (E.Normal (HDX.client_pub f csk,(m,HDX.written_initiator f csk s))))) =
  generated_any pr l limit (DH.record f f.X.kem pq) DH.hybrid_client_group m s test;
  HDX.generate_initiator pr (EP.endpoint limit) f pq s (lift m test);
  D.expect_ext (Entropy.sample 96)
    (fun csk -> lift m test (E.Normal (HDX.client_pub f csk,HDX.written_initiator f csk s)))
    (fun csk -> test (E.Normal (HDX.client_pub f csk,(m,HDX.written_initiator f csk s))))

(* The simulator's view of the responder: as [HDX.responded], table kept. *)
let sresponded (f:X.functions) (client:K.client_share) (m:Map.table) (s:B.state)
  (test:E.result (nat & TLS.OutputSimulator.state) -> Tot FStar.Real.real) (sk:K.server_private) : FStar.Real.real =
  HDX.responded f client s (lift m test) sk

let responder (pr:C.primitives) (l limit:nat) (f:X.functions{X.realizes f}) (pq:bool) (client:K.client_share)
  (m:Map.table) (s:B.state) (test:E.result (nat & TLS.OutputSimulator.state) -> Tot FStar.Real.real) :
  Lemma (requires DH.initiator_ok f (DH.encode_bytes client))
    (ensures D.expect (Cmd.local pr (DH.record f f.X.kem pq) l limit (Core.Generate (Share.responder client)) (m,s)) test ==
      D.expect (Entropy.sample 64) (sresponded f client m s test)) =
  generated_any pr l limit (DH.record f f.X.kem pq) (Share.responder client) m s test;
  HDX.generate_responder pr (EP.endpoint limit) f pq client s (lift m test);
  D.expect_ext (Entropy.sample 64) (HDX.responded f client s (lift m test)) (sresponded f client m s test)
