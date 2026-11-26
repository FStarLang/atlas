module Atlas.KeySchedule.ActivePairSimulatorAccess

module Sim = TLS.OutputSimulator
module Set = TLS.OutputSetSimulation
module Check = TLS.Check
module Front = TLS.OutputCheckSimulation
module Core = TLS.Core
module F = TLS.OutputFunctionality
module B = TLS.Components
module H = TLS.Handles
module Dep = TLS.Dependencies
module K = TLS.Store
module O = SSProve.Oracle
module A = SSProve.Access
module E = SSProve.Stopped
module X = SSProve.Context

let rec weaken (#q #a:Type0) (#r:q -> Type0) (p:O.code q r a) (l u:q -> bool) :
  Lemma (requires A.uses p l /\ (forall x. l x ==> u x)) (ensures A.uses p u) (decreases p) =
  match p with | O.Ret _ | O.Fail -> ()
  | O.Choose _ x y | O.Flip x y -> weaken x l u; weaken y l u
  | O.Call req k -> FStar.Classical.forall_intro (fun v -> weaken (k v) l u)

let rec reduce (#q #q' #a #s:Type0) (#r:q -> Type0) (#r':q' -> Type0) (p:O.code q r a)
  (impl:(x:q -> s -> O.code q' r' (E.result (r x & s)))) (state:s) (l:q -> bool) (u:q' -> bool) :
  Lemma (requires A.uses p l /\ (forall x st. l x ==> A.uses (impl x st) u))
    (ensures A.uses (X.reduce p impl state) u) (decreases p) =
  match p with | O.Ret _ | O.Fail -> ()
  | O.Choose _ x y | O.Flip x y -> reduce x impl state l u; reduce y impl state l u
  | O.Call req k ->
    let next (z:E.result (r req & s)) : O.code q' r' (E.result (a & s)) =
      match z with | E.Win -> O.Ret E.Win | E.Normal (v,st) -> X.reduce (k v) impl st in
    let one (z:E.result (r req & s)) : Lemma (A.uses (next z) u) =
      match z with | E.Win -> () | E.Normal (v,st) -> reduce (k v) impl st l u in
    FStar.Classical.forall_intro one;
    A.bind (impl req state) next u;
    assert (X.reduce (O.Call req k) impl state == O.bind (impl req state) (fun z ->
      match z with | E.Win -> O.Ret E.Win | E.Normal (v,st) -> X.reduce (k v) impl st)) by (FStar.Tactics.trefl ())

let access (allowed:H.output_handle -> bool) (req:F.simulator_request) : bool =
  match req with | F.Sample h | F.Supply h _ -> allowed h | F.Binder _ -> true
let permits (allowed:H.output_handle -> bool) (q:Core.request) : bool =
  match Sim.source q with | None -> true | Some h -> allowed h

let backend (pr:TLS.Crypto.primitives) (limit:nat) (allowed:H.output_handle -> bool)
  (original:Core.request{permits allowed original}) (req:B.request) (st:B.state) :
  Lemma (A.uses (Sim.backend pr limit original req st) (access allowed)) =
  let local () = A.sample #F.simulator_request #_ #F.simulator_response
    (B.step pr (TLS.EndpointPolicies.endpoint limit) req st) (access allowed) in
  match req with
  | B.Set n at h honest key ->
    Set.program_normalized pr limit original n at h honest key st;
    if not (Dep.is_output n) then local () else
    (match Sim.source original with | None -> () | Some src -> if honest then () else ())
  | B.Get n _ | B.QueryLog n _ | B.Unique n _ _ _ -> if not (Dep.is_output n) then local ()
  | B.Eval _ | B.ReadExponent _ | B.WriteExponent _ _ -> local ()

let canonical (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (allowed:H.output_handle -> bool)
  (original:Core.request{permits allowed original}) (q:Core.request) (st:B.state) :
  Lemma (A.uses (Sim.canonical pr dh limit original q st) (access allowed)) =
  let p = Core.implementation dh true limit q in
  A.unrestricted p;
  FStar.Classical.forall_intro_2 (backend pr limit allowed original);
  reduce p (Sim.backend pr limit original) st (fun _ -> true) (access allowed)

let mapped (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (allowed:H.output_handle -> bool)
  (q:Core.request{permits allowed q}) (st:Sim.state) :
  Lemma (A.uses (Sim.mapped pr dh l limit q st) (access allowed)) =
  match q with | Core.GetOutput h -> (match (fst st) h with | None | Some _ -> ())
  | _ ->
    let p = TLS.Mapping.implementation l q (fst st) in
    A.unrestricted p; FStar.Classical.forall_intro_2 (canonical pr dh limit allowed q);
    let impl = Sim.canonical pr dh limit q in
    reduce p impl (snd st) (fun _ -> true) (access allowed);
    A.bind (X.reduce p impl (snd st)) (fun result -> O.Ret (X.merge result)) (access allowed)

let checked (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (parse:Check.transcript)
  (allowed:H.output_handle -> bool) (q:Core.request{not (Core.GetOutput? q) /\ permits allowed q}) (st:Sim.state) :
  Lemma (A.uses (Sim.simulate pr dh l limit parse q st) (access allowed)) =
  let ok = permits allowed in
  (match q with | Core.Expand n parent resuming args ->
    let p = Check.check parse n parent resuming args in
    Front.check_access parse n parent resuming args;
    let one (x:Core.request) : Lemma (Front.allowed x ==> ok x) = match x with | Core.GetOutput _ | _ -> () in
    FStar.Classical.forall_intro one; weaken p Front.allowed ok;
    A.invoke #Core.request #Core.response q ok; A.bind p (fun _ -> O.invoke q) ok
   | _ -> A.invoke #Core.request #Core.response q ok);
  introduce forall req s. ok req ==> A.uses (Sim.mapped pr dh l limit req s) (access allowed)
    with introduce _ ==> _ with (mapped pr dh l limit allowed req s);
  reduce (Check.front parse q) (Sim.mapped pr dh l limit) st ok (access allowed)

let output (allowed:H.output_handle -> bool) (q:F.request) = match q with
  | F.Fresh h | F.Chosen h _ -> allowed h | F.Read _ -> true

private let rec linked (#a:Type0) (p:O.code F.simulator_request F.simulator_response a) (allowed:H.output_handle -> bool) :
  Lemma (requires A.uses p (access allowed))
    (ensures A.uses (O.link p F.simulator_interface) (output allowed)) (decreases p) =
  match p with | O.Fail | O.Ret _ -> ()
  | O.Flip x y | O.Choose _ x y -> linked x allowed; linked y allowed
  | O.Call req k ->
    let ok = output allowed in
    (match req with | F.Sample h -> A.invoke #F.request #F.response (F.Fresh h) ok
     | F.Supply h v -> A.invoke #F.request #F.response (F.Chosen h v) ok
     | F.Binder h -> A.invoke #F.request #F.response (F.Read h) ok);
    FStar.Classical.forall_intro (fun v -> linked (k v) allowed);
    A.bind (F.simulator_interface req) (fun v -> O.link (k v) F.simulator_interface) ok

let implementation (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (parse:Check.transcript)
  (allowed:H.output_handle -> bool) (q:Core.request{permits allowed q}) (st:Sim.state) :
  Lemma (A.uses (F.implementation (Sim.simulate pr dh l limit parse) q st) (output allowed)) =
  match q with | Core.GetOutput _ -> () | _ ->
    checked pr dh l limit parse allowed q st;
    linked (Sim.simulate pr dh l limit parse q st) allowed

let program (#a:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (parse:Check.transcript)
  (allowed:H.output_handle -> bool) (p:O.code Core.request Core.response a) (st:Sim.state) :
  Lemma (requires A.uses p (permits allowed))
    (ensures A.uses (X.reduce p (F.implementation (Sim.simulate pr dh l limit parse)) st) (output allowed)) =
  let impl = F.implementation (Sim.simulate pr dh l limit parse) in
  introduce forall req s. permits allowed req ==> A.uses (impl req s) (output allowed)
    with introduce _ ==> _ with (implementation pr dh l limit parse allowed req s);
  reduce p impl st (permits allowed) (output allowed)
