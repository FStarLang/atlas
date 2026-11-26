module Atlas.KeySchedule.ActivePairPrivateMap

module R = Atlas.KeySchedule.ActivePairPrivateReduction
module S = Atlas.KeySchedule.ActivePairPrivateSetup
module Extract = Atlas.KeySchedule.ActivePairPrivateExtract
module Core = TLS.Core
module Sim = TLS.OutputSimulator
module Map = TLS.Mapping
module B = TLS.Components
module K = TLS.Store
module H = TLS.Handles
module F = TLS.OutputFunctionality
module O = SSProve.Oracle
module E = SSProve.Stopped
module X = SSProve.Context
module D = SSProve.Distribution
module Ho = SSProve.Hoare

#set-options "--z3rlimit 10"

let rec sample_bind (#q #a #b:Type0) (#r:q -> Type0) (d:D.dist a) (k:a -> O.code q r b)
  (j:a -> D.dist b) :
  Lemma (requires D.supported d (fun v -> k v == O.sample (j v)))
    (ensures O.bind (O.sample d) k == O.sample (D.bind d j)) (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Choice l r | D.Weighted _ l r -> sample_bind l k j; sample_bind r k j

let rec sample_map (#q #a #b:Type0) (#r:q -> Type0) (d:D.dist a) (f:a -> b) :
  Lemma (O.bind (O.sample #q #r d) (fun x -> O.Ret (f x)) == O.sample (D.map f d)) (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Choice l t | D.Weighted _ l t -> sample_map #q #a #b #r l f; sample_map #q #a #b #r t f

let renamed (src dst:H.handle{H.name_of dst == H.name_of src}) (m:Map.table)
  (z:E.result (H.handle & B.state)) : E.result (H.handle & Sim.state) =
  match z with | E.Win -> E.Win | E.Normal (_,s) -> E.Normal (src,(Map.put m src dst,s))

let inner (src dst:H.handle{H.name_of dst == H.name_of src}) (m:Map.table)
  (z:E.result (H.handle & B.state)) : E.result (E.result (H.handle & Map.table) & B.state) =
  match z with | E.Win -> E.Win | E.Normal (_,s) -> E.Normal (E.Normal (src,Map.put m src dst),s)

let pack (z:E.result (E.result (H.handle & Map.table) & B.state)) :
  O.code F.simulator_request F.simulator_response (E.result (H.handle & Sim.state)) = O.Ret (X.merge z)

private let rec packed (src dst:H.handle{H.name_of dst == H.name_of src}) (m:Map.table)
  (d:D.dist (E.result (H.handle & B.state))) :
  Lemma (O.bind (O.sample (D.map (inner src dst m) d)) pack == O.sample (D.map (renamed src dst m) d)) (decreases d) =
  match d with | D.Abort | D.Return E.Win | D.Return (E.Normal _) -> ()
  | D.Choice l r | D.Weighted _ l r -> packed src dst m l; packed src dst m r

type handler = q:Core.request -> B.state -> O.code F.simulator_request F.simulator_response (E.result (Core.response q & B.state))
let after (impl:handler) (m:Map.table) (src:H.handle) (z:E.result (H.handle & B.state)) :
  O.code F.simulator_request F.simulator_response (E.result (E.result (H.handle & Map.table) & B.state)) =
  match z with | E.Win -> O.Ret E.Win | E.Normal (v,st) -> X.reduce (Map.remember m src v) impl st

private let rec map_after (impl:handler) (src dst:H.handle{H.name_of dst == H.name_of src}) (m:Map.table)
  (d:D.dist (E.result (H.handle & B.state))) :
  Lemma (requires D.supported d (Ho.outcome (fun v _ -> v == dst)))
    (ensures O.bind (O.sample d) (after impl m src) == O.sample (D.map (inner src dst m) d)) (decreases d) =
  match d with | D.Abort | D.Return E.Win -> () | D.Return (E.Normal (v,s)) ->
    Map.remember_returns_original m src v
  | D.Choice l r | D.Weighted _ l r -> map_after impl src dst m l; map_after impl src dst m r

let mapped (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (oname:TLS.Types.name) (ol oright:H.handle)
  (n:TLS.Types.name) (left right:H.handle) (src dst:H.handle{H.name_of dst == H.name_of src})
  (m:Map.table) (s:B.state) (d:D.dist (E.result (H.handle & B.state))) :
  Lemma (requires Map.implementation l (Core.Extract oname ol oright) m == O.Call (Core.Extract n left right) (Map.remember m src) /\
      Sim.canonical pr dh limit (Core.Extract oname ol oright) (Core.Extract n left right) s == O.sample d /\ D.supported d (Ho.outcome (fun v _ -> v == dst)))
    (ensures Sim.mapped pr dh l limit (Core.Extract oname ol oright) (m,s) == O.sample (D.map (renamed src dst m) d)) =
  let orig = Core.Extract oname ol oright in
  let impl = Sim.canonical pr dh limit orig in
  assert (X.reduce (O.Call (Core.Extract n left right) (Map.remember m src)) impl s ==
    O.bind (impl (Core.Extract n left right) s) (after impl m src)) by (FStar.Tactics.trefl ());
  calc (==) {
    X.reduce (Map.implementation l (Core.Extract oname ol oright) m) impl s;
    == {} X.reduce (O.Call (Core.Extract n left right) (Map.remember m src)) impl s;
    == {} O.bind (impl (Core.Extract n left right) s) (after impl m src);
    == {} O.bind (O.sample d) (after impl m src);
    == {map_after impl src dst m d} O.sample (D.map (inner src dst m) d);
  };
  assert (Sim.mapped pr dh l limit (Core.Extract oname ol oright) (m,s) ==
    O.bind (X.reduce (Map.implementation l (Core.Extract oname ol oright) m)
      (Sim.canonical pr dh limit (Core.Extract oname ol oright)) s) pack) by (FStar.Tactics.trefl ());
  calc (==) {
    Sim.mapped pr dh l limit (Core.Extract oname ol oright) (m,s);
    == {} O.bind (X.reduce (Map.implementation l (Core.Extract oname ol oright) m) impl s) pack;
    == {} O.bind (O.sample (D.map (inner src dst m) d)) pack;
    == {packed src dst m d} O.sample (D.map (renamed src dst m) d);
  }

private let pass (z:E.result (H.handle & Sim.state)) : O.code F.simulator_request F.simulator_response
  (E.result (H.handle & Sim.state)) = match z with | E.Win -> O.Ret E.Win | E.Normal (v,t) -> O.Ret (E.Normal (v,t))

private let rec linked (d:D.dist (E.result (H.handle & Sim.state))) :
  Lemma (O.link (O.bind (O.sample d) pass) F.simulator_interface == O.sample d) (decreases d) =
  match d with | D.Abort | D.Return E.Win | D.Return (E.Normal _) -> ()
  | D.Choice l r | D.Weighted _ l r -> linked l; linked r

let checked (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (l limit:nat)
  (n:TLS.Types.name) (left right:H.handle) (st:Sim.state) (d:D.dist (E.result (H.handle & Sim.state))) :
  Lemma (requires Sim.mapped pr dh l limit (Core.Extract n left right) st == O.sample d)
    (ensures F.implementation (Sim.simulate pr dh l limit parse) (Core.Extract n left right) st == O.sample d) =
  assert (F.implementation (Sim.simulate pr dh l limit parse) (Core.Extract n left right) st ==
    O.link (O.bind (Sim.mapped pr dh l limit (Core.Extract n left right) st) pass) F.simulator_interface)
    by (FStar.Tactics.trefl ());
  linked d

let handshake (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (l limit:nat)
  (left right:H.handle) (lc rc:H.handle)
  (src:H.handle{src == H.Extract TLS.Types.HS left right /\ H.level src <= l})
  (dst:H.handle{dst == H.Extract TLS.Types.HS lc rc /\ H.level dst <= limit /\ H.algorithm dst == Some TLS.Types.SHA256})
  (m:Map.table{m left == Some lc /\ m right == Some rc})
  (s:B.state{s.stores TLS.Types.HS == K.empty TLS.Types.HS})
  (key:K.stored{key.honest /\ (s.stores (H.name_of rc)).keys rc == Some key}) :
  Lemma (let d = Extract.draws pr dh limit lc rc s in
    let ds = D.map (renamed src dst m) d in
    F.implementation (Sim.simulate pr dh l limit parse) (Core.Extract TLS.Types.HS left right) (m,s) == O.sample ds /\
    D.supported ds (Ho.outcome (fun v (st:Sim.state) -> v == src /\ (fst st) src == Some dst /\
      S.saved s TLS.Types.HS dst true dst (snd st)))) =
  let n = TLS.Types.HS in let q = Core.Extract n left right in
  let d = Extract.draws pr dh limit lc rc s in
  Extract.canonical pr dh limit q lc rc dst s key;
  TLS.MappingNormal.extract l m n left right lc rc;
  assert (O.Call #Core.request #Core.response #(E.result (H.handle & Map.table)) (Core.Extract n lc rc)
    (fun v -> Map.remember m (H.Extract n left right) v) ==
    O.Call (Core.Extract n lc rc) (Map.remember m (H.Extract n left right))) by (FStar.Tactics.trefl ());
  D.supported_mono d (Ho.outcome (S.saved s TLS.Types.HS dst true)) (Ho.outcome (fun v _ -> v == dst));
  mapped pr dh l limit n left right n lc rc src dst m s d;
  checked pr dh parse l limit n left right (m,s) (D.map (renamed src dst m) d);
  let post = Ho.outcome (fun (v:H.handle) (st:Sim.state) -> v == src /\ (fst st) src == Some dst /\ S.saved s TLS.Types.HS dst true dst (snd st)) in
  Map.lookup_put m src dst;
  let each (z:E.result (H.handle & B.state){Ho.outcome (S.saved s TLS.Types.HS dst true) z}) :
    Lemma (post (renamed src dst m z)) = match z with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro each;
  D.supported_mono d (Ho.outcome (S.saved s TLS.Types.HS dst true)) (fun z -> post (renamed src dst m z));
  D.supported_map d (renamed src dst m) post
