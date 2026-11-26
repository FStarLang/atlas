module Atlas.KeySchedule.ActivePairPrivateDH

open TLS.Types
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module DHX = Atlas.KeySchedule.DHExecution
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module N = Atlas.KeySchedule.NoPSKExecution
module EP = TLS.EndpointPolicies
module MD = TLS.MappingDH
module J = TLS.MappingCorrespondence
module Log = TLS.Log
module Map = TLS.Mapping
module B = TLS.Components
module K = TLS.Store
module Core = TLS.Core
module H = TLS.Handles
module C = TLS.Crypto
module E = SSProve.Stopped
module D = SSProve.Distribution
module O = SSProve.Oracle
module L = FStar.List.Tot
type seed = TLS13.Crypto.Spec.x25519_private

#set-options "--z3rlimit 10"

private let install (pr:C.primitives) (limit:nat) (s:B.state) (h:Log.named_handle DH)
  (v:TLS.Secrets.secret) :
  Lemma (requires Log.query h (s.stores DH).log == None)
    (ensures (let t = s.stores DH in let row:Log.entry DH = {source=h;target=h;value=v;honest=true} in
      B.step pr (EP.endpoint limit) (B.Set DH None h true {K.algorithm=None;value=v}) s ==
      D.Return (E.Normal (h,B.replace s DH (K.install t h h true v (Log.put row t.log)))))) =
  let policy = EP.endpoint limit in let t = s.stores DH in let m = policy.mapping DH in
  let row:Log.entry DH = {source=h;target=h;value=v;honest=true} in
  MD.dh_root h; MD.z_allows (H.level h) true v t.log.entries;
  Log.mapping_witness m (H.level h) true v (L.mem v t.log.mapped) t.log.entries;
  assert (Log.find_mapping m (H.level h) true v (L.mem v t.log.mapped) t.log.entries == None);
  assert (Log.unq Log.Z m h true v t.log == Log.Logged h (Log.put row t.log));
  assert (not (policy.ideal DH 0) /\ policy.pattern DH == Log.Z);
  MD.fresh_set pr policy h true v s

let combine (pr:C.primitives) (limit:nat) (f:X.functions{X.realizes f}) (client server:seed) :
  Lemma (let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in
    let s = DHX.written f server (DHX.written f client B.initial) in let t = DHX.combined f client server in
    Cmd.core pr (DH.completion f) limit (Core.Combine x y) s == D.Return (E.Normal (H.dh_handle x y,t)) /\
    N.initial t x y (DH.shared f (DH.encode client) y)) =
  let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in let h = H.dh_handle x y in
  let s = DHX.written f server (DHX.written f client B.initial) in let v = DH.shared f (DH.encode client) y in
  DHX.combine_pair pr (EP.endpoint limit) f client server B.initial;
  J.initial_lookup h;
  install pr limit s h v;
  N.initialized pr f client server

let checked (pr:C.primitives) (l limit:nat) (parse:TLS.Check.transcript) (f:X.functions{X.realizes f})
  (client server:seed) :
  Lemma (let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in
    let h = H.dh_handle x y in let s = DHX.written f server (DHX.written f client B.initial) in
    let t = DHX.combined f client server in let m = Map.put Map.initial h h in
    TLS.OutputFunctionality.implementation (TLS.OutputSimulator.simulate pr (DH.completion f) l limit parse)
      (Core.Combine x y) (Map.initial,s) == O.Ret (E.Normal (h,(m,t))) /\
    m h == Some h /\ N.initial t x y (DH.shared f (DH.encode client) y)) =
  let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in let h = H.dh_handle x y in
  let dh = DH.completion f in let q = Core.Combine x y in let m = Map.initial in
  let s = DHX.written f server (DHX.written f client B.initial) in let t = DHX.combined f client server in
  combine pr limit f client server;
  let k = MD.continuation m h in
  assert (Map.implementation l (Core.Combine x y) m == O.Call #Core.request #Core.response #(E.result (H.handle & Map.table))
    (Core.Combine x y) (MD.continuation m (H.dh_handle x y)))
    by (FStar.Tactics.norm [delta_only [`%Map.implementation; `%MD.continuation; `%Core.response]; iota; zeta];
        FStar.Tactics.trefl ());
  E.call_normal #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response q k (Cmd.core pr dh limit) s t h;
  assert (m h == None);
  Map.remember_returns_original m h h; Map.lookup_put m h h;
  assert (k h == O.Ret (E.Normal (h,Map.put m h h)));
  assert (Cmd.local pr dh l limit q (m,s) == D.Return (E.Normal (h,(Map.put m h h,t))));
  Cmd.checked pr dh l limit parse (Core.Combine x y) (m,s);
  let ans:E.result (H.handle & TLS.OutputSimulator.state) = E.Normal (h,(Map.put m h h,t)) in
  calc (==) {
    TLS.OutputFunctionality.implementation (TLS.OutputSimulator.simulate pr dh l limit parse) (Core.Combine x y) (m,s);
    == {} O.sample (Cmd.local pr dh l limit (Core.Combine x y) (m,s));
    == {} O.sample (D.Return ans);
    == {} O.Ret ans;
  };
  Map.lookup_put Map.initial (H.dh_handle (DH.encode (f.public client)) (DH.encode (f.public server)))
    (H.dh_handle (DH.encode (f.public client)) (DH.encode (f.public server)))

private let rec observe (#a:Type0) (d:D.dist (E.result (E.result (a & Map.table) & B.state)))
  (test:E.result (a & TLS.OutputSimulator.state) -> Tot FStar.Real.real) :
  Lemma (ensures D.expect (Cmd.flattened d) test == D.expect d (fun z -> test (SSProve.Context.merge z))) (decreases d) =
  match d with | D.Abort | D.Return _ -> () | D.Choice l r | D.Weighted _ l r -> observe l test; observe r test

let generated (pr:C.primitives) (l limit:nat) (f:X.functions) (m:Map.table) (s:B.state)
  (test:E.result (nat & TLS.OutputSimulator.state) -> Tot FStar.Real.real) :
  Lemma (let g = Core.Generate DH.group_id in let dh = DH.completion f in
    D.expect (Cmd.local pr dh l limit g (m,s)) test ==
    D.expect (Atlas.KeySchedule.Entropy.sample 32) (fun a -> test (E.Normal (DH.encode (f.public a),(m,DHX.written f a s))))) =
  let g = Core.Generate DH.group_id in let dh = DH.completion f in let step = Cmd.core pr dh limit in
  let obs = fun (z:E.result (nat & B.state)) -> match z with | E.Win -> test (E.Win #(nat & (Map.table & B.state)))
    | E.Normal (v,t) -> test (E.Normal #(nat & (Map.table & B.state)) (v,(m,t))) in
  assert (Map.implementation l (Core.Generate DH.group_id) m == SSProve.Context.forward (Core.Generate DH.group_id) m)
    by (FStar.Tactics.trefl ());
  let d = E.run (Map.implementation l (Core.Generate DH.group_id) m) step s in
  assert (Cmd.local pr dh l limit (Core.Generate DH.group_id) (m,s) == Cmd.flattened d);
  observe #nat d test;
  SSProve.Context.forward_sound #Core.request #Map.table #B.state #Core.response (Core.Generate DH.group_id) m step s test;
  assert (D.expect d (fun z -> test (SSProve.Context.merge z)) == D.expect (step (Core.Generate DH.group_id) s) obs);
  assert (step (Core.Generate DH.group_id) s == E.run (Core.generate (DH.completion f) DH.group_id)
    (B.step pr (EP.endpoint limit)) s);
  DHX.generate pr (EP.endpoint limit) f s obs;
  D.expect_ext (Atlas.KeySchedule.Entropy.sample 32)
    (fun a -> obs (E.Normal (DH.encode (f.public a),DHX.written f a s)))
    (fun a -> test (E.Normal (DH.encode (f.public a),(m,DHX.written f a s))))
