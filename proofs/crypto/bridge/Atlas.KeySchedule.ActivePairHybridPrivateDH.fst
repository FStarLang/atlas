module Atlas.KeySchedule.ActivePairHybridPrivateDH

(* The hybrid twin of [ActivePairPrivateDH]: under the simulator's endpoint
   policy, Core Combine of the honest hybrid pair (the client's group-28
   address and the server's group-(30+client) response) on a clean base
   state installs the client's 64-byte secret as an honest DH root, and the
   simulator records the identity mapping at that handle.  Holds for the
   multi-group record [DH.record f f.kem pq] at either [pq]. *)

open TLS.Types
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module HDX = Atlas.KeySchedule.HybridDHExecution
module HK = Atlas.KeySchedule.ActivePairHybridHandshakeKeys
module NA = Atlas.KeySchedule.NoPSKExecutionAny
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module KX = TLS13.Crypto.Kex.Spec
module CS = TLS13.Crypto.Spec
module Share = Atlas.KeySchedule.HybridServerShare
module EP = TLS.EndpointPolicies
module MD = TLS.MappingDH
module J = TLS.MappingCorrespondence
module Log = TLS.Log
module Map = TLS.Mapping
module B = TLS.Components
module KS = TLS.Store
module Core = TLS.Core
module H = TLS.Handles
module C = TLS.Crypto
module E = SSProve.Stopped
module D = SSProve.Distribution
module O = SSProve.Oracle
module L = FStar.List.Tot

#set-options "--z3rlimit 10"

private let install (pr:C.primitives) (limit:nat) (s:B.state) (h:Log.named_handle DH)
  (v:TLS.Secrets.secret) :
  Lemma (requires Log.query h (s.stores DH).log == None)
    (ensures (let t = s.stores DH in let row:Log.entry DH = {source=h;target=h;value=v;honest=true} in
      B.step pr (EP.endpoint limit) (B.Set DH None h true {KS.algorithm=None;value=v}) s ==
      D.Return (E.Normal (h,B.replace s DH (KS.install t h h true v (Log.put row t.log)))))) =
  let policy = EP.endpoint limit in let t = s.stores DH in let m = policy.mapping DH in
  let row:Log.entry DH = {source=h;target=h;value=v;honest=true} in
  MD.dh_root h; MD.z_allows (H.level h) true v t.log.entries;
  Log.mapping_witness m (H.level h) true v (L.mem v t.log.mapped) t.log.entries;
  assert (Log.find_mapping m (H.level h) true v (L.mem v t.log.mapped) t.log.entries == None);
  assert (Log.unq Log.Z m h true v t.log == Log.Logged h (Log.put row t.log));
  assert (not (policy.ideal DH 0) /\ policy.pattern DH == Log.Z);
  MD.fresh_set pr policy h true v s

(* The endpoint-policy Combine on the written pair yields the same state as
   the real-policy one ([HDX.pair_combined_at]). *)
let combine (pr:C.primitives) (limit:nat) (f:X.functions{X.realizes f}) (pq:bool) (s0:B.state)
  (csk:K.client_private) (ssk:K.server_private) (server:K.server_share) :
  Lemma (requires HDX.clean s0 /\ KX.kex_server_share CS.KexX25519MLKEM768 ssk (f.X.kem.K.client_public csk) == Some server)
    (ensures (let x = HDX.client_pub f csk in let y = HDX.response f csk server in
      let s = HDX.pair_written_at s0 f csk ssk server in let t = HDX.pair_combined_at s0 f csk ssk server in
      Cmd.core pr (DH.record f f.X.kem pq) limit (Core.Combine x y) s == D.Return (E.Normal (H.dh_handle x y,t)) /\
      NA.initial_any t x y (DH.client_secret f f.X.kem csk server))) =
  let x = HDX.client_pub f csk in let y = HDX.response f csk server in let h = H.dh_handle x y in
  let s = HDX.pair_written_at s0 f csk ssk server in let v = DH.client_secret f f.X.kem csk server in
  Share.honest_initiator f csk;
  Share.core_generate f pq ssk (f.X.kem.K.client_public csk);
  assert (s.B.exponents x == Some (DH.encode_bytes csk));
  assert (Some? (s.B.exponents y));
  HDX.combine_initiator pr (EP.endpoint limit) f pq csk ssk server s;
  J.initial_lookup h;
  assert ((s.stores DH) == B.initial.stores DH);
  install pr limit s h v;
  HDX.combine_initialized_at s0 pr f pq csk ssk server;
  HK.initialized pr f pq s0 csk ssk server

let own (x y:nat) : Lemma (let h = H.dh_handle x y in Map.put Map.initial h h h == Some h) =
  Map.lookup_put Map.initial (H.dh_handle x y) (H.dh_handle x y)

let checked (pr:C.primitives) (l limit:nat) (parse:TLS.Check.transcript) (f:X.functions{X.realizes f}) (pq:bool)
  (s0:B.state) (csk:K.client_private) (ssk:K.server_private) (server:K.server_share) :
  Lemma (requires HDX.clean s0 /\ KX.kex_server_share CS.KexX25519MLKEM768 ssk (f.X.kem.K.client_public csk) == Some server)
    (ensures (let x = HDX.client_pub f csk in let y = HDX.response f csk server in
      let h = H.dh_handle x y in let s = HDX.pair_written_at s0 f csk ssk server in
      let t = HDX.pair_combined_at s0 f csk ssk server in let m = Map.put Map.initial h h in
      TLS.OutputFunctionality.implementation (TLS.OutputSimulator.simulate pr (DH.record f f.X.kem pq) l limit parse)
        (Core.Combine x y) (Map.initial,s) == O.Ret (E.Normal (h,(m,t))) /\
      NA.initial_any t x y (DH.client_secret f f.X.kem csk server))) =
  let x = HDX.client_pub f csk in let y = HDX.response f csk server in let h = H.dh_handle x y in
  let dh = DH.record f f.X.kem pq in let q = Core.Combine x y in let m = Map.initial in
  let s = HDX.pair_written_at s0 f csk ssk server in let t = HDX.pair_combined_at s0 f csk ssk server in
  combine pr limit f pq s0 csk ssk server;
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
  }
