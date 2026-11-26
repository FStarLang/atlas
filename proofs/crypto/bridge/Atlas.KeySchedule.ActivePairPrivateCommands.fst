module Atlas.KeySchedule.ActivePairPrivateCommands

open TLS.Types
module R = Atlas.KeySchedule.ActivePairPrivateReduction
module M = Atlas.KeySchedule.ActivePairPrivateMap
module B = TLS.Components
module Core = TLS.Core
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module Map = TLS.Mapping
module Check = TLS.Check
module Access = SSProve.Access
module Priv = TLS.OutputPrivateSimulation
module PA = TLS.PrimitiveAccess
module H = TLS.Handles
module Dep = TLS.Dependencies
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module X = SSProve.Context

#set-options "--z3rlimit 10"

let internal (q:Core.request) : bool = match q with
  | Core.Generate _ | Core.Combine _ _ -> true
  | Core.Extract n _ _ | Core.Expand n _ _ _ -> not (Dep.is_output n)
  | _ -> false

let private_core (dh:Core.dh) (limit:nat) (q:Core.request{internal q}) :
  Lemma (Access.uses (Core.implementation dh true limit q) Priv.allowed) =
  match q with
  | Core.Generate group -> PA.generate_access_generic Priv.allowed dh group
  | Core.Combine x y -> PA.combine_access_generic Priv.allowed dh x y
  | Core.Extract n left right ->
    let h = H.Extract n left right in
    if H.valid h && H.level h <= limit then (match H.algorithm h with | None -> () | Some a ->
      TLS.CoreWrites.parents_private h; PA.extract_body_access_generic Priv.allowed true n a h left right)
  | Core.Expand n parent resuming args ->
    (match Core.label n resuming with | None -> () | Some label ->
      let h = H.Expand n label parent args in
      if H.valid h && H.level h <= limit then match H.algorithm h with | None -> () | Some a ->
        TLS.CoreWrites.parents_private h; PA.expand_body_access_generic Priv.allowed n a h parent label args)

private let private_map (l:nat) (q:Core.request{internal q}) (m:Map.table) :
  Lemma (Access.uses (Map.implementation l q m) internal) =
  match q with
  | Core.Generate g -> TLS.MappingNormal.generate l m g
  | Core.Combine x y ->
    TLS.MappingNormal.combine l m x y;
    (match m (H.dh_handle x y) with | None | Some _ -> ())
  | Core.Extract n left right ->
    let h = H.Extract n left right in
    if H.valid h && H.level h <= l then
      (match m left,m right with | Some lc,Some rc -> TLS.MappingNormal.extract l m n left right lc rc | _ -> ())
  | Core.Expand n parent resuming args ->
    (match Core.label n resuming with | None -> () | Some label ->
      let h = H.Expand n label parent args in
      if H.valid h && H.level h <= l then
        match m parent with | None -> () | Some canon -> TLS.MappingNormal.expand l m n parent resuming args label canon)

let core (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) : E.handler Core.request Core.response B.state =
  fun q s -> E.run (Core.implementation dh true limit q) (B.step pr (TLS.EndpointPolicies.endpoint limit)) s

let wrap (#a:Type0) (p:O.code F.simulator_request F.simulator_response (E.result (E.result (a & Map.table) & B.state))) :
  O.code F.simulator_request F.simulator_response (E.result (a & Sim.state)) =
  O.bind p (fun z -> O.Ret (X.merge z))

let flattened (#a:Type0) (d:D.dist (E.result (E.result (a & Map.table) & B.state))) :
  D.dist (E.result (a & Sim.state)) = D.map X.merge d

let local (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) : E.handler Core.request Core.response Sim.state =
  fun q st -> flattened (E.run (Map.implementation l q (fst st)) (core pr dh limit) (snd st))

private let rec wrapped (#a:Type0) (d:D.dist (E.result (E.result (a & Map.table) & B.state))) :
  Lemma (wrap (O.sample d) == O.sample (flattened d)) (decreases d) =
  match d with | D.Return _ | D.Abort -> () | D.Choice l r | D.Weighted _ l r -> wrapped l; wrapped r

let normal (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (q:Core.request) (st:Sim.state) =
  wrap (X.reduce (Map.implementation l q (fst st)) (Sim.canonical pr dh limit q) (snd st))

private let shape (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (q:Core.request{internal q}) (st:Sim.state) :
  Lemma (Sim.mapped pr dh l limit q st == normal pr dh l limit q st) =
  let m,s = st in match q with
  | Core.Generate g -> assert (Sim.mapped pr dh l limit (Core.Generate g) (m,s) == normal pr dh l limit (Core.Generate g) (m,s)) by (FStar.Tactics.trefl ())
  | Core.Combine x y -> assert (Sim.mapped pr dh l limit (Core.Combine x y) (m,s) == normal pr dh l limit (Core.Combine x y) (m,s)) by (FStar.Tactics.trefl ())
  | Core.Extract n x y -> assert (Sim.mapped pr dh l limit (Core.Extract n x y) (m,s) == normal pr dh l limit (Core.Extract n x y) (m,s)) by (FStar.Tactics.trefl ())
  | Core.Expand n x b t -> assert (Sim.mapped pr dh l limit (Core.Expand n x b t) (m,s) == normal pr dh l limit (Core.Expand n x b t) (m,s)) by (FStar.Tactics.trefl ())

let mapped (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (q:Core.request{internal q}) (st:Sim.state) :
  Lemma (Sim.mapped pr dh l limit q st == O.sample (local pr dh l limit q st)) =
  let law (req:Core.request{internal req}) (s:B.state) :
    Lemma (Sim.canonical pr dh limit q req s == O.sample (core pr dh limit req s)) =
    private_core dh limit req; R.canonical pr dh limit req q s in
  let m,s = st in let p = Map.implementation l q m in
  private_map l q m; R.sampled p (Sim.canonical pr dh limit q) (core pr dh limit) internal law s;
  shape pr dh l limit q st;
  calc (==) {
    Sim.mapped pr dh l limit q st;
    == {} normal pr dh l limit q st;
    == {} wrap (X.reduce p (Sim.canonical pr dh limit q) s);
    == {} wrap (O.sample (E.run p (core pr dh limit) s));
    == {wrapped #(Core.response q) (E.run p (core pr dh limit) s)}
      O.sample (flattened (E.run p (core pr dh limit) s));
    == {} O.sample (local pr dh l limit q st);
  }

private let pass (#a:Type0) (z:E.result (a & Sim.state)) :
  O.code F.simulator_request F.simulator_response (E.result (a & Sim.state)) =
  match z with | E.Win -> O.Ret E.Win | E.Normal (v,t) -> O.Ret (E.Normal (v,t))

private let rec forward (#a:Type0) (d:D.dist (E.result (a & Sim.state))) :
  Lemma (O.link (O.bind (O.sample d) pass) F.simulator_interface == O.sample d) (decreases d) =
  match d with | D.Abort | D.Return E.Win | D.Return (E.Normal _) -> ()
  | D.Choice l r | D.Weighted _ l r -> forward l; forward r

let plain (q:Core.request) : bool =
  internal q && (match q with | Core.Expand n _ _ _ -> n = ESALT || n = HSALT | _ -> true)

let front (parse:Check.transcript) (q:Core.request{plain q}) :
  Lemma (Check.front parse q == O.invoke q) =
  match q with | Core.Generate _ | Core.Combine _ _ | Core.Extract _ _ _ -> ()
  | Core.Expand n p b t ->
    assert (Check.check parse n p b t == O.Ret ());
    assert (Check.front parse (Core.Expand n p b t) ==
      O.bind (Check.check parse n p b t) (fun _ -> O.invoke (Core.Expand n p b t))) by (FStar.Tactics.trefl ())

private let iface (sim:F.simulator Sim.state) (q:Core.request{not (Core.GetOutput? q)}) (st:Sim.state) :
  Lemma (F.implementation sim q st == O.link (sim q st) F.simulator_interface) =
  match q with | Core.Register _ _ _ _ | Core.Generate _ | Core.Combine _ _ | Core.Extract _ _ _ | Core.Expand _ _ _ _ -> ()

let checked (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (parse:Check.transcript)
  (q:Core.request{plain q}) (st:Sim.state) :
  Lemma (F.implementation (Sim.simulate pr dh l limit parse) q st == O.sample (local pr dh l limit q st)) =
  front parse q; mapped pr dh l limit q st;
  let impl = Sim.mapped pr dh l limit in
  assert (X.reduce (O.invoke q) impl st == O.bind (impl q st) (pass #(Core.response q))) by (FStar.Tactics.trefl ());
  iface (Sim.simulate pr dh l limit parse) q st;
  forward (local pr dh l limit q st)

let prefix (#a:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (parse:Check.transcript)
  (p:O.code Core.request Core.response a) (st:Sim.state) :
  Lemma (requires Access.uses p plain)
    (ensures X.reduce p (F.implementation (Sim.simulate pr dh l limit parse)) st ==
      O.sample (E.run p (local pr dh l limit) st)) =
  R.sampled p (F.implementation (Sim.simulate pr dh l limit parse)) (local pr dh l limit)
    plain (fun q t -> checked pr dh l limit parse q t) st
