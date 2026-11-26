module Atlas.KeySchedule.ActiveAppMasterPrefix

open TLS.Types
module P = Atlas.KeySchedule.Plan
module N = Atlas.KeySchedule.NoPSKExecution
module V = Atlas.KeySchedule.ActivePairPrivatePrefix
module St = Atlas.KeySchedule.ActivePairPrivateStages
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module Prefix = Atlas.KeySchedule.ActivePairSimulatorPrefix
module Iss = Atlas.KeySchedule.ActivePairSimulatorIssuance
module T = Atlas.KeySchedule.ActivePairSimulatorExpand
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Ho = SSProve.Hoare
module X = SSProve.Context
module Sim = TLS.OutputSimulator
module F = TLS.OutputFunctionality
module H = TLS.Handles
module M = TLS.Mapping
module B = TLS.Components
module K = TLS.Store
module L = FStar.List.Tot
module Row = Atlas.KeySchedule.ActivePairPrivatePlan
module MP = Atlas.KeySchedule.ActivePairPrivateMappedPlan

let master (r:N.nodes) (t:Sim.state) =
  let h = P.address r.master in MP.self (fst t) h /\ Row.tag (snd t) h true

let both (r:N.nodes) (_:unit) (t:Sim.state) = V.honest r () t /\ master r t

private let exact_self (m:M.table) (h:H.handle{MP.self m h}) : Lemma (m h == Some h) = ()

let master_mapping (r:N.nodes) (t:Sim.state{master r t}) :
  Lemma (fst t (P.address r.master) == Some (P.address r.master)) =
  assert (MP.self (fst t) (P.address r.master));
  exact_self (fst t) (P.address r.master)

let handshake_mapping (r:N.nodes) (t:Sim.state{both r () t}) :
  Lemma (fst t (P.address r.handshake) == Some (P.address r.handshake)) =
  assert (MP.self (fst t) (P.address r.handshake));
  exact_self (fst t) (P.address r.handshake)

let private_prefix (pr:TLS.Crypto.primitives) (dh:TLS.Core.dh) (limit:nat) (parse:TLS.Check.transcript)
  (x y:nat) (shared:SSProve.Word.word 256) (hello fin:bytes) (r:N.nodes{N.layout x y hello fin r})
  (s:B.state{N.initial s x y shared}) :
  Lemma (let p = P.program (Prefix.first r) in let h = H.dh_handle x y in let st = M.put M.initial h h,s in
    let d = E.run p (Cmd.local pr dh 0 limit) st in
    X.reduce p (F.implementation (Sim.simulate pr dh 0 limit parse)) st == O.sample d /\
    D.supported d (Ho.outcome (both r))) =
  let h = H.dh_handle x y in let t:Sim.state = M.put M.initial h h,s in
  let p = P.program (Prefix.first r) in let step = Cmd.local pr dh 0 limit in
  let js = [St.Early;St.EarlySalt;St.Handshake;St.HandshakeSalt;St.Master] in
  assert_norm (St.ordered 0 [St.Early;St.EarlySalt;St.Handshake;St.HandshakeSalt;St.Master]);
  assert_norm (L.map (St.node r) [St.Early;St.EarlySalt;St.Handshake;St.HandshakeSalt;St.Master] == Prefix.first r);
  V.checked pr dh 0 limit parse x y shared hello fin r s;
  St.initial x y shared r s; V.start x y r; V.chain pr dh 0 limit x y shared hello fin r s 0 js t;
  Ho.sound p step (fun _ u -> V.valid x y r s 5 u) t;
  let each (v:E.result (unit & Sim.state){Ho.outcome (fun _ u -> V.valid x y r s 5 u) v}) :
    Lemma (Ho.outcome (both r) v) =
    match v with | E.Win -> () | E.Normal (_,u) ->
      assert (St.row r (snd u) 5 St.Handshake /\ St.row r (snd u) 5 St.Master);
      assert (Atlas.KeySchedule.ActivePairPrivateMappedPlan.self (fst u) (P.address (St.node r St.Handshake)) /\
        Atlas.KeySchedule.ActivePairPrivateMappedPlan.self (fst u) (P.address (St.node r St.Master)));
      assert (Atlas.KeySchedule.ActivePairPrivatePlan.tag (snd u) (P.address r.master) true);
      assert (master r u);
      assert (V.honest r () u) in
  FStar.Classical.forall_intro each;
  D.supported_mono (E.run p step t) (Ho.outcome (fun _ u -> V.valid x y r s 5 u)) (Ho.outcome (both r))

let retained (pr:TLS.Crypto.primitives) (limit:nat) (args:bytes) (r:N.nodes) (m:M.table) (s:B.state)
  (key:TLS.Secrets.secret) (c:H.output_handle{H.name_of c == CHT}) (h:H.output_handle{H.name_of h == SHT})
  (cd:H.handle{H.name_of cd == CHT}) (hd:H.handle{H.name_of hd == SHT}) (cl sl:bytes) (sc sh:B.state) :
  Lemma (requires master r (m,s) /\ T.evaluated pr limit SHA256 args cl key s == Some sc /\
      T.evaluated pr limit SHA256 args sl key sc == Some sh)
    (ensures master r (M.put (M.put m c cd) h hd,sh)) =
  T.evaluated_frame pr limit SHA256 args cl key s sc; T.evaluated_frame pr limit SHA256 args sl key sc sh;
  M.lookup_frame m c cd (P.address r.master);
  M.lookup_frame (M.put m c cd) h hd (P.address r.master)

let result (r:N.nodes) (v:E.result (unit & Sim.state)) (_:F.state) =
  match v with | E.Win -> True | E.Normal (_,t) -> master r t

private let next (#a:Type0) (p:Iss.output a) (_:unit) = p
private let fresh (#a:Type0) (h:H.output_handle) (p:Iss.output a) (post:a -> F.state -> prop) :
  Lemma (requires forall u. Ho.wp p F.step post u)
    (ensures forall u. Ho.wp (Iss.fresh h p) F.step post u) =
  let one (u:F.state) : Lemma (Ho.wp (Iss.fresh h p) F.step post u) =
    let each (v:E.result (unit & F.state)) :
      Lemma (Ho.outcome (fun x z -> Ho.wp (next p x) F.step post z) v) =
      match v with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro each;
    D.supported_all (F.step (F.Fresh h) u) (Ho.outcome (fun x z -> Ho.wp (next p x) F.step post z));
    assert (Iss.fresh h p == O.Call #F.request #F.response (F.Fresh h) (next p)) by (FStar.Tactics.trefl ());
    Ho.wp_call (F.Fresh h) (next p) F.step post u in
  FStar.Classical.forall_intro one

private let done_ (_:unit) : Iss.code unit = O.Ret ()

let handshake_outputs (pr:TLS.Crypto.primitives) (dh:TLS.Core.dh) (parse:TLS.Check.transcript) (limit:nat)
  (x y:nat) (args fin:bytes) (r:N.nodes{N.layout x y args fin r})
  (canon:H.handle{H.name_of canon == HS /\ H.algorithm canon == Some SHA256 /\ H.level canon <= limit})
  (m:M.table) (s:B.state) (v:TLS.Secrets.secret) (db:F.state) :
  Lemma (requires N.compatible parse x y args args /\ master r (m,s) /\
      m (P.address r.handshake) == Some canon /\ (s.stores HS).keys canon == Some {K.value=v;honest=true})
    (ensures (let code = X.reduce (P.program (Prefix.last r)) (F.implementation (Sim.simulate pr dh 0 limit parse)) (m,s) in
      D.supported (E.run code F.step db) (Ho.outcome (result r)))) =
  Iss.plan pr dh parse limit x y args fin r canon m s v done_;
  let p = P.address r.handshake in let c = Iss.address CHT args p canon in let h = Iss.address SHT args p canon in
  let sim = Sim.simulate pr dh 0 limit parse in let impl = F.implementation sim in
  let ops = [r.client_handshake;r.server_handshake] in
  assert (O.bind (P.program [P.ExpandNode CHT p args;P.ExpandNode SHT p args]) done_ ==
    P.program [P.ExpandNode CHT p args;P.ExpandNode SHT p args]) by (FStar.Tactics.trefl ());
  let code = X.reduce (P.program ops) impl (m,s) in
  assert (ops == [P.ExpandNode CHT p args;P.ExpandNode SHT p args]);
  assert (c.src == P.address r.client_handshake /\ h.src == P.address r.server_handshake);
  assert (code == X.reduce (O.bind (P.program (Prefix.last r)) done_) impl (m,s));
  (match T.evaluated pr limit SHA256 args c.label v s with | None -> assert (code == O.Fail) | Some sc ->
    match T.evaluated pr limit SHA256 args h.label v sc with | None ->
      assert (code == Iss.fresh c.src O.Fail);
      fresh c.src O.Fail (result r); assert (Ho.wp code F.step (result r) db)
    | Some sh ->
      let u:Sim.state = M.put (M.put m c.src c.dst) h.src h.dst,sh in
      retained pr limit args r m s v c.src h.src c.dst h.dst c.label h.label sc sh;
      let rest = X.reduce (done_ ()) impl u in
      assert (X.reduce (O.Ret #TLS.Core.request #TLS.Core.response ()) impl u ==
        O.Ret #F.request #F.response (E.Normal ((),u))) by (FStar.Tactics.trefl ());
      assert (code == Iss.fresh c.src (Iss.fresh h.src rest));
      fresh h.src rest (result r); fresh c.src (Iss.fresh h.src rest) (result r);
      assert (Ho.wp code F.step (result r) db));
  Ho.sound code F.step (result r) db
