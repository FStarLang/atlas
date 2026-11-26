module Atlas.KeySchedule.ActivePairAdaptiveRoute

open FStar.Real
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module Bind = Atlas.KeySchedule.ActivePairAdaptiveBind
module Sel = Atlas.KeySchedule.ActivePairAdaptiveSelection
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module A = Atlas.KeySchedule.Adaptive
module N = Atlas.KeySchedule.NoPSKExecution
module P = Atlas.KeySchedule.Plan
module Pre = Atlas.KeySchedule.ActivePairSimulatorPrefix
module Private = Atlas.KeySchedule.ActivePairPrivatePrefix
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module PD = Atlas.KeySchedule.ActivePairPrivateDH
module DX = Atlas.KeySchedule.DHExecution
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module Sim = TLS.OutputSimulator
module F = TLS.OutputFunctionality
module Map = TLS.Mapping
module H = TLS.Handles
module Core = TLS.Core
module B = TLS.Components
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Ho = SSProve.Hoare
module X = SSProve.Context

#set-options "--z3rlimit 10"

let tail (r:N.nodes) (out:Hello.receipt) (k:HK.resume) (_:unit) : A.code =
  O.bind (P.program (Pre.last r)) (HK.read r out k)

private let literal (r:N.nodes) (out:Hello.receipt) (k:HK.resume) :
  Lemma (requires P.ExtractNode? r.early /\ P.ExpandNode? r.early_salt /\ P.ExtractNode? r.handshake /\
    P.ExpandNode? r.handshake_salt /\ P.ExtractNode? r.master)
    (ensures O.bind (P.program (A.handshake_commands r)) (HK.read r out k) ==
      O.bind (P.program (Pre.first r)) (tail r out k)) =
  match r.early,r.early_salt,r.handshake,r.handshake_salt,r.master with
  | P.ExtractNode n a b,P.ExpandNode m d e,P.ExtractNode h g j,P.ExpandNode l p q,P.ExtractNode v w z ->
    let ops:list P.legal_operation = [P.ExtractNode n a b;P.ExpandNode m d e;P.ExtractNode h g j;P.ExpandNode l p q;P.ExtractNode v w z] in
    assert (ops == Pre.first r);
    assert (O.bind (P.program ([P.ExtractNode n a b;P.ExpandNode m d e;P.ExtractNode h g j;P.ExpandNode l p q;P.ExtractNode v w z;
      r.client_handshake;r.server_handshake] <: list P.legal_operation)) (HK.read r out k) ==
      O.bind (P.program ([P.ExtractNode n a b;P.ExpandNode m d e;P.ExtractNode h g j;P.ExpandNode l p q;P.ExtractNode v w z]
        <: list P.legal_operation)) (tail r out k)) by (FStar.Tactics.trefl ())

let prefix (m:V.model) (x y:nat) (bytes:TLS.Types.bytes) (out:Hello.receipt) (k:HK.resume)
  (shared:SSProve.Word.word 256) (s:B.state{N.initial s x y shared}) (store:F.state) :
  Lemma (let r = N.make_nodes x y bytes [] in let h = H.dh_handle x y in let st = Map.put Map.initial h h,s in
    let d = E.run (P.program (Pre.first r)) (Cmd.local m.pr (DH.completion m.f) 0 m.limit) st in
    V.score m (HK.keys x y bytes out k) st store == D.expect d (Bind.observed m (tail r out k) store) /\
    D.supported d (Ho.outcome (Private.honest r))) =
  let dh = DH.completion m.f in let r = N.make_nodes x y bytes [] in let h = H.dh_handle x y in
  let st:Sim.state = Map.put Map.initial h h,s in let p = P.program (Pre.first r) in
  let d = E.run p (Cmd.local m.pr dh 0 m.limit) st in
  Private.checked m.pr (DH.completion m.f) 0 m.limit m.parse x y shared bytes [] r s;
  literal r out k;
  let st0 = Map.put Map.initial (H.dh_handle x y) (H.dh_handle x y),s in
  assert (V.impl m == F.implementation (Sim.simulate m.pr (DH.completion m.f) 0 m.limit m.parse)) by (FStar.Tactics.trefl ());
  Bind.private_bind m (P.program (Pre.first r)) (tail r out k) st0 store
    (E.run (P.program (Pre.first r)) (Cmd.local m.pr (DH.completion m.f) 0 m.limit) st0);
  assert (HK.keys x y bytes out k == O.bind (P.program (A.handshake_commands r)) (HK.read r out k));
  Private.checked m.pr (DH.completion m.f) 0 m.limit m.parse x y shared bytes [] (N.make_nodes x y bytes []) s

let issued (m:V.model{Atlas.KeySchedule.X25519.realizes m.f}) (client server:PD.seed)
  (out:Hello.receipt) (raw:TLS13.Bytes.bytes{out.issued == Some (DH.encode (m.f.public server),raw)})
  (k:HK.resume) (store:F.state) :
  Lemma (let x = DH.encode (m.f.public client) in let y = DH.encode (m.f.public server) in
    let st = Map.initial,DX.written m.f server (DX.written m.f client B.initial) in
    let h = H.dh_handle x y in let signed = Map.put Map.initial h h,DX.combined m.f client server in
    V.score m (HK.route x out k Sel.miss) st store == V.score m (HK.keys x y (Enc.from_bytes raw) out k) signed store) =
  let x = DH.encode (m.f.public client) in let y = DH.encode (m.f.public server) in
  let s = DX.written m.f server (DX.written m.f client B.initial) in let st:Sim.state = Map.initial,s in
  let h = H.dh_handle x y in let signed:Sim.state = Map.put Map.initial h h,DX.combined m.f client server in
  let next = HK.combined x y raw out k in
  PD.checked m.pr 0 m.limit m.parse m.f client server;
  assert (X.reduce (O.Call #Core.request #Core.response #bool (Core.Combine x y) next) (V.impl m) st ==
    O.bind (V.impl m (Core.Combine x y) st) (fun z -> match z with | E.Win -> O.Ret E.Win
      | E.Normal (v,t) -> X.reduce (next v) (V.impl m) t)) by (FStar.Tactics.trefl ());
  assert (V.impl m (Core.Combine x y) st == O.Ret (E.Normal (h,signed)));
  assert (HK.route x out k Sel.miss == O.Call (Core.Combine x y) next)

let at_keys (m:V.model) (x y:nat) (out:Hello.receipt) (k:HK.resume) (store:F.state) (cost:real) =
  match out.issued with | None -> True | Some (v,raw) ->
    let r = N.make_nodes x y (Enc.from_bytes raw) [] in
    v == y /\ (forall st. Private.honest r () st ==> V.score m (tail r out k ()) st store <=. cost)

let leaf (m:V.model{Atlas.KeySchedule.X25519.realizes m.f}) (client server:PD.seed)
  (out:Hello.receipt) (k:HK.resume) (store:F.state) (cost:real{0.0R <=. cost}) :
  Lemma (requires at_keys m (DH.encode (m.f.public client)) (DH.encode (m.f.public server)) out k store cost)
    (ensures (let x = DH.encode (m.f.public client) in let s = DX.written m.f server (DX.written m.f client B.initial) in
      V.score m (HK.route x out k Sel.miss) (Map.initial,s) store <=. cost)) =
  let x = DH.encode (m.f.public client) in let y = DH.encode (m.f.public server) in
  match out.issued with
  | None -> Sel.stopped m (Map.initial,DX.written m.f server (DX.written m.f client B.initial)) store
  | Some (_,raw) ->
    let bytes = Enc.from_bytes raw in let r = N.make_nodes x y bytes [] in let s = DX.combined m.f client server in
    let h = H.dh_handle x y in let st:Sim.state = Map.put Map.initial h h,s in
    let d = E.run (P.program (Pre.first r)) (Cmd.local m.pr (DH.completion m.f) 0 m.limit) st in
    let obs = Bind.observed m (tail r out k) store in
    issued m client server out raw k store;
    N.initialized m.pr m.f client server;
    prefix m x y bytes out k (DH.shared m.f (DH.encode client) y) s store;
    let each (z:E.result (unit & Sim.state){Ho.outcome (Private.honest r) z}) :
      Lemma (obs z <=. cost) = match z with | E.Win -> () | E.Normal ((),t) ->
        eliminate forall st. Private.honest r () st ==> V.score m (tail r out k ()) st store <=. cost with t in
    FStar.Classical.forall_intro each;
    Private.checked m.pr (DH.completion m.f) 0 m.limit m.parse x y (DH.shared m.f (DH.encode client) y) bytes [] r s;
    D.supported_mono d (Ho.outcome (Private.honest r)) (fun z -> obs z <=. cost);
    V.upper d obs cost
