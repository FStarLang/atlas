module Atlas.KeySchedule.ActivePairHybridRoute

(* The hybrid twin of [ActivePairAdaptiveRoute.leaf], by reuse.

   [hmodel] is the simulator model on the multi-group record
   [DH.record f f.kem pq]; [hscore] is its score.  On the honest hybrid
   pair (client group-28 address, server group-(30+client) response),
   written over a clean base [s0]:

   - [hissued]: the hybrid route's Combine is answered by the simulator
     with the identity mapping and the installed 64-byte secret
     ([ActivePairHybridPrivateDH.checked]);
   - everything after Combine (the no-PSK schedule, the two GetOutput reads
     and a continuation that issues no Generate/Combine) is [plain], so its
     score on the hybrid record equals the classical model's score
     ([SimulatorScoreCongruence]) — [to_classical];
   - the classical prefix argument then applies with
     [ActivePairPrivatePrefixAny.checked_any] in place of the 32-byte
     [ActivePairPrivatePrefix.checked]: [hleaf] has exactly the hypothesis
     of the classical [ActivePairAdaptiveRoute.leaf], [at_keys]. *)

open FStar.Real
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module Route = Atlas.KeySchedule.ActivePairAdaptiveRoute
module Bind = Atlas.KeySchedule.ActivePairAdaptiveBind
module Sel = Atlas.KeySchedule.ActivePairAdaptiveSelection
module K0 = Atlas.KeySchedule.ActivePairHandshakeKeys
module HK = Atlas.KeySchedule.ActivePairHybridHandshakeKeys
module KT = Atlas.KeySchedule.ActivePairHybridKeyTurn
module HPD = Atlas.KeySchedule.ActivePairHybridPrivateDH
module PA = Atlas.KeySchedule.ActivePairPrivatePrefixAny
module PP = Atlas.KeySchedule.ActivePairPrivatePrefix
module Pre = Atlas.KeySchedule.ActivePairSimulatorPrefix
module SC = Atlas.KeySchedule.SimulatorCongruence
module SSC = Atlas.KeySchedule.SimulatorScoreCongruence
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module HDX = Atlas.KeySchedule.HybridDHExecution
module NA = Atlas.KeySchedule.NoPSKExecutionAny
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module A = Atlas.KeySchedule.Adaptive
module N = Atlas.KeySchedule.NoPSKExecution
module P = Atlas.KeySchedule.Plan
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module KX = TLS13.Crypto.Kex.Spec
module CS = TLS13.Crypto.Spec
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
module CT = SSProve.Context
module Q = SSProve.QueryBound
module Access = SSProve.Access

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* Plain programs.                                                          *)

let rec bounded_plain (#a:Type0) (p:O.code Core.request Core.response a) :
  Lemma (requires Q.bounded p 0) (ensures Access.uses p SC.plain) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> bounded_plain l; bounded_plain r
  | O.Call _ _ -> ()

let rec program_plain (ops:list P.legal_operation) :
  Lemma (ensures Access.uses (P.program ops) SC.plain) (decreases ops) =
  match ops with
  | [] -> ()
  | op :: rest ->
    program_plain rest;
    match op with
    | P.ExtractNode n left right ->
      Access.call #Core.request #unit #Core.response (Core.Extract n left right) (fun _ -> P.program rest) SC.plain
        (fun _ -> program_plain rest)
    | P.ExpandNode n parent args ->
      Access.call #Core.request #unit #Core.response (Core.Expand n parent false args) (fun _ -> P.program rest) SC.plain
        (fun _ -> program_plain rest)

let outputs_plain (left right:H.output_handle) (k:A.answer -> A.answer -> A.code) :
  Lemma (requires forall a b. Access.uses (k a b) SC.plain)
    (ensures Access.uses (A.outputs left right k) SC.plain) =
  let inner (a:A.answer) : Lemma (Access.uses (O.Call (Core.GetOutput right) (k a)) SC.plain) =
    Access.call #Core.request #bool #Core.response (Core.GetOutput right) (k a) SC.plain (fun b -> ()) in
  FStar.Classical.forall_intro inner;
  Access.call #Core.request #bool #Core.response (Core.GetOutput left)
    (fun a -> O.Call (Core.GetOutput right) (k a)) SC.plain (fun _ -> ())

(* The hybrid [keys] (at receipt type [Hello.receipt]) is the classical one. *)
let keys_classical (x y:nat) (bytes:TLS.Types.bytes) (out:Hello.receipt) (k:K0.resume) :
  Lemma (HK.keys #Hello.receipt x y bytes out k == K0.keys x y bytes out k) =
  assert (HK.keys #Hello.receipt x y bytes out k == K0.keys x y bytes out k)
    by (FStar.Tactics.norm [delta_only [`%HK.keys; `%HK.read; `%K0.keys; `%K0.read]; zeta];
        FStar.Tactics.trefl ())

let keys_plain (x y:nat) (bytes:TLS.Types.bytes) (out:Hello.receipt) (k:K0.resume) :
  Lemma (requires forall a b. Access.uses (k out a b) SC.plain)
    (ensures Access.uses (K0.keys x y bytes out k) SC.plain) =
  let r = N.make_nodes x y bytes [] in
  program_plain (A.handshake_commands r);
  let each (u:unit) : Lemma (Access.uses (K0.read r out k u) SC.plain) =
    outputs_plain (P.address r.N.client_handshake) (P.address r.N.server_handshake) (k out) in
  FStar.Classical.forall_intro each;
  Access.bind (P.program (A.handshake_commands r)) (K0.read r out k) SC.plain

(* ---------------------------------------------------------------------- *)
(* The hybrid model.                                                        *)

noeq type hmodel = {pr:TLS.Crypto.primitives; f:X.functions; parse:TLS.Check.transcript; limit:nat; pq:bool}

let classical (hm:hmodel) : V.model = {V.pr=hm.pr; V.f=hm.f; V.parse=hm.parse; V.limit=hm.limit}
let record (hm:hmodel) : Core.dh = DH.record hm.f hm.f.X.kem hm.pq
let hscore (hm:hmodel) (p:A.code) (s:Sim.state) (store:F.state) : real =
  SSC.score_with hm.pr (record hm) hm.limit hm.parse p s store

let to_classical (hm:hmodel) (p:A.code) (s:Sim.state) (store:F.state) :
  Lemma (requires Access.uses p SC.plain) (ensures hscore hm p s store == V.score (classical hm) p s store) =
  SSC.congruence hm.pr (record hm) (DH.completion hm.f) hm.limit hm.parse p s store;
  SSC.classical (classical hm) p s store

(* ---------------------------------------------------------------------- *)
(* Combine of the hybrid pair.                                              *)

let pair_state (hm:hmodel) (s0:B.state) (csk:K.client_private) (ssk:K.server_private) (server:K.server_share) : Sim.state =
  Map.initial,HDX.pair_written_at s0 hm.f csk ssk server

let signed_state (hm:hmodel) (s0:B.state) (csk:K.client_private) (ssk:K.server_private) (server:K.server_share) : Sim.state =
  let h = H.dh_handle (HDX.client_pub hm.f csk) (HDX.response hm.f csk server) in
  Map.put Map.initial h h,HDX.pair_combined_at s0 hm.f csk ssk server

let hissued (hm:hmodel{X.realizes hm.f}) (s0:B.state) (csk:K.client_private) (ssk:K.server_private)
  (server:K.server_share) (out:Hello.receipt) (raw:TLS13.Bytes.bytes) (k:K0.resume) (store:F.state) :
  Lemma (requires HDX.clean s0 /\ KX.kex_server_share CS.KexX25519MLKEM768 ssk (hm.f.X.kem.K.client_public csk) == Some server /\
      out.Hello.issued == Some (HDX.response hm.f csk server,raw))
    (ensures hscore hm (KT.hroute (hm.f.X.kem.K.client_public csk) out k Sel.miss) (pair_state hm s0 csk ssk server) store ==
      hscore hm (K0.keys (HDX.client_pub hm.f csk) (HDX.response hm.f csk server) (Enc.from_bytes raw) out k)
        (signed_state hm s0 csk ssk server) store) =
  let x = HDX.client_pub hm.f csk in let y = HDX.response hm.f csk server in
  let dh = record hm in let st = pair_state hm s0 csk ssk server in
  let signed = signed_state hm s0 csk ssk server in
  let h = H.dh_handle x y in let bytes = Enc.from_bytes raw in
  let next = HK.combined #Hello.receipt x y bytes out k in
  let impl = SC.impl hm.pr dh 0 hm.limit hm.parse in
  HPD.checked hm.pr 0 hm.limit hm.parse hm.f hm.pq s0 csk ssk server;
  assert (impl (Core.Combine x y) st == O.Ret (E.Normal (h,signed)));
  assert (KT.hroute (hm.f.X.kem.K.client_public csk) out k Sel.miss == O.Call (Core.Combine x y) next);
  assert (CT.reduce (O.Call #Core.request #Core.response #bool (Core.Combine x y) next) impl st ==
    O.bind (impl (Core.Combine x y) st) (fun z -> match z with | E.Win -> O.Ret E.Win
      | E.Normal (v,t) -> CT.reduce (next v) impl t)) by (FStar.Tactics.trefl ());
  keys_classical x y bytes out k;
  assert (next h == K0.keys x y bytes out k)

(* ---------------------------------------------------------------------- *)
(* The classical prefix argument on a width-generic installed root.         *)

private let literal (r:N.nodes) (out:Hello.receipt) (k:K0.resume) :
  Lemma (requires P.ExtractNode? r.early /\ P.ExpandNode? r.early_salt /\ P.ExtractNode? r.handshake /\
    P.ExpandNode? r.handshake_salt /\ P.ExtractNode? r.master)
    (ensures O.bind (P.program (A.handshake_commands r)) (K0.read r out k) ==
      O.bind (P.program (Pre.first r)) (Route.tail r out k)) =
  match r.early,r.early_salt,r.handshake,r.handshake_salt,r.master with
  | P.ExtractNode n a b,P.ExpandNode m d e,P.ExtractNode h g j,P.ExpandNode l p q,P.ExtractNode v w z ->
    let ops:list P.legal_operation = [P.ExtractNode n a b;P.ExpandNode m d e;P.ExtractNode h g j;P.ExpandNode l p q;P.ExtractNode v w z] in
    assert (ops == Pre.first r);
    assert (O.bind (P.program ([P.ExtractNode n a b;P.ExpandNode m d e;P.ExtractNode h g j;P.ExpandNode l p q;P.ExtractNode v w z;
      r.client_handshake;r.server_handshake] <: list P.legal_operation)) (K0.read r out k) ==
      O.bind (P.program ([P.ExtractNode n a b;P.ExpandNode m d e;P.ExtractNode h g j;P.ExpandNode l p q;P.ExtractNode v w z]
        <: list P.legal_operation)) (Route.tail r out k)) by (FStar.Tactics.trefl ())

let prefix_any (m:V.model) (x y:nat) (bytes:TLS.Types.bytes) (out:Hello.receipt) (k:K0.resume)
  (shared:TLS.Secrets.secret) (s:B.state{NA.initial_any s x y shared}) (store:F.state) :
  Lemma (let r = N.make_nodes x y bytes [] in let h = H.dh_handle x y in let st = Map.put Map.initial h h,s in
    let d = E.run (P.program (Pre.first r)) (Cmd.local m.V.pr (DH.completion m.V.f) 0 m.V.limit) st in
    V.score m (K0.keys x y bytes out k) st store == D.expect d (Bind.observed m (Route.tail r out k) store) /\
    D.supported d (Ho.outcome (PP.honest r))) =
  let r = N.make_nodes x y bytes [] in
  PA.checked_any m.V.pr (DH.completion m.V.f) 0 m.V.limit m.V.parse x y shared bytes [] r s;
  literal r out k;
  let st0 = Map.put Map.initial (H.dh_handle x y) (H.dh_handle x y),s in
  assert (V.impl m == F.implementation (Sim.simulate m.V.pr (DH.completion m.V.f) 0 m.V.limit m.V.parse)) by (FStar.Tactics.trefl ());
  Bind.private_bind m (P.program (Pre.first r)) (Route.tail r out k) st0 store
    (E.run (P.program (Pre.first r)) (Cmd.local m.V.pr (DH.completion m.V.f) 0 m.V.limit) st0);
  assert (K0.keys x y bytes out k == O.bind (P.program (A.handshake_commands r)) (K0.read r out k));
  PA.checked_any m.V.pr (DH.completion m.V.f) 0 m.V.limit m.V.parse x y shared bytes [] (N.make_nodes x y bytes []) s

(* ---------------------------------------------------------------------- *)
(* The hybrid leaf.                                                          *)

let hleaf (hm:hmodel{X.realizes hm.f}) (s0:B.state) (csk:K.client_private) (ssk:K.server_private)
  (server:K.server_share) (out:Hello.receipt) (k:K0.resume) (store:F.state) (cost:real{0.0R <=. cost}) :
  Lemma (requires HDX.clean s0 /\ KX.kex_server_share CS.KexX25519MLKEM768 ssk (hm.f.X.kem.K.client_public csk) == Some server /\
      (forall a b. Access.uses (k out a b) SC.plain) /\
      Route.at_keys (classical hm) (HDX.client_pub hm.f csk) (HDX.response hm.f csk server) out k store cost)
    (ensures hscore hm (KT.hroute (hm.f.X.kem.K.client_public csk) out k Sel.miss) (pair_state hm s0 csk ssk server) store <=. cost) =
  let m = classical hm in
  let x = HDX.client_pub hm.f csk in let y = HDX.response hm.f csk server in
  match out.Hello.issued with
  | None ->
    to_classical hm Sel.miss (pair_state hm s0 csk ssk server) store;
    Sel.stopped m (pair_state hm s0 csk ssk server) store
  | Some (_,raw) ->
    let bytes = Enc.from_bytes raw in let r = N.make_nodes x y bytes [] in
    let s = HDX.pair_combined_at s0 hm.f csk ssk server in
    let st = signed_state hm s0 csk ssk server in
    let shared = DH.client_secret hm.f hm.f.X.kem csk server in
    hissued hm s0 csk ssk server out raw k store;
    keys_plain x y bytes out k;
    to_classical hm (K0.keys x y bytes out k) st store;
    HPD.combine hm.pr hm.limit hm.f hm.pq s0 csk ssk server;
    prefix_any m x y bytes out k shared s store;
    let d = E.run (P.program (Pre.first r)) (Cmd.local m.V.pr (DH.completion m.V.f) 0 m.V.limit) st in
    let obs = Bind.observed m (Route.tail r out k) store in
    let each (z:E.result (unit & Sim.state){Ho.outcome (PP.honest r) z}) :
      Lemma (obs z <=. cost) = match z with | E.Win -> () | E.Normal ((),t) ->
        eliminate forall st. PP.honest r () st ==> V.score m (Route.tail r out k ()) st store <=. cost with t in
    FStar.Classical.forall_intro each;
    PA.checked_any m.V.pr (DH.completion m.V.f) 0 m.V.limit m.V.parse x y shared bytes [] r s;
    D.supported_mono d (Ho.outcome (PP.honest r)) (fun z -> obs z <=. cost);
    V.upper d obs cost
