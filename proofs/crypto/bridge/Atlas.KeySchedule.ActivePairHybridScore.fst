module Atlas.KeySchedule.ActivePairHybridScore

(* The hybrid twin of [ActivePairAdaptiveScore]: the adaptive score
   [ActivePairHybridRoute.hscore] on the multi-group record
   [DH.record f f.kem pq], with its sampling, choice and Core Generate
   steps for the three groups of the shipped client and server:

   - [gen29] / [generated29]: X25519 (group 29, 32-byte seed);
   - [gen28] / [generated28]: the client's hybrid initiator (group 28,
     96-byte seed);
   - [gen_responder] / [generated_responder]: the server's hybrid
     responder (group 30 + client share, 64-byte seed);

   and the resulting bounds for the two startup shapes ([startup]: the
   shipped client's four draws, [ActiveFocusedHybridStartup.startup]) and
   the two server flights ([refresh29]: X25519,
   [ActiveFocusedRefresh.refresh]; [refresh_hybrid]: X25519MLKEM768,
   [ActiveFocusedHybridRefresh.refresh]). *)

open FStar.Real
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module HR = Atlas.KeySchedule.ActivePairHybridRoute
module SC = Atlas.KeySchedule.SimulatorCongruence
module SSC = Atlas.KeySchedule.SimulatorScoreCongruence
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module HPG = Atlas.KeySchedule.ActivePairHybridPrivateGenerate
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module PD = Atlas.KeySchedule.ActivePairPrivateDH
module DH = Atlas.KeySchedule.DH
module DX = Atlas.KeySchedule.DHExecution
module HDX = Atlas.KeySchedule.HybridDHExecution
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module KX = TLS13.Crypto.Kex.Spec
module CS = TLS13.Crypto.Spec
module U = Atlas.KeySchedule.Entropy
module S = Atlas.KeySchedule.ActiveFocusedStartup
module HF = Atlas.KeySchedule.ActiveFocusedHybridStartup
module R = Atlas.KeySchedule.ActiveFocusedRefresh
module FR = Atlas.KeySchedule.ActiveFocusedHybridRefresh
module Share = Atlas.KeySchedule.HybridServerShare
module J = TLS.MappingCorrespondence
module A = Atlas.KeySchedule.Adaptive
module Core = TLS.Core
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module B = TLS.Components
module Map = TLS.Mapping
module CT = SSProve.Context
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

let impl (hm:HR.hmodel) = SC.impl hm.HR.pr (HR.record hm) 0 hm.HR.limit hm.HR.parse

let rec samples (#v:Type0) (hm:HR.hmodel) (d:D.dist v) (k:v -> A.code) (s:Sim.state) (store:F.state) :
  Lemma (ensures HR.hscore hm (O.bind (O.sample d) k) s store == D.expect d (fun a -> HR.hscore hm (k a) s store))
    (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Weighted _ l r | D.Choice l r -> samples hm l k s store; samples hm r k s store

let choice (hm:HR.hmodel) (w:D.weight) (p q:A.code) (s:Sim.state) (store:F.state) :
  Lemma (HR.hscore hm (O.Choose w p q) s store == D.weight_value w *. HR.hscore hm p s store +.
    (1.0R -. D.weight_value w) *. HR.hscore hm q s store) = ()

private let convex (w:D.weight) (a b c:real) :
  Lemma (requires a <=. c /\ b <=. c) (ensures D.weight_value w *. a +. (1.0R -. D.weight_value w) *. b <=. c) = ()

let chosen (hm:HR.hmodel) (w:D.weight) (p q:A.code) (s:Sim.state) (store:F.state) (c:real) :
  Lemma (requires HR.hscore hm p s store <=. c /\ HR.hscore hm q s store <=. c)
    (ensures HR.hscore hm (O.Choose w p q) s store <=. c) =
  choice hm w p q s store; convex w (HR.hscore hm p s store) (HR.hscore hm q s store) c

let sampled (#v:Type0) (hm:HR.hmodel) (d:D.dist v) (k:v -> A.code) (s:Sim.state) (store:F.state) (c:real{0.0R <=. c}) :
  Lemma (requires D.supported d (fun v -> HR.hscore hm (k v) s store <=. c))
    (ensures HR.hscore hm (O.bind (O.sample d) k) s store <=. c) =
  samples hm d k s store; V.upper d (fun v -> HR.hscore hm (k v) s store) c

let all (#v:Type0) (hm:HR.hmodel) (d:D.dist v) (k:v -> A.code) (s:Sim.state) (store:F.state) (c:real{0.0R <=. c})
  (law:(v:v -> Lemma (HR.hscore hm (k v) s store <=. c))) :
  Lemma (HR.hscore hm (O.bind (O.sample d) k) s store <=. c) =
  FStar.Classical.forall_intro law; D.supported_all d (fun v -> HR.hscore hm (k v) s store <=. c);
  sampled hm d k s store c

(* ---------------------------------------------------------------------- *)
(* One Core Generate.                                                       *)

private let cont (hm:HR.hmodel) (k:nat -> A.code) (z:E.result (nat & Sim.state)) =
  match z with | E.Win -> O.Ret E.Win | E.Normal (v,t) -> CT.reduce (k v) (impl hm) t

let after (hm:HR.hmodel) (k:nat -> A.code) (store:F.state) (z:E.result (nat & Sim.state)) : real =
  Gen.probability (O.bind (cont hm k z) V.finish) store

let after_normal (hm:HR.hmodel) (k:nat -> A.code) (store:F.state) (v:nat) (t:Sim.state) :
  Lemma (after hm k store (E.Normal (v,t)) == HR.hscore hm (k v) t store) =
  assert (after hm k store (E.Normal (v,t)) == HR.hscore hm (k v) t store)
    by (FStar.Tactics.norm [delta_only [`%after; `%cont; `%HR.hscore; `%SSC.score_with; `%impl]; iota; zeta];
        FStar.Tactics.trefl ())

let call_generate (hm:HR.hmodel) (g:nat) (k:nat -> A.code) (st:Sim.state) (store:F.state) :
  Lemma (HR.hscore hm (O.Call (Core.Generate g) k) st store ==
    D.expect (Cmd.local hm.HR.pr (HR.record hm) 0 hm.HR.limit (Core.Generate g) st) (after hm k store)) =
  let dh = HR.record hm in
  let resume = cont hm k in
  let rec distribute (d:D.dist (E.result (nat & Sim.state))) :
    Lemma (ensures Gen.probability (O.bind (O.bind (O.sample d) resume) V.finish) store ==
      D.expect d (fun z -> Gen.probability (O.bind (resume z) V.finish) store)) (decreases d) =
    match d with | D.Abort | D.Return _ -> () | D.Weighted _ l r | D.Choice l r -> distribute l; distribute r in
  assert (CT.reduce (O.Call #Core.request #Core.response #bool (Core.Generate g) k) (impl hm) st ==
    O.bind (impl hm (Core.Generate g) st) (cont hm k)) by (FStar.Tactics.trefl ());
  Cmd.checked hm.HR.pr dh 0 hm.HR.limit hm.HR.parse (Core.Generate g) st;
  let d = Cmd.local hm.HR.pr dh 0 hm.HR.limit (Core.Generate g) st in
  assert (impl hm (Core.Generate g) st == O.sample d);
  assert (HR.hscore hm (O.Call (Core.Generate g) k) st store ==
    Gen.probability (O.bind (CT.reduce (O.Call #Core.request #Core.response #bool (Core.Generate g) k) (impl hm) st) V.finish) store)
    by (FStar.Tactics.norm [delta_only [`%HR.hscore; `%SSC.score_with; `%impl]]; FStar.Tactics.trefl ());
  assert (HR.hscore hm (O.Call (Core.Generate g) k) st store ==
    Gen.probability (O.bind (O.bind (O.sample d) resume) V.finish) store);
  distribute d;
  D.expect_ext (Cmd.local hm.HR.pr dh 0 hm.HR.limit (Core.Generate g) st)
    (fun z -> Gen.probability (O.bind (resume z) V.finish) store) (after hm k store)

let gen29 (hm:HR.hmodel) (k:nat -> A.code) (tab:Map.table) (s:B.state) (store:F.state) :
  Lemma (HR.hscore hm (O.Call (Core.Generate DH.group_id) k) (tab,s) store == D.expect (U.sample 32)
    (fun seed -> HR.hscore hm (k (DH.encode (hm.HR.f.X.public seed))) (tab,DX.written hm.HR.f seed s) store)) =
  call_generate hm DH.group_id k (tab,s) store;
  HPG.x25519 hm.HR.pr 0 hm.HR.limit hm.HR.f hm.HR.pq tab s (after hm k store);
  FStar.Classical.forall_intro_2 (after_normal hm k store);
  D.expect_ext (U.sample 32)
    (fun a -> after hm k store (E.Normal (DH.encode (hm.HR.f.X.public a),(tab,DX.written hm.HR.f a s))))
    (fun seed -> HR.hscore hm (k (DH.encode (hm.HR.f.X.public seed))) (tab,DX.written hm.HR.f seed s) store)

let gen28 (hm:HR.hmodel{X.realizes hm.HR.f}) (k:nat -> A.code) (tab:Map.table) (s:B.state) (store:F.state) :
  Lemma (HR.hscore hm (O.Call (Core.Generate DH.hybrid_client_group) k) (tab,s) store == D.expect (U.sample 96)
    (fun csk -> HR.hscore hm (k (HDX.client_pub hm.HR.f csk)) (tab,HDX.written_initiator hm.HR.f csk s) store)) =
  call_generate hm DH.hybrid_client_group k (tab,s) store;
  HPG.initiator hm.HR.pr 0 hm.HR.limit hm.HR.f hm.HR.pq tab s (after hm k store);
  FStar.Classical.forall_intro_2 (after_normal hm k store);
  D.expect_ext (U.sample 96)
    (fun csk -> after hm k store (E.Normal (HDX.client_pub hm.HR.f csk,(tab,HDX.written_initiator hm.HR.f csk s))))
    (fun csk -> HR.hscore hm (k (HDX.client_pub hm.HR.f csk)) (tab,HDX.written_initiator hm.HR.f csk s) store)

(* The responder's outcome for one sampled server key. *)
let rvalue (hm:HR.hmodel) (client:K.client_share) (k:nat -> A.code) (tab:Map.table) (s:B.state) (store:F.state)
  (ssk:K.server_private) : real =
  match KX.kex_server_share CS.KexX25519MLKEM768 ssk client with
  | Some server -> let share = DH.response_encode client server in
    HR.hscore hm (k share) (tab,J.write_exponent s share (DH.encode_bytes ssk)) store
  | None -> 0.0R

let gen_responder (hm:HR.hmodel{X.realizes hm.HR.f}) (client:K.client_share) (k:nat -> A.code)
  (tab:Map.table) (s:B.state) (store:F.state) :
  Lemma (requires DH.initiator_ok hm.HR.f (DH.encode_bytes client))
    (ensures HR.hscore hm (O.Call (Core.Generate (Share.responder client)) k) (tab,s) store ==
      D.expect (U.sample 64) (rvalue hm client k tab s store)) =
  call_generate hm (Share.responder client) k (tab,s) store;
  HPG.responder hm.HR.pr 0 hm.HR.limit hm.HR.f hm.HR.pq client tab s (after hm k store);
  let one (ssk:K.server_private) : Lemma
    (HPG.sresponded hm.HR.f client tab s (after hm k store) ssk == rvalue hm client k tab s store ssk) =
    match KX.kex_server_share CS.KexX25519MLKEM768 ssk client with
    | Some server -> let share = DH.response_encode client server in
      after_normal hm k store share (tab,J.write_exponent s share (DH.encode_bytes ssk))
    | None -> () in
  FStar.Classical.forall_intro one;
  D.expect_ext (U.sample 64) (HPG.sresponded hm.HR.f client tab s (after hm k store)) (rvalue hm client k tab s store)

(* ---------------------------------------------------------------------- *)
(* Bounds.                                                                   *)

let generated29 (hm:HR.hmodel) (k:nat -> A.code) (tab:Map.table) (s:B.state) (store:F.state) (c:real{0.0R <=. c})
  (law:(x:PD.seed -> Lemma (HR.hscore hm (k (DH.encode (hm.HR.f.X.public x))) (tab,DX.written hm.HR.f x s) store <=. c))) :
  Lemma (HR.hscore hm (O.Call (Core.Generate DH.group_id) k) (tab,s) store <=. c) =
  let f = fun seed -> HR.hscore hm (k (DH.encode (hm.HR.f.X.public seed))) (tab,DX.written hm.HR.f seed s) store in
  FStar.Classical.forall_intro law; D.supported_all (U.sample 32) (fun seed -> f seed <=. c);
  V.upper (U.sample 32) f c; gen29 hm k tab s store;
  D.expect_ext (U.sample 32) f
    (fun seed -> HR.hscore hm (k (DH.encode (hm.HR.f.X.public seed))) (tab,DX.written hm.HR.f seed s) store)

let generated28 (hm:HR.hmodel{X.realizes hm.HR.f}) (k:nat -> A.code) (tab:Map.table) (s:B.state) (store:F.state)
  (c:real{0.0R <=. c})
  (law:(csk:K.client_private -> Lemma
    (HR.hscore hm (k (HDX.client_pub hm.HR.f csk)) (tab,HDX.written_initiator hm.HR.f csk s) store <=. c))) :
  Lemma (HR.hscore hm (O.Call (Core.Generate DH.hybrid_client_group) k) (tab,s) store <=. c) =
  let f = fun csk -> HR.hscore hm (k (HDX.client_pub hm.HR.f csk)) (tab,HDX.written_initiator hm.HR.f csk s) store in
  FStar.Classical.forall_intro law; D.supported_all (U.sample 96) (fun csk -> f csk <=. c);
  V.upper (U.sample 96) f c; gen28 hm k tab s store;
  D.expect_ext (U.sample 96) f
    (fun csk -> HR.hscore hm (k (HDX.client_pub hm.HR.f csk)) (tab,HDX.written_initiator hm.HR.f csk s) store)

let generated_responder (hm:HR.hmodel{X.realizes hm.HR.f}) (client:K.client_share) (k:nat -> A.code)
  (tab:Map.table) (s:B.state) (store:F.state) (c:real{0.0R <=. c})
  (law:(ssk:K.server_private -> server:K.server_share -> Lemma
    (requires KX.kex_server_share CS.KexX25519MLKEM768 ssk client == Some server)
    (ensures HR.hscore hm (k (DH.response_encode client server))
      (tab,J.write_exponent s (DH.response_encode client server) (DH.encode_bytes ssk)) store <=. c))) :
  Lemma (requires DH.initiator_ok hm.HR.f (DH.encode_bytes client))
    (ensures HR.hscore hm (O.Call (Core.Generate (Share.responder client)) k) (tab,s) store <=. c) =
  let f = rvalue hm client k tab s store in
  let each (ssk:K.server_private) : Lemma (f ssk <=. c) =
    match KX.kex_server_share CS.KexX25519MLKEM768 ssk client with
    | Some server -> law ssk server | None -> () in
  FStar.Classical.forall_intro each; D.supported_all (U.sample 64) (fun ssk -> f ssk <=. c);
  V.upper (U.sample 64) f c; gen_responder hm client k tab s store

(* The shipped client's startup: three 32-byte draws (the second through
   Core Generate 29), then the 96-byte hybrid draw through Generate 28. *)
let startup3 (hm:HR.hmodel) (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (h:S.hist) (k:S.next bool)
  (tab:Map.table) (s:B.state) (store:F.state) (c:real{0.0R <=. c})
  (law:(r:S.draw -> x:S.draw -> aux:S.draw -> Lemma
    (HR.hscore hm (k r (S.pk hm.HR.f x) aux) (tab,S.state hm.HR.f s x) store <=. c))) :
  Lemma (HR.hscore hm (S.startup policy h k) (tab,s) store <=. c) =
  let second (r:S.draw) : Lemma (HR.hscore hm (S.second policy h k r) (tab,s) store <=. c) =
    let hs = S.extend h (Some? r) in let w = policy hs 32 in
    let third (x:S.draw) : Lemma (HR.hscore hm (S.third policy hs k r (S.pk hm.HR.f x)) (tab,S.state hm.HR.f s x) store <=. c) =
      let pk = S.pk hm.HR.f x in
      all hm (S.coins policy (S.extend hs (Some? pk))) (k r pk) (tab,S.state hm.HR.f s x) store c (law r x) in
    third None;
    let cont = S.generated policy hs k r in let fail = S.third policy hs k r None in
    generated29 hm cont tab s store c (fun v -> third (Some v));
    chosen hm w fail (O.Call #Core.request #Core.response #bool (Core.Generate DH.group_id) cont) (tab,s) store c in
  all hm (S.coins policy h) (S.second policy h k) (tab,s) store c second

let startup (hm:HR.hmodel{X.realizes hm.HR.f}) (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (h:S.hist)
  (k:HF.next bool) (tab:Map.table) (s:B.state) (store:F.state) (c:real{0.0R <=. c})
  (law:(r:S.draw -> x:S.draw -> aux:S.draw -> hc:HF.hdraw -> Lemma
    (HR.hscore hm (k r (S.pk hm.HR.f x) aux (HF.hpk hm.HR.f hc)) (tab,HF.hstate hm.HR.f (S.state hm.HR.f s x) hc) store <=. c))) :
  Lemma (HR.hscore hm (HF.startup policy h k) (tab,s) store <=. c) =
  let k3 = HF.last policy h k in
  let law3 (r x aux:S.draw) : Lemma (HR.hscore hm (k3 r (S.pk hm.HR.f x) aux) (tab,S.state hm.HR.f s x) store <=. c) =
    let pk = S.pk hm.HR.f x in let st = S.state hm.HR.f s x in
    law r x aux None;
    generated28 hm (HF.generated k r pk aux) tab st store c (fun csk -> law r x aux (Some csk));
    chosen hm (policy (HF.after3 h r pk aux) 96) (k r pk aux None)
      (O.Call #Core.request #Core.response #bool (Core.Generate DH.hybrid_client_group) (HF.generated k r pk aux))
      (tab,st) store c in
  startup3 hm policy h k3 tab s store c law3

(* The X25519 server flight. *)
let refresh29 (hm:HR.hmodel) (w:D.weight) (fail:A.code) (k:R.next bool)
  (tab:Map.table) (s:B.state) (store:F.state) (c:real{0.0R <=. c})
  (law:(r:R.nonce -> x:PD.seed -> aux:R.aux -> Lemma
    (HR.hscore hm (k r (DH.encode (hm.HR.f.X.public x)) aux) (tab,DX.written hm.HR.f x s) store <=. c))) :
  Lemma (requires HR.hscore hm fail (tab,s) store <=. c) (ensures HR.hscore hm (R.refresh w fail k) (tab,s) store <=. c) =
  let fresh (r:R.nonce) : Lemma (HR.hscore hm (R.fresh k r) (tab,s) store <=. c) =
    let tail (x:PD.seed) : Lemma (HR.hscore hm (R.tail k r (DH.encode (hm.HR.f.X.public x))) (tab,DX.written hm.HR.f x s) store <=. c) =
      all hm (U.sample 64) (k r (DH.encode (hm.HR.f.X.public x))) (tab,DX.written hm.HR.f x s) store c (law r x) in
    generated29 hm (R.tail k r) tab s store c tail in
  all hm (U.sample 32) (R.fresh k) (tab,s) store c fresh;
  chosen hm w fail (O.bind (O.sample (U.sample 32)) (R.fresh k)) (tab,s) store c

(* The X25519MLKEM768 server flight. *)
let refresh_hybrid (hm:HR.hmodel{X.realizes hm.HR.f}) (w:D.weight) (fail:A.code) (client:K.client_share) (k:FR.next bool)
  (tab:Map.table) (s:B.state) (store:F.state) (c:real{0.0R <=. c})
  (law:(r:FR.nonce -> v:FR.aux -> ssk:K.server_private -> server:K.server_share -> Lemma
    (requires KX.kex_server_share CS.KexX25519MLKEM768 ssk client == Some server)
    (ensures HR.hscore hm (k r (DH.response_encode client server) v)
      (tab,J.write_exponent s (DH.response_encode client server) (DH.encode_bytes ssk)) store <=. c))) :
  Lemma (requires DH.initiator_ok hm.HR.f (DH.encode_bytes client) /\ HR.hscore hm fail (tab,s) store <=. c)
    (ensures HR.hscore hm (FR.refresh w fail client k) (tab,s) store <=. c) =
  let middle (r:FR.nonce) : Lemma (HR.hscore hm (FR.middle client k r) (tab,s) store <=. c) =
    let fresh (v:FR.aux) : Lemma (HR.hscore hm (FR.fresh client k r v) (tab,s) store <=. c) =
      generated_responder hm client (FR.resume_at k r v) tab s store c (fun ssk server -> law r v ssk server) in
    all hm (U.sample 32) (FR.fresh client k r) (tab,s) store c fresh in
  all hm (U.sample 32) (FR.middle client k) (tab,s) store c middle;
  chosen hm w fail (O.bind (O.sample (U.sample 32)) (FR.middle client k)) (tab,s) store c
