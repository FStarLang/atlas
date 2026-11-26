module Atlas.KeySchedule.ActivePairAdaptiveReads

open FStar.Real
open TLS.Types
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module Route = Atlas.KeySchedule.ActivePairAdaptiveRoute
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module G = Atlas.KeySchedule.ActivePairHelloGame
module N = Atlas.KeySchedule.NoPSKExecution
module P = Atlas.KeySchedule.Plan
module J = Atlas.KeySchedule.ActivePairSimulatorIssuance
module T = Atlas.KeySchedule.ActivePairSimulatorExpand
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module R = Atlas.KeySchedule.ActivePairIdealReads
module Map = TLS.Mapping
module Sim = TLS.OutputSimulator
module Core = TLS.Core
module F = TLS.OutputFunctionality
module X = SSProve.Context
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module H = TLS.Handles
module K = TLS.Store
module DH = Atlas.KeySchedule.DH

#set-options "--z3rlimit 10"

let reads (r:N.nodes) (go:Sc.resume) : R.program =
  O.Call (F.Read (Sc.client r)) (fun kc -> O.Call (F.Read (Sc.server r)) (fun ks -> go kc ks))

let trial (r:N.nodes) (go:Sc.resume) : R.program =
  J.fresh (Sc.client r) (J.fresh (Sc.server r) (reads r go))

let go (m:V.model) (k:HK.resume) (out:G.receipt) (st:Sim.state) : Sc.resume =
  fun kc ks -> V.run m (k out kc ks) st

let completed (m:V.model) (r:N.nodes) (k:HK.resume) (out:G.receipt) (st:Sim.state) :
  Lemma (O.bind (J.fresh (Sc.client r) (J.fresh (Sc.server r)
      (X.reduce (HK.read r out k ()) (V.impl m) st))) V.finish == trial r (go m k out st)) =
  assert (O.bind (J.fresh (Sc.client r) (J.fresh (Sc.server r)
      (X.reduce (HK.read r out k ()) (V.impl m) st))) V.finish == trial r (go m k out st)) by (FStar.Tactics.trefl ())

let next (m:V.model) (r:N.nodes) (bytes:TLS.Types.bytes) (tab:Map.table) (s:TLS.Components.state) (key:TLS.Secrets.secret) :
  option (option Sim.state) =
  let p = P.address r.handshake in let c = J.address CHT bytes p p in let h = J.address SHT bytes p p in
  match T.evaluated m.pr m.limit SHA256 bytes c.label key s with | None -> None | Some sc ->
  Some (match T.evaluated m.pr m.limit SHA256 bytes h.label key sc with | None -> None
    | Some sh -> Some (Map.put (Map.put tab c.src c.dst) h.src h.dst,sh))

let exact (m:V.model) (x y:nat) (bytes:TLS.Types.bytes) (r:N.nodes{N.layout x y bytes [] r /\ N.compatible m.parse x y bytes bytes})
  (k:HK.resume) (out:G.receipt) (tab:Map.table) (s:TLS.Components.state) (key:TLS.Secrets.secret) :
  Lemma (requires tab (P.address r.handshake) == Some (P.address r.handshake) /\
    (s.stores HS).keys (P.address r.handshake) == Some {K.value=key;honest=true})
    (ensures V.run m (Route.tail r out k ()) (tab,s) == (match next m r bytes tab s key with
      | None -> O.Fail | Some None -> J.fresh (Sc.client r) O.Fail | Some (Some st) -> trial r (go m k out st))) =
  let p = P.address r.handshake in let c = J.address CHT bytes p p in let h = J.address SHT bytes p p in
  J.plan m.pr (DH.completion m.f) m.parse m.limit x y bytes [] r p tab s key (HK.read r out k);
  let prog = X.reduce (Route.tail r out k ()) (V.impl m) (tab,s) in
  assert (X.reduce (Route.tail r out k ()) (V.impl m) (tab,s) == X.reduce (O.bind (P.program (Atlas.KeySchedule.ActivePairSimulatorPrefix.last r)) (HK.read r out k))
    (F.implementation (Sim.simulate m.pr (DH.completion m.f) 0 m.limit m.parse)) (tab,s)) by (FStar.Tactics.trefl ());
  assert (Sc.client r == P.address r.client_handshake /\ Sc.server r == P.address r.server_handshake);
  assert (V.impl m == F.implementation (Sim.simulate m.pr (DH.completion m.f) 0 m.limit m.parse)) by (FStar.Tactics.trefl ());
  assert (V.run m (Route.tail r out k ()) (tab,s) == O.bind prog V.finish);
  match T.evaluated m.pr m.limit SHA256 bytes c.label key s with | None ->
    assert (prog == O.Fail); assert (next m r bytes tab s key == None)
  | Some sc ->
    match T.evaluated m.pr m.limit SHA256 bytes h.label key sc with | None ->
      assert (prog == J.fresh (Sc.client r) O.Fail);
      assert (next m r bytes tab s key == Some None);
      assert (O.bind (J.fresh (Sc.client r) (O.Fail <: J.output (E.result (bool & Sim.state)))) V.finish ==
        J.fresh (Sc.client r) O.Fail) by (FStar.Tactics.trefl ())
    | Some sh ->
    let st:Sim.state = Map.put (Map.put tab c.src c.dst) h.src h.dst,sh in
    assert (next m r bytes tab s key == Some (Some st));
    assert (prog == J.fresh (Sc.client r) (J.fresh (Sc.server r) (X.reduce (HK.read r out k ()) (V.impl m) st)));
    completed m r k out st

module Check = TLS.Check
module Private = Atlas.KeySchedule.ActivePairPrivatePrefix
module MP = Atlas.KeySchedule.ActivePairPrivateMappedPlan

let reject (m:V.model) (x y:nat) (bytes:TLS.Types.bytes) (r:N.nodes{N.layout x y bytes [] r})
  (out:G.receipt) (k:HK.resume) (st:Sim.state) :
  Lemma (requires not (Gen.matches m.parse x y bytes)) (ensures V.run m (Route.tail r out k ()) st == O.Fail) =
  let p = P.address r.handshake in let root = Check.no_psk_root SHA256 in
  let req = Core.Expand CHT p false bytes in
  assert (P.address r.early == root);
  assert (Check.early_secret (P.address r.early) == Some root);
  assert (Check.early_secret (P.address r.early_salt) == Some root);
  assert (Check.early_secret p == Some root /\ Check.dh_handle p == Some (H.dh_handle x y));
  (match m.parse.mode bytes with | Some (Check.WithoutPSK a) -> (match a with | SHA256 | SHA384 | SHA512 -> ())
   | None | Some Check.WithPSK -> ());
  assert (Check.check m.parse CHT p false bytes == O.Fail);
  assert (Check.front m.parse req == O.Fail);
  assert (V.impl m req st == O.Fail);
  let later = J.turn SHT p bytes (HK.read r out k ()) in
  let ops:list P.legal_operation = [P.ExpandNode CHT p bytes;P.ExpandNode SHT p bytes] in
  assert (Atlas.KeySchedule.ActivePairSimulatorPrefix.last r == ops);
  assert (O.bind (P.program ([P.ExpandNode CHT p bytes;P.ExpandNode SHT p bytes] <: list P.legal_operation)) (HK.read r out k) ==
    J.turn CHT p bytes (J.turn SHT p bytes (HK.read r out k ()))) by (FStar.Tactics.trefl ());
  assert (Route.tail r out k () == J.turn CHT p bytes later);
  assert (X.reduce (J.turn CHT p bytes later) (V.impl m) st == O.bind (V.impl m (Core.Expand CHT p false bytes) st)
    (fun z -> match z with | E.Win -> O.Ret E.Win | E.Normal (_,t) -> X.reduce later (V.impl m) t)) by (FStar.Tactics.trefl ())

let after_reads (m:V.model) (r:N.nodes) (k:HK.resume) (out:G.receipt) (store:F.state) (cost:real) =
  forall st. Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) (go m k out st)) store <=. cost

let bound (m:V.model) (x y:nat) (bytes:TLS.Types.bytes) (r:N.nodes{N.layout x y bytes [] r})
  (k:HK.resume) (out:G.receipt) (st:Sim.state{Private.honest r () st}) (store:F.state) (cost:real{0.0R <=. cost}) :
  Lemma (requires (Gen.matches m.parse x y bytes ==> after_reads m r k out store cost))
    (ensures V.score m (Route.tail r out k ()) st store <=. cost) =
  if not (Gen.matches m.parse x y bytes) then reject m x y bytes r out k st else
  let tab,s = st in let p = P.address r.handshake in
  let unpack (h:H.handle{MP.self tab h}) : Lemma (tab h == Some h) = () in
  unpack (P.address r.handshake);
  match (s.stores HS).keys (P.address r.handshake) with | None -> () | Some key ->
    exact m x y bytes r k out tab s key.K.value;
    match next m r bytes tab s key.K.value with
    | None -> () | Some None -> Sc.interrupted_score (Sc.client r) store
    | Some (Some t) ->
      assert (V.run m (Route.tail r out k ()) st == trial r (go m k out t));
      assert (E.run (trial r (go m k out t)) F.step store == E.run (J.fresh (Sc.client r) (J.fresh (Sc.server r)
        (O.Call (F.Read (Sc.client r)) (fun kc -> O.Call (F.Read (Sc.server r)) (fun ks -> go m k out t kc ks))))) F.step store) by (FStar.Tactics.trefl ());
      Sc.ideal_eta (Sc.client r) (Sc.server r) (go m k out t) store;
      eliminate forall st. Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) (go m k out st)) store <=. cost with t
