module Atlas.KeySchedule.ActiveOfferIdealPrefix

open FStar.Real
module A = Atlas.KeySchedule.ActiveFocusedDH
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module M = Atlas.KeySchedule.DHExecution
module DH = Atlas.KeySchedule.DH
module U = Atlas.KeySchedule.Entropy
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Access = SSProve.Access
module Core = TLS.Core
module DB = TLS.Components
module F = TLS.OutputFunctionality
module Start = Atlas.KeySchedule.ActiveFocusedStartup
module Ref = Atlas.KeySchedule.ActiveFocusedRefresh
module Offer = Atlas.KeySchedule.ActiveSharedOffer
module Stamp = Atlas.KeySchedule.ActiveOfferRefreshStamp
module R = Atlas.KeySchedule.ActiveOfferRefresh
module Init = Atlas.KeySchedule.ActivePairStartupGame
module Sim = Atlas.KeySchedule.ActivePairAdaptiveBind

let generates (q:Core.request) = match q with | Core.Generate g -> g = DH.group_id | _ -> false

let observation (#a:Type0) (m:V.model) (k:a -> A.code bool) tab store (z:E.result (a & DB.state)) =
  match z with | E.Win -> 0.0R | E.Normal (v,s) -> V.score m (k v) (tab,s) store

private let call_bind (#a:Type0) (q:Core.request) (next:Core.response q -> A.code a) (k:a -> A.code bool) :
  Lemma (O.bind (O.Call q next) k == O.Call q (fun v -> O.bind (next v) k)) =
  assert (O.bind (O.Call q next) k == O.Call q (fun v -> O.bind (next v) k)) by (FStar.Tactics.trefl ())

private let gen_step (#a:Type0) (m:V.model) (next:nat -> A.code a) (k:a -> A.code bool)
  tab s store :
  Lemma (requires forall seed. V.score m (O.bind (next (DH.encode (m.f.public seed))) k) (tab,M.written m.f seed s) store ==
    D.expect (E.run (next (DH.encode (m.f.public seed))) (A.step m.pr m.f m.parse) (M.written m.f seed s)) (observation m k tab store))
    (ensures V.score m (O.bind (O.Call (Core.Generate DH.group_id) next) k) (tab,s) store ==
      D.expect (E.run (O.Call (Core.Generate DH.group_id) next) (A.step m.pr m.f m.parse) s) (observation m k tab store)) =
  [@@FStar.Attributes.inline_let_vc] let after (v:nat) : A.code bool = O.bind (next v) k in let obs = observation m k tab store in
  call_bind (Core.Generate DH.group_id) next k;
  V.gen m after tab s store;
  A.generate m.pr m.f m.parse s next obs;
  D.expect_ext (U.sample 32)
    (fun seed -> V.score m (after (DH.encode (m.f.public seed))) (tab,M.written m.f seed s) store)
    (fun seed -> D.expect (E.run (next (DH.encode (m.f.public seed))) (A.step m.pr m.f m.parse) (M.written m.f seed s)) obs);
  calc (==) {
    V.score m (O.bind (O.Call (Core.Generate DH.group_id) next) k) (tab,s) store;
    == { assert (V.score m (O.bind (O.Call (Core.Generate DH.group_id) next) k) (tab,s) store ==
      V.score m (O.Call (Core.Generate DH.group_id) after) (tab,s) store) by (FStar.Tactics.trefl ()) }
      V.score m (O.Call (Core.Generate DH.group_id) after) (tab,s) store;
    == { } D.expect (U.sample 32) (fun seed -> V.score m (after (DH.encode (m.f.public seed))) (tab,M.written m.f seed s) store);
    == { } D.expect (U.sample 32) (fun seed -> D.expect (E.run (next (DH.encode (m.f.public seed))) (A.step m.pr m.f m.parse) (M.written m.f seed s)) obs);
    == { } D.expect (E.run (O.Call (Core.Generate DH.group_id) next) (A.step m.pr m.f m.parse) s) obs;
  }

// During Generate the mapping table and output functionality are untouched.
// Thus the exact real marginal can be tested by an arbitrary ideal suffix.
let rec prefix (#a:Type0) (m:V.model) (p:A.code a{Access.uses p generates}) (k:a -> A.code bool)
  (tab:TLS.Mapping.table) (s:DB.state) (store:F.state) :
  Lemma (ensures V.score m (O.bind p k) (tab,s) store ==
    D.expect (E.run p (A.step m.pr m.f m.parse) s) (observation m k tab store)) (decreases p) =
  let step = A.step m.pr m.f m.parse in let obs = observation m k tab store in
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r ->
    prefix m l k tab s store; prefix m r k tab s store;
    Sim.joint m (O.bind p k) (tab,s) store; Sim.joint m (O.bind l k) (tab,s) store; Sim.joint m (O.bind r k) (tab,s) store
  | O.Choose w l r ->
    prefix m l k tab s store; prefix m r k tab s store;
    V.choice m w (O.bind l k) (O.bind r k) (tab,s) store
  | O.Call (Core.Generate group) next ->
    assert (group == DH.group_id);
    let after v = O.bind (next v) k in
    let lhs seed = V.score m (after (DH.encode (m.f.public seed))) (tab,M.written m.f seed s) store in
    let rhs seed = D.expect (E.run (next (DH.encode (m.f.public seed))) step (M.written m.f seed s)) obs in
    let one seed : Lemma (lhs seed == rhs seed) =
      eliminate forall v. Access.uses (next v) generates with (DH.encode (m.f.public seed));
      prefix m (next (DH.encode (m.f.public seed))) k tab (M.written m.f seed s) store in
    FStar.Classical.forall_intro one;
    gen_step m next k tab s store

private let samples (#a #b:Type0) (law:D.dist a) (k:a -> A.code b) :
  Lemma (requires forall v. Access.uses (k v) generates) (ensures Access.uses (O.bind (O.sample law) k) generates) =
  Access.sample #Core.request #a #Core.response law generates;
  Access.bind (O.sample law) k generates

private let start_access (#a:Type0) policy h (k:Start.next a) :
  Lemma (requires forall r pk aux. Access.uses (k r pk aux) generates)
    (ensures Access.uses (Start.startup policy h k) generates) =
  let second r : Lemma (Access.uses (Start.second policy h k r) generates) =
    let hs = Start.extend h (Some? r) in
    let third pk : Lemma (Access.uses (Start.third policy hs k r pk) generates) =
      introduce forall aux. Access.uses (k r pk aux) generates with
        (eliminate forall r pk aux. Access.uses (k r pk aux) generates with r pk aux);
      samples (Start.coins policy (Start.extend hs (Some? pk))) (k r pk) in
    third None; Access.call (Core.Generate DH.group_id) (Start.generated policy hs k r) generates (fun pk -> third (Some pk)) in
  FStar.Classical.forall_intro second; samples (Start.coins policy h) (Start.second policy h k)

private let refresh_access x policy (out:Offer.output) (p:R.plan) :
  Lemma (Access.uses (Stamp.proceed (Some p) x policy out) generates) =
  let k = Stamp.sent out p x in
  let fresh r : Lemma (Access.uses (Ref.fresh k r) generates) =
    let tail pk : Lemma (Access.uses (Ref.tail k r pk) generates) =
      introduce forall aux. Access.uses (k r pk aux) generates with (); samples (U.sample 64) (k r pk) in
    Access.call (Core.Generate DH.group_id) (Ref.tail k r) generates tail in
  FStar.Classical.forall_intro fresh; samples (U.sample 32) (Ref.fresh k)

let program client d codec x cfg pub policy hist wait :
  Lemma (Access.uses (Stamp.program client d codec x policy (Offer.program cfg pub policy hist wait)) generates) =
  let k r pk aux : A.code Offer.output = O.sample (wait (Init.issued pub cfg r pk aux)) in
  introduce forall r pk aux. Access.uses (k r pk aux) generates with
    (Access.sample #Core.request #Offer.output #Core.response (wait (Init.issued pub cfg r pk aux)) generates);
  start_access policy hist k;
  let follow out : Lemma (Access.uses (Stamp.follow client d codec x policy out) generates) =
    match R.select client d codec (snd out) with | None -> () | Some p -> refresh_access x policy out p in
  FStar.Classical.forall_intro follow;
  Access.bind (Offer.program cfg pub policy hist wait) (Stamp.follow client d codec x policy) generates

module Public = Atlas.KeySchedule.ActiveOfferPublicPeer
module Schedule = Atlas.KeySchedule.ActiveOfferSchedule

let projected (m:V.model) client blank d codec cfg pub policy hist wait (_:unit{not TLS13.KEX.client_offers_hybrid})
  (prior:D.dist Offer.path) (go:Stamp.output -> A.code bool) (cost:real{0.0R <=. cost}) :
  Lemma (requires (let law = R.joint client blank d codec policy prior in
    let proj = Stamp.projection client blank m.f DB.initial () in
    let start = Offer.program cfg pub policy hist wait in
    D.equivalent #Stamp.ending (D.map #R.path #Stamp.ending proj law)
      (E.run (Stamp.program client d codec m.f policy start) (A.step m.pr m.f m.parse) DB.initial) /\
    D.supported prior (Public.from_start m.f ()) /\
    (forall t. Public.from_start m.f () (fst t) /\ R.selected_on client blank d codec t ==>
      observation m go TLS.Mapping.initial F.initial (proj t) <=. cost)))
    (ensures V.score m (O.bind (Stamp.program client d codec m.f policy (Offer.program cfg pub policy hist wait)) go)
      (TLS.Mapping.initial,DB.initial) F.initial <=. cost) =
  [@@FStar.Attributes.inline_let_vc] let start = Offer.program cfg pub policy hist wait in
  [@@FStar.Attributes.inline_let_vc] let p = Stamp.program client d codec m.f policy start in
  [@@FStar.Attributes.inline_let_vc] let law = R.joint client blank d codec policy prior in
  [@@FStar.Attributes.inline_let_vc] let proj = Stamp.projection client blank m.f DB.initial () in
  let obs = observation m go TLS.Mapping.initial F.initial in let score t = obs (proj t) in
  let old = Public.from_start m.f () in let keep (t:R.path) = old (fst t) in let sel = R.selected_on client blank d codec in
  let branch = R.branch client blank d codec policy in
  let each (t:Offer.path{old t}) : Lemma (D.supported (branch t) keep) =
    let draws = R.draws (R.select client d codec (snd (Offer.report client blank (snd t)))) policy in
    D.supported_all draws (fun v -> keep (R.tagged t v)); D.supported_map draws (R.tagged t) keep in
  FStar.Classical.forall_intro each;
  D.supported_mono prior old (fun t -> D.supported (branch t) keep); D.supported_bind prior branch keep;
  R.selection client blank d codec policy prior; D.supported_conj law keep sel;
  D.supported_mono law (fun t -> keep t /\ sel t) (fun t -> score t <=. cost); V.upper law score cost;
  program client d codec m.f cfg pub policy hist wait;
  prefix m p go TLS.Mapping.initial DB.initial F.initial;
  Schedule.marginal #Stamp.ending (D.map #R.path #Stamp.ending proj law) (E.run p (A.step m.pr m.f m.parse) DB.initial) obs;
  D.expect_map_as #R.path #Stamp.ending law proj obs score
