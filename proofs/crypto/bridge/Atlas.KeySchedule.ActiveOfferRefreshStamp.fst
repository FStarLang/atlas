module Atlas.KeySchedule.ActiveOfferRefreshStamp

module R = Atlas.KeySchedule.ActiveOfferRefresh
module A = Atlas.KeySchedule.ActiveSharedOffer
module H = Atlas.KeySchedule.ActivePairHelloGame
module F = Atlas.KeySchedule.ActiveFocusedRefresh
module Step = Atlas.KeySchedule.ActiveFocusedDH
module S = Atlas.KeySchedule.ActiveSharedRefresh
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module RNG = Atlas.KeySchedule.RandomTrace
module Init = Atlas.KeySchedule.ActiveClientStart
module Ex = Atlas.KeySchedule.DHExecution
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module DB = TLS.Components
open FStar.Real

// This is RNG accounting for the reduction, not an additional network reply.
type output = R.output & option bool
type ending = E.result (output & DB.state)
let failed (out:A.output) : Step.code output = O.Ret ((out,Some H.failed),Some false)
let sent (out:A.output) (p:R.plan) (x:X.functions) (r:F.nonce) (pk:nat) (_:F.aux) : Step.code output =
  O.Ret ((out,Some (H.finish p.build (H.probe x p.peer) p.room p.cap p.ticks r pk)),Some true)
let proceed (sel:option R.plan) x (policy:RNG.failure_policy) (out:A.output) : Step.code output =
  match sel with | None -> O.Ret ((out,None),None)
  | Some p -> F.refresh (policy p.hist 128) (failed out) (sent out p x)
let follow client d f x policy (out:A.output) = proceed (R.select client d f (snd out)) x policy out
let program client d f x policy (prefix:Step.code A.output) = O.bind prefix (follow client d f x policy)

let bounded client d f x policy (prefix:Step.code A.output) (n:nat{Q.bounded prefix n}) :
  Lemma (Q.bounded (program client d f x policy prefix) (n+1)) =
  let each (out:A.output) : Lemma (Q.bounded (follow client d f x policy out) 1) =
    match R.select client d f (snd out) with | None -> ()
    | Some p -> F.budget (policy p.hist 128) (failed out) (sent out p x) 0 in
  FStar.Classical.forall_intro each; Q.bind prefix (follow client d f x policy) n 1

let stamp (v:R.sampled) = match v with | R.Skipped -> None | R.Attempt _ draw -> Some (Some? draw)
let pack (v:R.sampled) (e:R.ending) : ending = match e with
  | E.Win -> E.Win | E.Normal (out,db) -> E.Normal ((out,stamp v),db)
let replay x out db (v:R.sampled) = pack v (R.replay x out db v)
let projection client blank x db (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:R.path) =
  pack (snd path) (R.projection client blank x db () path)

let turn (sel:option R.plan) x policy pr parse (out:A.output) db (test:ending -> Tot real) :
  Lemma (D.expect (R.draws sel policy) (fun v -> test (replay x out db v)) ==
    D.expect (E.run (proceed sel x policy out) (Step.step pr x parse) db) test) =
  match sel with | None -> () | Some p ->
    let hist = Init.representative p.hist in let rng = RNG.ideal_source policy in let step = Step.step pr x parse in
    let go = sent out p x in let no = failed out in let score = F.draw_value pr x parse db no go test in
    F.measured pr x parse db rng policy hist no go test;
    let each (draw:S.draw) : Lemma (score draw == test (replay x out db (R.Attempt p draw))) =
      match draw with | None -> () | Some v ->
        H.sizes v;
        let seed = H.exponent v in let pk = DH.encode (x.public seed) in
        let r = FStar.Seq.slice v 0 32 in let aux = FStar.Seq.slice v 64 128 in
        assert (go r pk aux == O.Ret ((out,Some (H.finish p.build (H.probe x p.peer) p.room p.cap p.ticks r pk)),Some true));
        assert (S.endpoint x db p.build (H.probe x p.peer) p.room p.cap p.ticks draw ==
          E.Normal (H.finish p.build (H.probe x p.peer) p.room p.cap p.ticks r pk,Ex.written x seed db)) in
    FStar.Classical.forall_intro each;
    D.expect_map_as #S.draw #R.sampled (rng hist 128) (R.Attempt p) (fun v -> test (replay x out db v)) score;
    assert (R.draws (Some p) policy == D.map #S.draw #R.sampled (R.Attempt p)
      (RNG.ideal_source policy (Init.representative p.hist) 128))
      by (FStar.Tactics.norm [delta_only [`%R.draws];iota;zeta]; FStar.Tactics.trefl ())

let composed client blank d f x policy pr parse db (_:unit{not TLS13.KEX.client_offers_hybrid})
  (prefix:Step.code A.output) (prior:D.dist A.path) :
  Lemma (requires D.equivalent #A.ending (D.map #A.path #A.ending (A.core client blank x db ()) prior)
    (E.run prefix (Step.step pr x parse) db))
    (ensures D.equivalent #ending (D.map #R.path #ending (projection client blank x db ()) (R.joint client blank d f policy prior))
      (E.run (program client d f x policy prefix) (Step.step pr x parse) db)) =
  let step = Step.step pr x parse in let go = follow client d f x policy in let visit = R.branch client blank d f policy in
  let one (test:ending -> Tot real) : Lemma (D.expect (D.map #R.path #ending (projection client blank x db ()) (R.joint client blank d f policy prior)) test ==
    D.expect (E.run (program client d f x policy prefix) step db) test) =
    let after = Bind.scored go step test in let eval z = test (projection client blank x db () z) in
    let score z = after (A.core client blank x db () z) in
    let each (z:A.path) : Lemma (D.expect (visit z) eval == score z) =
      let E.Normal (out,pre) = A.core client blank x db () z in let sel = R.select client d f (snd out) in
      turn sel x policy pr parse out pre test;
      D.expect_map_as #R.sampled #R.path (R.draws sel policy) (R.tagged z) eval (fun v -> test (replay x out pre v)) in
    FStar.Classical.forall_intro each; D.expect_ext prior (fun z -> D.expect (visit z) eval) score;
    D.expect_bind #A.path #R.path prior visit eval;
    D.expect_map_as #R.path #ending (R.joint client blank d f policy prior) (projection client blank x db ()) test eval;
    D.expect_map_as #A.path #A.ending prior (A.core client blank x db ()) after score;
    eliminate forall (t:A.ending -> Tot real). D.expect (D.map #A.path #A.ending (A.core client blank x db ()) prior) t ==
      D.expect (E.run prefix (Step.step pr x parse) db) t with after;
    Bind.bound_run prefix go step db test in
  FStar.Classical.forall_intro one
