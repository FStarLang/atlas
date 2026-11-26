module Atlas.KeySchedule.ActiveOfferBoundaryRoute

module C = Atlas.KeySchedule.ActiveOfferRefreshCommit
module St = Atlas.KeySchedule.ActiveOfferRefreshStamp
module Keys = Atlas.KeySchedule.ActivePairHandshakeKeys
module Sch = Atlas.KeySchedule.ActiveOfferSchedule
module N = Atlas.KeySchedule.ActiveHandshake
module V = Atlas.KeySchedule.ActivePairRefreshWait
module I = Atlas.KeySchedule.ActivePairInterleaving
module L = Atlas.KeySchedule.ActiveBufferedEndpoint
module H = Atlas.KeySchedule.ActivePairHelloGame
module A = Atlas.KeySchedule.Adaptive
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module E = SSProve.Stopped
module D = SSProve.Distribution
module Step = Atlas.KeySchedule.ActiveFocusedDH
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module R = Atlas.KeySchedule.ActiveOfferRefresh
open FStar.Real

type after = St.output -> option (A.answer & A.answer) -> I.boundary L.local -> A.code

let resume client blank b k a (next:after) (miss:St.output -> A.code) (out:St.output)
  (keys:option (A.answer & A.answer)) =
  match C.committed b blank out,snd (fst (fst out)) with
  | Some (w,rem),V.Guessed _ (Some (N.Drive server _ _)) _ ->
    O.bind (O.sample (C.wait client server blank b k a rem w)) (next out keys)
  | _ -> miss out

// Commit the issued handle and read only handshake keys before the scheduler
// runs again. A rejection still resumes with the accounted RNG event.
let ready (go:option (A.answer & A.answer) -> A.code) : Keys.resume =
  fun _ ck sk -> go (Some (ck,sk))

let route client blank b k a d f next miss (out:St.output) =
  let go = resume client blank b k a next miss out in
  match Sch.peer client d f (fst out),snd (fst out) with
  | Some peer,Some receipt -> Keys.route peer receipt (ready go) (go None)
  | _ -> go None

let budget client blank b k a d f next miss (out:St.output)
  (q:nat{Q.bounded (miss out) q /\ (forall keys v. Q.bounded (next out keys v) q)}) :
  Lemma (Q.bounded (route client blank b k a d f next miss out) (q+10)) =
  let go = resume client blank b k a next miss out in
  let each keys : Lemma (Q.bounded (go keys) q) =
    match C.committed b blank out,snd (fst (fst out)) with
    | Some (w,rem),V.Guessed _ (Some (N.Drive server _ _)) _ ->
      let trace = C.wait client server blank b k a rem w in
      Atlas.KeySchedule.ActiveTrafficFinished.no_calls #TLS.Core.request #TLS.Core.response trace;
      Q.bind (O.sample trace) (next out keys) 0 q
    | _ -> () in
  FStar.Classical.forall_intro each;
  match Sch.peer client d f (fst out),snd (fst out) with
  | Some peer,Some receipt -> Keys.route_budget peer receipt (ready go) (go None) q
  | _ -> Q.monotone (go None) q (q+10)

let resumes client server blank b k a (w native:N.world L.local) rem (out:St.output)
  (next:after) miss keys pr x parse db (test:E.result (bool & TLS.Components.state) -> Tot real) :
  Lemma (requires C.committed b blank out == Some (w,rem) /\
      (match snd (fst (fst out)) with | V.Guessed _ (Some (N.Drive i _ _)) _ -> i == server | _ -> False) /\
      I.agrees (Atlas.KeySchedule.ActivePairFlightSuffix.pair client server)
        (Atlas.KeySchedule.ActivePairMonitorErase.erase native) w)
    (ensures D.expect (E.run (resume client blank b k a next miss out keys) (Step.step pr x parse) db) test ==
      D.expect (C.wait client server blank b k a rem native)
        (fun v -> D.expect (E.run (next out keys v) (Step.step pr x parse) db) test)) =
  let V.Guessed _ (Some (N.Drive i _ _)) _ = snd (fst (fst out)) in
  assert (i == server);
  assert (resume client blank b k a next miss out keys == O.bind (O.sample (C.wait client server blank b k a rem w)) (next out keys));
  E.run_sample_bind (C.wait client server blank b k a rem w) (next out keys) (Step.step pr x parse) db test;
  C.interleave client server blank b k a rem native w
    (fun v -> D.expect (E.run (next out keys v) (Step.step pr x parse) db) test)

let bounded_prefix client blank b k a d f next miss (prefix:Step.code St.output)
  (q:nat{Q.bounded prefix 2 /\ (forall out. Q.bounded (miss out) q) /\
    (forall out keys v. Q.bounded (next out keys v) q)}) :
  Lemma (Q.bounded (O.bind prefix (route client blank b k a d f next miss)) (12+q)) =
  let each out : Lemma (Q.bounded (route client blank b k a d f next miss out) (q+10)) =
    budget client blank b k a d f next miss out q in
  FStar.Classical.forall_intro each; Q.bind prefix (route client blank b k a d f next miss) 2 (q+10)

let law client blank b k a d f next miss (prefix:Step.code St.output) pr x parse db
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (paths:D.dist R.path)
  (test:E.result (bool & TLS.Components.state) -> Tot real) :
  Lemma (requires D.equivalent #St.ending (D.map #R.path #St.ending (St.projection client blank x db ()) paths)
    (E.run prefix (Step.step pr x parse) db))
    (ensures (let go = route client blank b k a d f next miss in let step = Step.step pr x parse in
      D.expect (E.run (O.bind prefix go) step db) test ==
      D.expect paths (fun path -> Bind.scored go step test (St.projection client blank x db () path)))) =
  Bind.bound_run prefix (route client blank b k a d f next miss) (Step.step pr x parse) db test;
  Sch.marginal #St.ending (D.map #R.path #St.ending (St.projection client blank x db ()) paths)
    (E.run prefix (Step.step pr x parse) db) (Bind.scored (route client blank b k a d f next miss) (Step.step pr x parse) test);
  D.expect_map_as #R.path #St.ending paths (St.projection client blank x db ())
    (Bind.scored (route client blank b k a d f next miss) (Step.step pr x parse) test)
    (fun path -> Bind.scored (route client blank b k a d f next miss) (Step.step pr x parse) test
      (St.projection client blank x db () path))
