module Atlas.KeySchedule.ActiveSharedWait

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module W = Atlas.KeySchedule.ActivePairRefreshWait
module Z = Atlas.KeySchedule.ActivePairOfferJournal
module C = Atlas.KeySchedule.ActivePairStartupCommit
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module I = Atlas.KeySchedule.ActivePairInterleaving
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Start = Atlas.KeySchedule.ActivePairStartupGame
module F = Atlas.KeySchedule.ActiveFocusedStartup
module Focus = Atlas.KeySchedule.ActiveFocusedDH
module CS = TLS13.Spec.StateMachine
module Init = Atlas.KeySchedule.ActiveClientStart
module J = Atlas.KeySchedule.ActiveSharedStartup
module P = Atlas.KeySchedule.ClientHelloSampling
module X = Atlas.KeySchedule.X25519
module Local = Atlas.KeySchedule.ActiveBufferedEndpoint
module Cut = Atlas.KeySchedule.ActivePairOfferStartup
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module S = Atlas.KeySchedule.ClientStartupSampling
module RNG = Atlas.KeySchedule.RandomTrace
module DB = TLS.Components
module Q = SSProve.QueryBound

let seen (#s:Type0) (client:N.sid) (blank:s) (z:Z.boundary s) = W.visible client blank (Z.project z)

private let mean (#s:Type0) (d:D.dist s) (f:s -> Tot real) : Lemma (G.expect d f == D.expect d f) =
  D.supported_all d (fun x -> f x == f x); G.agrees d f f

let visible (#s:Type0) (client:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) (u:N.world s{I.agrees (C.mask client) (Mon.erase st.world) u})
  (test:W.boundary s -> Tot real) :
  Lemma (D.expect (Z.until client b k a skip fuel st) (fun z -> test (seen client blank z)) ==
    D.expect (W.until client b k a skip fuel u) (fun z -> test (W.visible client blank z))) =
  let left = Z.until client b k a skip fuel st in
  let obs z = test (W.visible client blank z) in
  Z.exact client b k a skip fuel st;
  D.expect_map_as left Z.project obs (fun z -> test (seen client blank z));
  W.observed client blank b k a skip fuel st.world u test;
  mean (W.until client b k a skip fuel st.world) obs; mean (W.until client b k a skip fuel u) obs

type output = Start.receipt & W.boundary Local.local
type ending = E.result (output & DB.state)
type path = S.outcome & Z.boundary Local.local
let tagged (v:S.outcome) (cut:Z.boundary Local.local) : path = v,cut
let report (client:N.sid) (blank:Local.local) (o:Start.receipt) (cut:W.boundary Local.local) : output =
  o,W.visible client blank cut

let shadow (client:N.sid) (blank:Local.local) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy)
  (w:N.world Local.local) (c:N.cell Local.local) (offered:nat) (cap:nat{cap <= w.output_left}) (skip fuel:nat)
  (o:Start.receipt) : D.dist output =
  if N.Output? o.reply then
    let u = C.commit b client blank w c offered cap o in
    D.map #(W.boundary Local.local) #output (report client blank o) (W.until client b k a skip fuel u)
  else D.Abort

let program (cfg:CS.connection_config) (p:P.p256_public_function) (policy:RNG.failure_policy) (h:N.rng_history)
  (wait:Start.receipt -> D.dist output) : Focus.code output =
  F.startup policy h (fun r pk aux -> O.sample (wait (Start.issued p cfg r pk aux)))

let bounded (cfg:CS.connection_config) (p:P.p256_public_function) (policy:RNG.failure_policy) (h:N.rng_history)
  (wait:Start.receipt -> D.dist output) : Lemma (Q.bounded (program cfg p policy h wait) 1) =
  introduce forall r pk aux. Q.bounded (O.sample #TLS.Core.request #TLS.Core.response (wait (Start.issued p cfg r pk aux))) 0
    with (Atlas.KeySchedule.ActiveTrafficFinished.no_calls #TLS.Core.request #TLS.Core.response (wait (Start.issued p cfg r pk aux)));
  F.budget policy h (fun r pk aux -> O.sample (wait (Start.issued p cfg r pk aux))) 0

let after (#client:N.sid) (#profile:U.profile) (b:N.limits) (k:N.kernel Local.local) (z:Cut.cut client profile)
  (f:X.functions) (p:P.p256_public_function) (v:S.outcome) : T.state Local.local =
  T.driven k z.st client z.cell (Cut.available z) z.cap (min b.per_drive z.st.world.work_left)
    (N.Drive client z.offered z.cap) (J.quantum z.ticks z.ep f p (Cut.available z) z.cap v)

let branch (#client:N.sid) (#profile:U.profile) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy) (z:Cut.cut client profile)
  (f:X.functions) (p:P.p256_public_function) (v:S.outcome) =
  D.map #(Z.boundary Local.local) #path (tagged v) (Z.until client b k a z.skip z.fuel (after b k z f p v))

let joint (#client:N.sid) (#profile:U.profile) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy) (z:Cut.cut client profile)
  (f:X.functions) (p:P.p256_public_function) (policy:RNG.failure_policy) : D.dist path =
  D.bind #S.outcome #path (Init.sample policy z.st.world.rng) (branch b k a z f p)

let core (client:N.sid) (blank:Local.local) (cfg:CS.connection_config) (f:X.functions) (p:P.p256_public_function)
  (db:DB.state) (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:path) : ending =
  let v,z = path in let r,x,aux = Init.unpack v in
  E.Normal ((Start.issued p cfg r (F.pk f x) aux,seen client blank z),F.state f db x)

let interleaved (client:N.sid) (blank:Local.local) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy)
  (#profile:U.profile) (z:Cut.cut client profile) (f:X.functions) (p:P.p256_public_function)
  (policy:RNG.failure_policy) (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:DB.state) :
  Lemma (let cfg = z.ep.conn.cs_model.model_config in let h = z.st.world.rng in
    let wait = shadow client blank b k a (Mon.erase z.st.world) z.cell z.offered z.cap z.skip z.fuel in
    D.equivalent #ending (D.map #path #ending (core client blank cfg f p db ()) (joint b k a z f p policy))
      (E.run (program cfg p policy h wait) (Focus.step pr f parse) db)) =
  let cfg = z.ep.conn.cs_model.model_config in let h = z.st.world.rng in let w = Mon.erase z.st.world in
  let wait = shadow client blank b k a w z.cell z.offered z.cap z.skip z.fuel in
  let k' r pk aux : Focus.code output = O.sample (wait (Start.issued p cfg r pk aux)) in
  let rhs = E.run (program cfg p policy h wait) (Focus.step pr f parse) db in
  let pair = branch b k a z f p in
  let project = core client blank cfg f p db () in
  let one (test:ending -> Tot real) : Lemma (D.expect #ending (D.map #path #ending (core client blank z.ep.conn.cs_model.model_config f p db ()) (joint b k a z f p policy)) test ==
    D.expect #ending (E.run (program z.ep.conn.cs_model.model_config p policy z.st.world.rng
      (shadow client blank b k a (Mon.erase z.st.world) z.cell z.offered z.cap z.skip z.fuel)) (Focus.step pr f parse) db) test) =
    let eval (path:path) = test (project path) in
    let score v = D.expect (pair v) eval in
    let leaf (r x aux:F.draw) : Lemma (let v = S.observed (S.classical_samples r x aux) in
      score v == D.expect (E.run (k' r (F.pk f x) aux) (Focus.step pr f parse) (F.state f db x)) test) =
      let v = S.observed (S.classical_samples r x aux) in let st = after b k z f p v in
      let o = Start.issued p cfg r (F.pk f x) aux in let db' = F.state f db x in
      assert (Init.unpack v == (r,x,aux));
      C.issued b k z.st client w blank z.ticks z.ep z.cell z.offered z.cap f p r x aux;
      let u = C.commit b client blank w z.cell z.offered z.cap o in
      let obs (cut:W.boundary Local.local) = test (E.Normal ((o,cut),db')) in
      assert (pair v == D.map #(Z.boundary Local.local) #path (tagged v) (Z.until client b k a z.skip z.fuel st));
      assert (wait o == D.map #(W.boundary Local.local) #output (report client blank o) (W.until client b k a z.skip z.fuel u));
      visible client blank b k a z.skip z.fuel st u obs;
      D.expect_map_as #(Z.boundary Local.local) #path (Z.until client b k a z.skip z.fuel st) (tagged v) eval (fun cut -> obs (seen client blank cut));
      D.expect_map_as #(W.boundary Local.local) #output (W.until client b k a z.skip z.fuel u) (report client blank o)
        (fun out -> test (E.Normal (out,db'))) (fun cut -> obs (W.visible client blank cut));
      E.run_sample (wait o) (Focus.step pr f parse) db' test;
      assert (score v == D.expect (wait o) (fun out -> test (E.Normal (out,db')))) in
    FStar.Classical.forall_intro_3 leaf;
    let hist = Init.representative h in
    F.exact pr f parse db (RNG.ideal_source policy) policy hist k' test score;
    Init.sampling (RNG.ideal_source policy) policy hist;
    eliminate forall t. D.expect (S.run (RNG.ideal_source policy) hist) t == D.expect (Init.sample policy h) t with score;
    D.expect_bind #S.outcome #path (Init.sample policy h) pair eval;
    assert (D.expect (joint b k a z f p policy) eval == D.expect (Init.sample policy h) score);
    assert (rhs == E.run (F.startup policy h k') (Focus.step pr f parse) db);
    D.expect_map_as #path #ending (joint b k a z f p policy) (core client blank z.ep.conn.cs_model.model_config f p db ()) test eval in
  FStar.Classical.forall_intro one

let rec flatten (#s #t #u:Type0) (d:D.dist s) (p:s -> t) (k:t -> D.dist u) :
  Lemma (D.bind (D.map p d) k == D.bind d (fun x -> k (p x))) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> flatten l p k; flatten r p k | _ -> ()

let resumed (client:N.sid) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy) (path:path) : D.dist (T.state Local.local) =
  Z.resume client b k a (snd path)

let native (#client:N.sid) (#profile:U.profile) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy)
  (z:Cut.cut client profile) (f:X.functions) (p:P.p256_public_function) (policy:RNG.failure_policy) :
  Lemma (requires D.map #S.outcome #(T.state Local.local) (after b k z f p) (Init.sample policy z.st.world.rng) ==
      T.step b k z.st (N.Drive client z.offered z.cap))
    (ensures D.bind #path #(T.state Local.local) (joint b k a z f p policy) (resumed client b k a) ==
      D.bind #(T.state Local.local) #(T.state Local.local) (T.step b k z.st (N.Drive client z.offered z.cap)) (T.run b k a z.fuel)) =
  let finish = resumed client b k a in
  let next = after b k z f p in let run = T.run b k a z.fuel in let d = Init.sample policy z.st.world.rng in
  let each (v:S.outcome) : Lemma (D.bind (branch b k a z f p v) finish == run (next v)) =
    let st = next v in let wait = Z.until client b k a z.skip z.fuel st in
    flatten wait (tagged v) finish;
    D.bind_ext wait (fun cut -> finish (tagged v cut)) (Z.resume client b k a);
    Z.exact client b k a z.skip z.fuel st in
  FStar.Classical.forall_intro each;
  D.bind_assoc d (branch b k a z f p) finish;
  D.bind_ext d (fun v -> D.bind (branch b k a z f p v) finish) (fun v -> run (next v));
  flatten #S.outcome #(T.state Local.local) #(T.state Local.local) d next run;
  assert (D.bind #path #(T.state Local.local) (joint b k a z f p policy) finish ==
    D.bind #S.outcome #(T.state Local.local) d (fun v -> run (next v)));
  flatten #S.outcome #(T.state Local.local) #(T.state Local.local) (Init.sample policy z.st.world.rng) (after b k z f p) (T.run b k a z.fuel);
  D.bind_ext #S.outcome #(T.state Local.local) (Init.sample policy z.st.world.rng)
    (fun v -> run (next v)) (fun v -> T.run b k a z.fuel (after b k z f p v))

module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module DH = Atlas.KeySchedule.DH

let occupied (f:X.functions) (out:ending) = match out with
  | E.Win -> False
  | E.Normal ((o,_),db) -> match o.offer with
    | None -> True
    | Some v -> Slot.slot f db (DH.encode v.start_client_key_share_public)

let residency (client:N.sid) (blank:Local.local) (b:N.limits) (k:N.kernel Local.local) (a:N.strategy)
  (#profile:U.profile) (z:Cut.cut client profile) (f:X.functions) (p:P.p256_public_function)
  (policy:RNG.failure_policy) (db:DB.state) :
  Lemma (D.supported (joint b k a z f p policy) (fun path ->
    occupied f (core client blank z.ep.conn.cs_model.model_config f p db () path))) =
  let one (path:path) : Lemma (occupied f (core client blank z.ep.conn.cs_model.model_config f p db () path)) =
    let v,_ = path in
    J.observed z.ticks z.ep f p (Cut.available z) z.cap db v;
    let r,x,aux = Init.unpack v in
    Start.agrees z.ticks z.ep f p (Cut.available z) z.cap r x aux in
  FStar.Classical.forall_intro one;
  D.supported_all (joint b k a z f p policy) (fun path -> occupied f (core client blank z.ep.conn.cs_model.model_config f p db () path))
