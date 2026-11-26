module Atlas.KeySchedule.ActivePairControllerInterleave

open FStar.Real
module I = Atlas.KeySchedule.ActivePairInterleaving
module S = Atlas.KeySchedule.ActivePairFlightSuffix
module N = Atlas.KeySchedule.ActiveHandshake
module G = Atlas.KeySchedule.ActiveGhostScore
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Mac = Atlas.KeySchedule.ActiveFinished
module C = TLS13.Crypto.Spec
module O = SSProve.Oracle
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

let bind_draw (#a:Type0) (#h:H.handle) (d:D.dist a) (go:a -> R.program h) : R.program h =
  O.bind (O.sample d) go

let rec sampled (#a #st:Type0) (#h:H.handle) (d:D.dist a) (go:a -> R.program h)
  (step:R.handler h st) (s:st) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (R.run (bind_draw d go) step s tag seen ==
    D.expect d (fun z -> R.run (go z) step s tag seen)) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> sampled l go step s tag seen; sampled r go step s tag seen

let red (#local #state:Type0) (client server:N.sid) (blank:local) (resume:I.boundary local -> state) (z:I.boundary local) =
  resume (S.redact client server blank z)

let law (#local #state:Type0)
  (client server:N.sid) (blank:local) (b:N.limits) (k:N.kernel local) (a:N.strategy)
  (fuel:nat) (erased:N.world local) (resume:I.boundary local -> state) =
  D.map (red client server blank resume) (I.until (S.pair client server) b k a fuel erased)

let turn (#local #state:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:local) (b:N.limits) (k:N.kernel local) (a:N.strategy)
  (fuel:nat) (erased:N.world local) (resume:I.boundary local -> state) : T.turn h alg state =
  T.Draw (law client server blank b k a fuel erased resume)

let score (#local #state #st:Type0) (#h:H.handle) (client server:N.sid) (blank:local) (resume:I.boundary local -> state)
  (go:state -> R.program h) (step:R.handler h st) (store:st) (tag:Mac.word -> Mac.word) (seen:list Mac.word)
  (z:I.boundary local) = R.run (go (red client server blank resume z)) step store tag seen

let exact (#local #state #st:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:local) (b:N.limits) (k:N.kernel local) (a:N.strategy)
  (fuel:nat) (native erased:N.world local) (resume:I.boundary local -> state)
  (hash:Atlas.KeySchedule.ActiveCollisionReport.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (go:state -> R.program h) (step:R.handler h st) (store:st) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (requires I.agrees (S.pair client server) native erased)
    (ensures (let op = turn #local #state #h #alg client server blank b k a fuel erased resume in
      R.run (T.advance hash key iv op go) step store tag seen ==
      G.expect (I.until (S.pair client server) b k a fuel native)
        (score client server blank resume go step store tag seen))) =
  let mask = S.pair client server in let d = I.until mask b k a fuel erased in
  let value z = R.run (go z) step store tag seen in
  let obs = score client server blank resume go step store tag seen in
  let draws = law client server blank b k a fuel erased resume in
  let aligned (x y:I.boundary local) : Lemma (I.aligned mask x y ==> obs x == obs y) =
    if I.aligned mask x y then S.same client server blank x y in
  calc (==) {
    R.run (T.advance hash key iv (turn #local #state #h #alg client server blank b k a fuel erased resume) go) step store tag seen;
    == {assert (T.advance hash key iv (turn #local #state #h #alg client server blank b k a fuel erased resume) go ==
      bind_draw (law client server blank b k a fuel erased resume) go) by (FStar.Tactics.trefl ())}
    R.run (bind_draw draws go) step store tag seen;
    == {sampled draws go step store tag seen}
    D.expect draws (fun z -> R.run (go z) step store tag seen);
    == {D.expect_ext draws (fun z -> R.run (go z) step store tag seen) value}
    D.expect draws value;
    == {D.expect_map_as (I.until (S.pair client server) b k a fuel erased) (red client server blank resume) value obs} D.expect d obs;
    == {D.supported_all d (fun z -> obs z == obs z); G.agrees d obs obs} G.expect d obs;
    == {FStar.Classical.forall_intro_2 aligned; I.masked mask b k a fuel native erased obs obs}
    G.expect (I.until mask b k a fuel native) obs;
  }

module Monitor = Atlas.KeySchedule.ActivePairMonitorErase

let clean (#l #s:Type0) (resume:I.boundary l -> s) (z:I.boundary l) = resume (Monitor.boundary z)

let clean_exact (#local #state #st:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:local) (b:N.limits) (k:N.kernel local) (a:N.strategy)
  (fuel:nat) (native erased:N.world local) (resume:I.boundary local -> state)
  (hash:Atlas.KeySchedule.ActiveCollisionReport.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (go:state -> R.program h) (step:R.handler h st) (store:st) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (requires I.agrees (S.pair client server) (Monitor.erase native) erased)
    (ensures (let f = clean resume in let op = turn #local #state #h #alg client server blank b k a fuel erased f in
      R.run (T.advance hash key iv op go) step store tag seen ==
      G.expect (I.until (S.pair client server) b k a fuel native)
        (score client server blank f go step store tag seen))) =
  let f = clean resume in let mask = S.pair client server in let obs = score client server blank f go step store tag seen in
  let each (z t:I.boundary local) : Lemma (Monitor.boundary z == Monitor.boundary t ==> obs z == obs t) =
    if Monitor.boundary z == Monitor.boundary t then Monitor.redacted client server blank z t in
  FStar.Classical.forall_intro_2 each;
  Monitor.until mask b k a fuel native (Monitor.erase native) obs obs;
  exact client server blank b k a fuel (Monitor.erase native) erased f hash key iv go step store tag seen
