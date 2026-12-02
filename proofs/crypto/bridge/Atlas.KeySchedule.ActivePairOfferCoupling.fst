module Atlas.KeySchedule.ActivePairOfferCoupling

open FStar.Real
module S = Atlas.KeySchedule.ActivePairOfferSchedule
module P = Atlas.KeySchedule.ActivePairOfferSteps
module W = Atlas.KeySchedule.ActivePairOfferWait
module Wait = Atlas.KeySchedule.ActivePairRefreshWait
module J = Atlas.KeySchedule.ActivePairOfferJournal
module O = Atlas.KeySchedule.ActivePairOfferCursor
module T = Atlas.KeySchedule.ActiveChronology
module C = Atlas.KeySchedule.ActivePairJournalCut
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairStartupCommit
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module CS = TLS13.Spec.StateMachine
module Rd = Atlas.KeySchedule.ActiveClientRecord
module In = Atlas.KeySchedule.ActiveClientIngress
module Rec = TLS13.Record.Spec
module Ser = Atlas.KeySchedule.HelloSerializer
module Frag = Atlas.KeySchedule.ActiveFragment
module B = TLS13.Bytes
module SZ = FStar.SizeT
module RT = TLS13.Crypto.RandomTrace

#set-options "--z3rlimit 40"

noeq type profile = {
  cfg:c:CS.connection_config{c.config_role == CS.ClientEndpoint};
  ser:s:Ser.client_serializer{Ser.client_agrees cfg s};
  network:SZ.t;
  width:nat -> nat;
  parser:p:Frag.parser{Frag.parses 16640 p};
  clear:f:Rd.opener{Rd.opens In.capacity Rec.initial_direction_state f};
  other:f:SZ.t{SZ.v f > 0};
  net:B.bytes;
  app:B.bytes
}

let aligned (p:profile) (v:W.local) (ep:E.local) = P.aligned p.cfg (SZ.v p.network) v ep
let tracked (client:N.sid) (p:profile) (v:W.local) (st:T.state E.local) =
  match C.last client st with | Some (N.Client,_,ep,_) -> aligned p v ep | _ -> False

// A local dispatch law, not an assumption about the adversary or a success probability.
let dispatch (p:profile) (k:N.kernel E.local) =
  forall (phase:O.phase) (ticks:pos) (offer:CS.handshake_start) (ep:E.local)
    (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos). aligned p (P.live phase ticks offer ep) ep ==>
    (let q = P.native p.cfg p.ser p.network phase ticks offer ep p.parser p.clear [] input cap p.width p.other p.net p.app in
     k.drive N.Client ep h input cap work == D.Return q)

let leaf (client:N.sid) (blank:E.local) (z:J.boundary E.local) = Wait.visible client blank (J.project z)
type test = (W.local & Wait.boundary E.local) -> GTot real
type private_test = W.local -> J.boundary E.local -> GTot real

let visit (client:N.sid) (b:N.limits) (k:N.kernel E.local)
  (p:profile) (x:W.local) (stop:private_test)
  (next:(v:W.local{W.rank v.progress < W.rank x.progress} -> nat -> nat -> T.state E.local -> GTot real))
  (z:J.boundary E.local) : GTot real =
  match z with | J.Drive st offered cap gap rest ->
    (match st.world.at client with | Some c ->
      let input = B.take (min offered (B.length c.pending)) c.pending in
      (match W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x with
       | Some (v,_) -> G.expect (T.step b k st (N.Drive client offered cap)) (next v gap rest)
       | None -> stop x z)
     | None -> stop x z)
  | _ -> stop x z

let visible_test (client:N.sid) (blank:E.local) (test:test) (x:W.local) (z:J.boundary E.local) =
  test (x,leaf client blank z)

let at_cut client blank b k p x test = visit client b k p x (visible_test client blank test)

let rec fold (client:N.sid) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:profile) (stop:private_test) (x:W.local) (skip fuel:nat) (st:T.state E.local) : GTot real (decreases W.rank x.progress) =
  G.expect (J.until client b k a skip fuel st) (visit client b k p x stop (fun v g r u -> fold client b k a p stop v g r u))

let score client blank b k a p test = fold client b k a p (visible_test client blank test)

let online (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:profile) (x:W.local) (g r:nat) (u:N.world E.local) =
  W.until client blank b k a p.cfg p.ser (SZ.v p.network) p.width p.clear x g r u

private let rec ext (#s:Type0) (d:D.dist s) (f g:s -> GTot real) :
  Lemma (requires D.supported d (fun z -> f z == g z)) (ensures G.expect d f == G.expect d g) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> ext l f g; ext r f g | _ -> ()

let observed (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:profile) (test:test) (x:W.local) (z:J.boundary E.local) =
  G.expect (S.branch client blank b k a p.cfg p.ser (SZ.v p.network) p.width p.clear x (leaf client blank z)) test

private let selected (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:profile{dispatch p k}) (test:test) (st:T.state E.local{st.world.work_left > 0})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (phase:O.phase) (ticks:pos) (offer:CS.handshake_start{aligned p (P.live phase ticks offer c.local) c.local})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (g r:nat)
  (next:(v:W.local{W.rank v.progress < W.rank (W.Prefix (O.Live phase ticks offer))} -> nat -> nat -> T.state E.local -> GTot real)) :
  Lemma (requires forall (v:W.local{W.rank v.progress < W.rank (W.Prefix (O.Live phase ticks offer))})
    (u:T.state E.local) (w:N.world E.local).
    tracked client p v u /\ I.agrees (Mask.mask client) (Mon.erase u.world) w ==>
    next v g r u == G.expect (online client blank b k a p v g r w) test)
    (ensures (let x = P.live phase ticks offer c.local in let z = J.Drive st offered cap g r in
      at_cut client blank b k p x test next z == observed client blank b k a p test x z)) =
  let x = P.live phase ticks offer c.local in let n = min offered (B.length c.pending) in
  let input = B.take n c.pending in let work = min b.per_drive st.world.work_left in
  let q = P.native p.cfg p.ser p.network phase ticks offer c.local p.parser p.clear [] input cap p.width p.other p.net p.app in
  let act = N.Drive client offered cap in let after = T.driven k st client c n cap work act q in
  assert (k.drive N.Client c.local st.world.rng input cap work == D.Return q);
  T.driven_step b k st client offered cap c;
  assert (T.step b k st act == D.Return after);
  S.driven client blank b k a p.cfg p.ser p.network p.width p.parser p.clear st c phase ticks offer [] p.other p.net p.app offered cap g r;
  let Some (v,op) = W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear input x in
  let u = S.shadow client blank st.world in let cell = Some?.v (u.at client) in
  let w = W.commit b client blank u cell offered cap op in
  assert (tracked client p v after);
  assert (I.agrees (Mask.mask client) (Mon.erase after.world) w);
  assert (next v g r after == G.expect (online client blank b k a p v g r w) test)

private let idle (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:profile) (test:test) (x:W.local)
  (next:(v:W.local{W.rank v.progress < W.rank x.progress} -> nat -> nat -> T.state E.local -> GTot real))
  (z:J.boundary E.local) :
  Lemma (requires J.Drive? z ==> (match x.progress with | W.Prefix (O.Live _ _ _) -> False | _ -> True))
    (ensures at_cut client blank b k p x test next z == observed client blank b k a p test x z) =
  match z with | J.Ended _ | J.Guess _ _ _ -> (match x.progress with | W.Prefix _ | W.Received _ _ _ _ -> ())
  | J.Drive st o cap g r ->
    let shadow = S.shadow client blank st.world in
    (match x.progress with
     | W.Received _ _ _ _ -> (match st.world.at client with | Some _ | None -> ())
     | W.Prefix O.Closed -> (match st.world.at client,shadow.at client with | Some _,Some _ | _,_ -> ()))

private let smaller (n m:nat{n < m}) : Lemma (n << m) = ()

let rec exact (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:profile{dispatch p k}) (test:test) (x:W.local) (skip fuel:nat)
  (st:T.state E.local{tracked client p x st}) (u:N.world E.local{I.agrees (Mask.mask client) (Mon.erase st.world) u}) :
  Lemma (score client blank b k a p test x skip fuel st == G.expect (online client blank b k a p x skip fuel u) test)
    (decreases W.rank x.progress) =
  let d = J.until client b k a skip fuel st in
  let next (v:W.local{W.rank v.progress < W.rank x.progress}) g r w = score client blank b k a p test v g r w in
  let left = at_cut client blank b k p x test next in let right = observed client blank b k a p test x in
  let Some (_,_,ep,_) = C.last client st in
  let sub (v:W.local{W.rank v.progress < W.rank x.progress}) (g r:nat) (st':T.state E.local) (w:N.world E.local) :
    Lemma (tracked client p v st' /\ I.agrees (Mask.mask client) (Mon.erase st'.world) w ==>
      next v g r st' == G.expect (online client blank b k a p v g r w) test) =
    if tracked client p v st' /\ I.agrees (Mask.mask client) (Mon.erase st'.world) w then (
      smaller (W.rank v.progress) (W.rank x.progress);
      exact client blank b k a p test v g r st' w) in
  let ok (z:J.boundary E.local) = match (J.state_at z).world.at client with | None -> False | Some c ->
    c.side == N.Client /\ c.local == ep /\ (J.Drive? z ==> c.live) in
  let one (z:J.boundary E.local) : Lemma (ok z /\ J.holds client st z ==> left z == right z) =
    if ok z /\ J.holds client st z then match z,x.progress with
      | J.Drive at o cap g r,W.Prefix (O.Live phase ticks offer) ->
        let Some c = at.world.at client in
        assert (ep == c.local /\ x == P.live phase ticks offer c.local);
        let sub (v:W.local{W.rank v.progress < W.rank x.progress}) (st':T.state E.local) (w:N.world E.local) :
          Lemma (tracked client p v st' /\ I.agrees (Mask.mask client) (Mon.erase st'.world) w ==>
            next v g r st' == G.expect (online client blank b k a p v g r w) test) =
          sub v g r st' w in
        FStar.Classical.forall_intro_3 sub;
        selected client blank b k a p test at c phase ticks offer o cap g r next
      | _ -> idle client blank b k a p test x next z in
  J.retained client b k a skip fuel st ep; J.frame client b k a skip fuel st;
  FStar.Classical.forall_intro one;
  D.supported_conj d ok (J.holds client st);
  D.supported_mono d (fun z -> ok z /\ J.holds client st z) (fun z -> left z == right z);
  ext d left right;
  assert (score client blank b k a p test x skip fuel st ==
    G.expect (J.until client b k a skip fuel st) (at_cut client blank b k p x test
      (fun v g r u -> score client blank b k a p test v g r u))) by
    (FStar.Tactics.norm [delta_only [`%score;`%at_cut];delta_once [`%fold];iota;zeta]; FStar.Tactics.trefl ());
  assert (score client blank b k a p test x skip fuel st == G.expect d left);
  S.round client blank b k a p.cfg p.ser (SZ.v p.network) p.width p.clear x skip fuel st u test;
  let rec finish (ds:D.dist (J.boundary E.local)) :
    Lemma (G.expect ds right == G.expect ds (fun z -> G.expect
      (S.branch client blank b k a p.cfg p.ser (SZ.v p.network) p.width p.clear x (Wait.visible client blank (J.project z))) test))
    (decreases ds) = match ds with | D.Choice l r | D.Weighted _ l r -> finish l; finish r | _ -> () in
  finish d

module Start = Atlas.KeySchedule.ActivePairStartupGame
module Init = Atlas.KeySchedule.ActiveClientStart
module Focus = Atlas.KeySchedule.ActiveFocusedStartup
module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHelloSampling

let issued (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:profile{dispatch p k}) (test:test) (st:T.state E.local)
  (ticks:pos{SZ.fits ticks}) (ep:Start.endpoint ticks{ep.conn == CS.initial p.cfg})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client /\ c.local == ep})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (skip fuel:nat)
  (f:X.functions{X.realizes f}) (pub:Hello.p256_public_function{Hello.realizes_p256 pub}) (r seed aux:Init.draw) :
  Lemma (let o = Start.issued pub p.cfg r (Focus.pk f seed) aux in
    let x:W.local = {progress=W.Prefix (O.start o ticks);physical=ep.physical;ahead=ep.ahead} in
    let n = min offered (B.length c.pending) in let q = E.retain ep (Init.issue f pub ep.conn ticks n cap r seed aux) in
    let after = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offered cap) q in
    score client blank b k a p test x skip fuel after == G.expect
      (W.wait client blank b k a p.cfg p.ser (SZ.v p.network) ticks p.width p.clear ep.physical ep.ahead
        st.world c offered cap skip fuel o) test) =
  let n = min offered (B.length c.pending) in let q = E.retain ep (Init.issue f pub ep.conn ticks n cap r seed aux) in
  let o = Start.issued pub p.cfg r (Focus.pk f seed) aux in
  let x:W.local = {progress=W.Prefix (O.start o ticks);physical=ep.physical;ahead=ep.ahead} in
  let after = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offered cap) q in
  P.started p.cfg ticks ep f pub r seed aux (SZ.v p.network) n cap;
  Mask.issued b k st client (Mon.erase st.world) blank ticks ep c offered cap f pub r seed aux;
  let u = Mask.commit b client blank (Mon.erase st.world) c offered cap o in
  assert (tracked client p x after);
  exact client blank b k a p test x skip fuel after u
