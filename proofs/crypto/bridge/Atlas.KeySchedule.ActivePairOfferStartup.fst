module Atlas.KeySchedule.ActivePairOfferStartup

open FStar.Real
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module W = Atlas.KeySchedule.ActivePairOfferWait
module V = Atlas.KeySchedule.ActivePairRefreshWait
module O = Atlas.KeySchedule.ActivePairOfferCursor
module Start = Atlas.KeySchedule.ActivePairStartupGame
module Init = Atlas.KeySchedule.ActiveClientStart
module Focus = Atlas.KeySchedule.ActiveFocusedStartup
module DH = Atlas.KeySchedule.ActiveFocusedDH
module Hello = Atlas.KeySchedule.ClientHelloSampling
module R = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module X = Atlas.KeySchedule.X25519
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module S = SSProve.Stopped
module CS = TLS13.Spec.StateMachine
module SZ = FStar.SizeT
module B = TLS13.Bytes

#set-options "--z3rlimit 10"

noeq type cut (client:N.sid) (p:U.profile) = {
  st:T.state E.local;
  ticks:n:pos{SZ.fits n};
  ep:e:Start.endpoint ticks{e.conn == CS.initial p.cfg};
  cell:c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client /\ c.local == ep};
  offered:nat;
  cap:n:nat{n <= st.world.output_left};
  skip:nat;
  fuel:nat
}

let available #client #p (z:cut client p) = min z.offered (B.length z.cell.pending)
let ahead (#client:N.sid) (#p:U.profile) (z:cut client p) :
  v:Atlas.KeySchedule.ActivePairReaderState.pending{v == z.ep.ahead} =
  assert (z.ep.pc == E.Client (Atlas.KeySchedule.ActiveClientClock.Tick z.ticks)); z.ep.ahead
type test = (W.local & V.boundary E.local) -> Tot real

let observe (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:U.profile) (z:cut client p) (f:test) (o:Start.receipt) =
  if N.Output? o.reply then D.expect (W.wait client blank b k a p.cfg p.ser (SZ.v p.network) z.ticks p.width p.clear
    z.ep.physical (ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel o) f else 0.0R

let native (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:U.profile) (z:cut client p) (f:test) (q:N.quantum E.local N.Client (available z) z.cap) : GTot real =
  let x:W.local = {progress=W.Prefix (O.start (Start.project q) z.ticks);physical=z.ep.physical;ahead=ahead z} in
  let after = T.driven k z.st client z.cell (available z) z.cap (min b.per_drive z.st.world.work_left)
    (N.Drive client z.offered z.cap) q in
  U.score client blank b k a p f x z.skip z.fuel after

let exact (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:U.profile{U.dispatch p k}) (z:cut client p) (test:test)
  (f:X.functions{X.realizes f}) (pub:Hello.p256_public_function{Hello.realizes_p256 pub})
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:RT.trace)
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (state:TLS.Components.state) :
  Lemma (let h = RT.public_history history in
    G.expect (E.client_start z.ep policy h f pub (available z) z.cap) (native client blank b k a p z test) ==
    D.expect (S.run (Focus.startup policy h (Start.send pub p.cfg)) (DH.step pr f parse) state)
      (Start.observe (observe client blank b k a p z test))) =
  let h = RT.public_history history in let n = available z in
  let obs = observe client blank b k a p z test in let score = native client blank b k a p z test in
  let pack = E.retain z.ep #n #z.cap in let emit = Init.emit f pub z.ep.conn z.ticks n z.cap in
  let d = Init.sample policy h in let run = Init.run policy h f pub z.ep.conn z.ticks n z.cap in
  let law = E.client_start z.ep policy h f pub n z.cap in
  let ok (q:N.quantum E.local N.Client n z.cap) = score q == Start.score_at #n #z.cap obs q in
  let each (v:Atlas.KeySchedule.ClientStartupSampling.outcome) : Lemma (ok (pack (emit v))) =
    let r,seed,aux = Init.unpack v in
    let o = Start.issued pub p.cfg r (Focus.pk f seed) aux in
    Start.agrees z.ticks z.ep f pub n z.cap r seed aux;
    U.issued client blank b k a p test z.st z.ticks z.ep z.cell z.offered z.cap z.skip z.fuel f pub r seed aux;
    let wait = W.wait client blank b k a p.cfg p.ser (SZ.v p.network) z.ticks p.width p.clear
      z.ep.physical (ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel o in
    D.supported_all wait (fun v -> test v == test v); G.agrees wait test test in
  FStar.Classical.forall_intro each;
  assert (run == D.map (Init.emit f pub z.ep.conn z.ticks n z.cap) (Init.sample policy h));
  let E.Client (Atlas.KeySchedule.ActiveClientClock.Tick ticks) = z.ep.pc in
  assert (ticks == z.ticks);
  assert (law == D.map (E.retain z.ep #n #z.cap) run);
  D.bind_ext d (fun v -> D.Return (Init.emit f pub z.ep.conn z.ticks n z.cap v)) (fun v -> D.Return (emit v));
  D.bind_ext run (fun v -> D.Return (E.retain z.ep #n #z.cap v)) (fun v -> D.Return (pack v));
  D.supported_all d (fun v -> ok (pack (emit v)));
  D.supported_map d emit (fun v -> ok (pack v)); D.supported_map run pack ok;
  G.agrees law score (Start.score_at #n #z.cap obs);
  Start.exact z.ticks z.ep f pub n z.cap pr parse state rng policy history obs

module Online = Atlas.KeySchedule.ActivePairOnlineWait
module Select = Atlas.KeySchedule.ActivePairRefreshSelect
module Ser = Atlas.KeySchedule.HelloSerializer
module Rd = Atlas.KeySchedule.ActiveClientRecord
module In = Atlas.KeySchedule.ActiveClientIngress

let selected_native (#t:Type0) (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:U.profile) (z:cut client p) (policy:R.failure_policy) (finish:W.local -> Select.plan -> GTot (option t))
  (test:option t -> Tot real) (q:N.quantum E.local N.Client (available z) z.cap) : GTot real =
  let o = Start.project q in match o.offer with | None -> test None | Some offer ->
  let x:W.local = {progress=W.Prefix (O.start o z.ticks);physical=z.ep.physical;ahead=ahead z} in
  let after = T.driven k z.st client z.cell (available z) z.cap (min b.per_drive z.st.world.work_left)
    (N.Drive client z.offered z.cap) q in
  U.score client blank b k a p (Online.observe client blank policy offer.start_client_key_share_public finish test) x z.skip z.fuel after

let table_test (#t:Type0) (tab:Start.receipt -> D.dist (option t)) (test:option t -> Tot real) (o:Start.receipt) =
  D.expect (tab o) test

let selected_exact (#t:Type0) (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (p:U.profile{U.dispatch p k /\ p.ser == Ser.client_for p.cfg /\ p.clear == Rd.clear In.capacity})
  (z:cut client p{z.ep.physical == B.empty /\ z.ep.ahead == B.empty})
  (finish:W.local -> Select.plan -> GTot (option t)) (test:option t -> Tot real)
  (f:X.functions{X.realizes f}) (pub:Hello.p256_public_function{Hello.realizes_p256 pub})
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:RT.trace)
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (state:TLS.Components.state) :
  Lemma (let h = RT.public_history history in
    let tab = Online.select client blank b k a p.cfg pub (SZ.v p.network) z.ticks policy p.width z.st.world z.cell
      z.offered z.cap z.skip z.fuel finish in
    G.expect (E.client_start z.ep policy h f pub (available z) z.cap) (selected_native client blank b k a p z policy finish test) ==
    D.expect (S.run (Focus.startup policy h (Start.send pub p.cfg)) (DH.step pr f parse) state)
      (Start.observe (table_test tab test))) =
  let h = RT.public_history history in let n = available z in
  let tab = Online.select client blank b k a p.cfg pub (SZ.v p.network) z.ticks policy p.width z.st.world z.cell
    z.offered z.cap z.skip z.fuel finish in
  let obs = table_test tab test in
  let score = selected_native client blank b k a p z policy finish test in
  let pack = E.retain z.ep #n #z.cap in let emit = Init.emit f pub z.ep.conn z.ticks n z.cap in
  let d = Init.sample policy h in let run = Init.run policy h f pub z.ep.conn z.ticks n z.cap in
  let law = E.client_start z.ep policy h f pub n z.cap in
  let ok (q:N.quantum E.local N.Client n z.cap) = score q == Start.score_at #n #z.cap obs q in
  let each (v:Atlas.KeySchedule.ClientStartupSampling.outcome) : Lemma (ok (pack (emit v))) =
    let r,seed,aux = Init.unpack v in let o = Start.issued pub p.cfg r (Focus.pk f seed) aux in
    Start.agrees z.ticks z.ep f pub n z.cap r seed aux;
    match r,seed,aux with | Some random,Some sk,Some extra ->
      let key = f.public sk in
      let leaf = Online.observe client blank policy key finish test in
      Atlas.KeySchedule.DH.roundtrip key;
      assert (o == Start.issued pub p.cfg (Some random) (Some (Atlas.KeySchedule.DH.encode key)) (Some extra));
      let q = pack (emit v) in assert (Start.project q == o);
      assert ((Some?.v o.offer).start_client_key_share_public == key);
      let wait = W.wait client blank b k a p.cfg p.ser (SZ.v p.network) z.ticks p.width p.clear
        B.empty B.empty z.st.world z.cell z.offered z.cap z.skip z.fuel o in
      U.issued client blank b k a p leaf z.st z.ticks z.ep z.cell z.offered z.cap z.skip z.fuel f pub r seed aux;
      assert (score q == G.expect wait leaf);
      Online.select_score client blank b k a p.cfg pub (SZ.v p.network) z.ticks policy p.width z.st.world z.cell
        z.offered z.cap z.skip z.fuel finish test random key extra;
      assert (G.expect (tab o) test == G.expect wait leaf);
      D.supported_all (tab o) (fun v -> test v == test v); G.agrees (tab o) test test
    | _,_,_ -> assert (tab o == D.Return None) in
  FStar.Classical.forall_intro each;
  assert (run == D.map (Init.emit f pub z.ep.conn z.ticks n z.cap) (Init.sample policy h));
  let E.Client (Atlas.KeySchedule.ActiveClientClock.Tick ticks) = z.ep.pc in
  assert (ticks == z.ticks); assert (law == D.map (E.retain z.ep #n #z.cap) run);
  D.bind_ext d (fun v -> D.Return (Init.emit f pub z.ep.conn z.ticks n z.cap v)) (fun v -> D.Return (emit v));
  D.bind_ext run (fun v -> D.Return (E.retain z.ep #n #z.cap v)) (fun v -> D.Return (pack v));
  D.supported_all d (fun v -> ok (pack (emit v))); D.supported_map d emit (fun v -> ok (pack v)); D.supported_map run pack ok;
  G.agrees law score (Start.score_at #n #z.cap obs);
  Start.exact z.ticks z.ep f pub n z.cap pr parse state rng policy history obs
