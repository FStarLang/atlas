module Atlas.KeySchedule.ActiveClientOnce

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module S = Atlas.KeySchedule.ActiveStartupOrigin
module R = Atlas.KeySchedule.ActiveStartupReplay
module Start = Atlas.KeySchedule.ActiveClientStart
module CK = Atlas.KeySchedule.ActiveClientClock
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module RNG = Atlas.KeySchedule.RandomTrace
module Samp = Atlas.KeySchedule.ClientStartupSampling
module P = Atlas.KeySchedule.ActiveTraceProjection
module C = Atlas.KeySchedule.ActiveClientSession
module Names = Atlas.KeySchedule.ActiveSessionNames
module D = SSProve.Distribution
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes

let started (x:E.local) = Some? (S.stored x.conn)
let once (initial:E.local) (x:E.local) = x == initial \/ started x

let stamp (x:E.local) (#n #cap:nat) (q:N.quantum E.local N.Client n cap) :
  Lemma (requires started x /\ C.action x.conn (P.quantum E.project q)) (ensures started q.local') =
  if not (started q.local') then S.receipt x.conn (P.quantum E.project q)

let startup (ticks:pos) (ep:E.local{R.ready ticks ep}) (policy:RNG.failure_policy)
  (hist:N.rng_history) (f:X.functions) (p:H.p256_public_function) (n cap:nat) :
  Lemma (D.supported (E.client_start ep policy hist f p n cap) (fun q -> q.outcome == N.Running ==> started q.local')) =
  let d = Start.sample policy hist in
  let post (q:N.quantum E.local N.Client n cap) = q.outcome == N.Running ==> started q.local' in
  let before out = post (E.retain ep #n #cap out) in
  let one (o:Samp.outcome) : Lemma (before (Start.emit f p ep.conn ticks n cap o)) =
    let r,sk,aux = Start.unpack o in
    match r,sk,aux with | Some _,Some _,Some _ | _,_,_ -> () in
  FStar.Classical.forall_intro one;
  D.supported_all d (fun o -> before (Start.emit f p ep.conn ticks n cap o));
  D.supported_map (Start.sample policy hist) (Start.emit f p ep.conn ticks n cap) before;
  let raw = Start.run policy hist f p ep.conn ticks n cap in
  assert (D.supported raw before);
  assert (E.client_start ep policy hist f p n cap == D.map (E.retain ep #n #cap) raw);
  D.supported_map raw (E.retain ep #n #cap) post

let initial_drive (k:N.kernel E.local) (ep:E.local) =
  forall hist input cap (work:pos). D.supported (k.drive N.Client ep hist input cap work)
    (fun q -> q.outcome == N.Running ==> once ep q.local')

let exact (k:N.kernel E.local) (ticks:pos) (ep:E.local{R.ready ticks ep}) (policy:RNG.failure_policy)
  (f:X.functions) (p:H.p256_public_function) :
  Lemma (requires forall hist input cap (work:pos). k.drive N.Client ep hist input cap work ==
      E.client_start ep policy hist f p (B.length input) cap)
    (ensures initial_drive k ep) =
  introduce forall hist input cap (work:pos). D.supported (k.drive N.Client ep hist input cap work)
    (fun q -> q.outcome == N.Running ==> once ep q.local')
  with (startup ticks ep policy hist f p (B.length input) cap;
    D.supported_mono (E.client_start ep policy hist f p (B.length input) cap)
      (fun q -> q.outcome == N.Running ==> started q.local') (fun q -> q.outcome == N.Running ==> once ep q.local'))

let stable (k:N.kernel E.local{P.implements k E.project C.contract}) (initial:E.local{initial_drive k initial}) :
  Lemma (Names.stable k N.Client (once initial)) =
  let one (x:E.local) (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
    Lemma (once initial x ==> D.supported (k.drive N.Client x hist input cap work)
      (fun q -> q.outcome == N.Running ==> once initial q.local')) =
    if once initial x /\ ~(x == initial) then (
      let d = k.drive N.Client x hist input cap work in
      let legal (q:N.quantum E.local N.Client (B.length input) cap) =
        C.contract N.Client (E.project x) hist input cap work (P.quantum E.project q) in
      P.implementation_at E.project C.contract k N.Client x hist input cap work;
      let each (q:N.quantum E.local N.Client (B.length input) cap) :
        Lemma (legal q ==> (q.outcome == N.Running ==> once initial q.local')) =
        if legal q then stamp x q in
      FStar.Classical.forall_intro each;
      D.supported_mono d legal (fun q -> q.outcome == N.Running ==> once initial q.local')) in
  introduce forall (x:E.local) hist input cap (work:pos). once initial x ==>
    D.supported (k.drive N.Client x hist input cap work) (fun q -> q.outcome == N.Running ==> once initial q.local')
  with (one x hist input cap work);
  assert (Names.stable k N.Client (once initial)) by (FStar.Tactics.norm [delta_only [`%Names.stable]; iota; zeta]; FStar.Tactics.smt ())

(* ---- The client startup of either build. ---- *)

module StartOffer = Atlas.KeySchedule.ActiveClientStartOffer

let offer_startup (ticks:pos) (ep:E.local{R.offer_ready ticks ep}) (policy:RNG.failure_policy)
  (hist:N.rng_history) (f:X.functions) (p:H.p256_public_function) (n cap:nat) :
  Lemma (D.supported (E.offer_client_start ep policy hist f p n cap) (fun q -> q.outcome == N.Running ==> started q.local')) =
  let d = Start.sample policy hist in
  let post (q:N.quantum E.local N.Client n cap) = q.outcome == N.Running ==> started q.local' in
  let before out = post (E.retain ep #n #cap out) in
  let one (o:Samp.outcome) : Lemma (before (StartOffer.emit f p ep.conn ticks n cap o)) =
    let r,sk,aux,hy = StartOffer.unpack o in
    match r,sk,aux,StartOffer.filler hy with | Some _,Some _,Some _,Some _ | _,_,_,_ -> () in
  FStar.Classical.forall_intro one;
  D.supported_all d (fun o -> before (StartOffer.emit f p ep.conn ticks n cap o));
  D.supported_map (Start.sample policy hist) (StartOffer.emit f p ep.conn ticks n cap) before;
  let raw = StartOffer.run policy hist f p ep.conn ticks n cap in
  assert (D.supported raw before);
  assert (E.offer_client_start ep policy hist f p n cap == D.map (E.retain ep #n #cap) raw);
  D.supported_map raw (E.retain ep #n #cap) post

let offer_exact (k:N.kernel E.local) (ticks:pos) (ep:E.local{R.offer_ready ticks ep}) (policy:RNG.failure_policy)
  (f:X.functions) (p:H.p256_public_function) :
  Lemma (requires forall hist input cap (work:pos). k.drive N.Client ep hist input cap work ==
      E.offer_client_start ep policy hist f p (B.length input) cap)
    (ensures initial_drive k ep) =
  introduce forall hist input cap (work:pos). D.supported (k.drive N.Client ep hist input cap work)
    (fun q -> q.outcome == N.Running ==> once ep q.local')
  with (offer_startup ticks ep policy hist f p (B.length input) cap;
    D.supported_mono (E.offer_client_start ep policy hist f p (B.length input) cap)
      (fun q -> q.outcome == N.Running ==> started q.local') (fun q -> q.outcome == N.Running ==> once ep q.local'))
