module Atlas.KeySchedule.ActivePairStartupResidual

open FStar.Real
module A = Atlas.KeySchedule.ActivePairStartupCut
module R = Atlas.KeySchedule.ActivePairOfferResidual
module Reach = Atlas.KeySchedule.ActivePairOfferReach
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module P = Atlas.KeySchedule.ActivePairOfferSteps
module W = Atlas.KeySchedule.ActivePairOfferWait
module O = Atlas.KeySchedule.ActivePairOfferCursor
module Z = Atlas.KeySchedule.ActivePairOfferStartup
module C = Atlas.KeySchedule.ActivePairCut
module G = Atlas.KeySchedule.ActiveGhostScore
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module Start = Atlas.KeySchedule.ActivePairStartupGame
module Init = Atlas.KeySchedule.ActiveClientStart
module H = Atlas.KeySchedule.ActiveCollisionReport
module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHelloSampling
module RNG = Atlas.KeySchedule.RandomTrace
module Names = Atlas.KeySchedule.ActiveSessionNames
module Pos = Atlas.KeySchedule.ActivePairPositions
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Cut = Atlas.KeySchedule.ActiveCut
module L = FStar.List.Tot
module B = TLS13.Bytes
module Samples = Atlas.KeySchedule.ClientStartupSampling
module Ticket = Atlas.KeySchedule.ActivePairOfferTicket
module Journal = Atlas.KeySchedule.ActivePairOfferJournal

#set-options "--z3rlimit 10"

let at_ticket (i:nat) (wire:B.bytes) (test:U.private_test) (x:W.local) (z:Journal.boundary E.local) =
  if Pos.ticket i (Proj.trace E.project (Journal.state_at z).past) = Some wire then test x z else 0.0R

let issued (client:N.sid) (i j:nat) (b:N.limits) (p:U.profile) (k:R.kernel p) (a:N.strategy) (h:H.hash)
  (z:Z.cut client p) (q:N.quantum E.local N.Client (Z.available z) z.cap) =
  let receipt = Start.project q in match receipt.offer with | None -> 0.0R | Some offer ->
  let x:W.local = {progress=W.Prefix (O.start receipt z.ticks);physical=z.ep.physical;ahead=Z.ahead z} in
  let u = T.driven k z.st client z.cell (Z.available z) z.cap (min b.per_drive z.st.world.work_left)
    (N.Drive client z.offered z.cap) q in
  U.fold client b k a p (at_ticket i offer.start_client_key_share_public (R.stop b k a h i j)) x z.skip z.fuel u

let viable (client:N.sid) (i j:nat) (p:U.profile) (k:R.kernel p) (z:Z.cut client p) =
  L.length z.st.past == i /\ i+1+z.skip == j /\ T.invariant k z.st /\ Names.tracks k z.st.world /\ z.st.world.work_left > 0

let rec pull (#s #t:Type0) (d:D.dist s) (f:s -> t) (pred:t -> prop) :
  Lemma (requires D.supported (D.map f d) pred) (ensures D.supported d (fun x -> pred (f x))) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> pull l f pred; pull r f pred | _ -> ()

private let rec equal (#s:Type0) (d:D.dist s) (f g:s -> GTot real) :
  Lemma (requires D.supported d (fun x -> f x == g x)) (ensures G.expect d f == G.expect d g) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> equal l f g; equal r f g | _ -> ()

private let ticket (i:nat) (u:T.state E.local) (client:N.sid) (c:N.cell E.local{c.side == N.Client})
  (input:B.bytes) (cap work:nat) (q:N.quantum E.local N.Client (B.length input) cap)
  (offer:TLS13.Spec.StateMachine.handshake_start{(Start.project q).offer == Some offer}) :
  Lemma (requires i < L.length u.past /\ None? c.local.conn.cs_model.model_handshake.hs_start /\
    Pos.at i (Proj.trace E.project u.past) == Some (Proj.tick E.project (Cut.Ran client c input cap work q)))
    (ensures Ticket.holds i offer.start_client_key_share_public u) =
  let ts = Proj.trace E.project u.past in
  let Some s = q.local'.conn.cs_model.model_handshake.hs_start in
  assert (Pos.start client i ts == Some s);
  assert (Pos.ticket i ts == Some s.start_client_key_share_public)

#push-options "--z3rlimit 40"
let exact (client:N.sid) (i j:nat{i < j}) (b:N.limits) (p:U.profile) (k:R.kernel p) (a:N.strategy) (h:H.hash)
  (z:Z.cut client p{viable client i j p k z})
  (f:X.functions{X.realizes f}) (pub:Hello.p256_public_function{Hello.realizes_p256 pub}) (policy:RNG.failure_policy) :
  Lemma (requires (let n = Z.available z in let w = z.st.world in
    k.drive N.Client z.ep w.rng (B.take n z.cell.pending) z.cap (min b.per_drive w.work_left) ==
      E.client_start z.ep policy w.rng f pub n z.cap))
    (ensures (let st = z.st in
      A.charged b k a h i j (C.Pending st (Some (N.Drive client z.offered z.cap)) z.fuel) ==
      G.expect (E.client_start z.ep policy st.world.rng f pub (Z.available z) z.cap) (issued client i j b p k a h z))) =
  let st = z.st in let w = st.world in let n = Z.available z in let work = min b.per_drive w.work_left in
  let act = N.Drive client z.offered z.cap in let law = E.client_start z.ep policy w.rng f pub n z.cap in
  let before = A.after b k a z.fuel h i j st client z.offered z.cap z.cell in let after = issued client i j b p k a h z in
  let pack = E.retain z.ep #n #z.cap in let emit = Init.emit f pub z.ep.conn z.ticks n z.cap in
  let src = Init.sample policy w.rng in let run = Init.run policy w.rng f pub z.ep.conn z.ticks n z.cap in
  let ok (q:N.quantum E.local N.Client n z.cap) = before q == after q in
  let valid (u:T.state E.local) = T.invariant k u /\ Names.tracks k u.world in
  let state (q:N.quantum E.local N.Client n z.cap) = T.driven k st client z.cell n z.cap work act q in
  let d = T.step b k st act in
  D.supported_mono d (fun u -> T.invariant k st ==> T.invariant k u) (T.invariant k);
  Names.step b k w act; pull d (fun u -> u.T.world) (Names.tracks k);
  D.supported_conj d (T.invariant k) (fun u -> Names.tracks k u.world);
  T.driven_step b k st client z.offered z.cap z.cell;
  assert (d == D.bind law (T.drive_result k st client z.cell n z.cap work act));
  D.bind_ext law (T.drive_result k st client z.cell n z.cap work act) (fun q -> D.Return (state q));
  assert (d == D.map state law);
  pull law state valid;
  let E.Client (Atlas.KeySchedule.ActiveClientClock.Tick ticks) = z.ep.pc in assert (ticks == z.ticks);
  assert (run == D.map (Init.emit f pub z.ep.conn z.ticks n z.cap) src);
  assert (law == D.map (E.retain z.ep #n #z.cap) run);
  D.bind_ext src (fun v -> D.Return (Init.emit f pub z.ep.conn z.ticks n z.cap v)) (fun v -> D.Return (emit v));
  D.bind_ext run (fun v -> D.Return (E.retain z.ep #n #z.cap v)) (fun v -> D.Return (pack v));
  let sample_ok (s:Samples.outcome) : Lemma (let q = pack (emit s) in valid (state q) ==> ok q) =
    let r,x,aux = Init.unpack s in let q = pack (emit s) in let u = state q in
    if valid u then (
      let o = Start.project q in Start.agrees z.ticks z.ep f pub n z.cap r x aux;
      match r,x,aux with | Some _,Some sk,Some _ ->
        let v:W.local = {progress=W.Prefix (O.start o z.ticks);physical=z.ep.physical;ahead=Z.ahead z} in
        P.started p.cfg z.ticks z.ep f pub r x aux (FStar.SizeT.v p.network) n z.cap;
        let t = Cut.Ran client z.cell (B.take n z.cell.pending) z.cap work q in
        Proj.logs E.project st.past;
        assert (Proj.trace E.project u.past == Proj.tick E.project t::Proj.trace E.project st.past);
        assert (Pos.at i (Proj.trace E.project u.past) == Some (Proj.tick E.project t));
        assert (Reach.born client i u /\ U.tracked client p v u);
        assert (R.reachable client i j k p v z.skip u);
        let Some offer = o.offer in let wire = offer.start_client_key_share_public in
        Atlas.KeySchedule.DH.roundtrip (f.public sk);
        ticket i u client z.cell (B.take n z.cell.pending) z.cap work q offer;
        assert (wire == f.public sk /\ Ticket.holds i wire u);
        let stop = R.stop b k a h i j in
        Ticket.fold client i wire b k a p stop (at_ticket i wire stop) v z.skip z.fuel u;
        R.exact client i j b p k a h v z.skip z.fuel u
      | _,_,_ -> assert (None? q.local'.conn.cs_model.model_handshake.hs_start)) in
  FStar.Classical.forall_intro sample_ok;
  let implies (q:N.quantum E.local N.Client n z.cap) = valid (state q) ==> ok q in
  D.supported_all src (fun s -> implies (pack (emit s)));
  D.supported_map src emit (fun v -> implies (pack v)); D.supported_map run pack implies;
  D.supported_conj law (fun q -> valid (state q)) implies;
  D.supported_mono law (fun q -> valid (state q) /\ implies q) ok;
  equal law before after
#pop-options
