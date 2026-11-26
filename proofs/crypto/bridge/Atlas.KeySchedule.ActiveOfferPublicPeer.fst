module Atlas.KeySchedule.ActiveOfferPublicPeer

module W = Atlas.KeySchedule.ActivePairOfferWait
module C = Atlas.KeySchedule.ActivePairOfferCursor
module V = Atlas.KeySchedule.ActivePairRefreshWait
module Input = Atlas.KeySchedule.ActivePairOfferRead
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module Init = Atlas.KeySchedule.ActivePairStartupGame
module Stamp = Atlas.KeySchedule.ActiveOfferRefreshStamp
module R = Atlas.KeySchedule.ActiveOfferRefresh

// A closed cursor has forgotten the offer; no public drive can replace it.
let share (pc:W.progress) = match pc with
  | W.Prefix (C.Live _ _ offer) | W.Received _ _ _ offer -> Some offer.start_client_key_share_public
  | W.Prefix C.Closed -> None

let retains (original:option TLS13.Crypto.Spec.x25519_public) (pc:W.progress) = None? (share pc) \/ share pc == original

private let read phase (offer:CS.handshake_start) ticks (out:Input.result{Input.bounded ticks out}) :
  Lemma (retains (Some offer.start_client_key_share_public) (W.after_read phase offer ticks out)) =
  match out.pc,out.step with | _,Input.Again | _,Input.Peer _ _ | _,_ -> ()

private let turn cfg ser net cap width opener input (v:W.local) original :
  Lemma (requires retains original v.progress)
    (ensures (match W.turn cfg ser net cap width opener input v with | None -> True | Some (u,_) -> retains original u.progress)) =
  match v.progress with | W.Received _ _ _ _ | W.Prefix C.Closed -> ()
  | W.Prefix (C.Live phase ticks offer) ->
    match phase with
    | C.ReadBeforeOffer | C.ReadHello _ ->
      let _,out = Input.receive cfg phase offer ticks v.physical v.ahead input width opener in read phase offer ticks out
    | C.StartupDrain | C.OfferDrain _ -> if ticks = 1 then () else ()
    | C.Probe _ -> ()
    | C.OfferWrite -> if net >= 1766 then (
      let v = Atlas.KeySchedule.ActivePairOfferWrite.send cfg ser offer ticks net cap in match v.pc,v.transcript with
      | _,Some _ | _,None -> ())

let rec until (#s:Type0) client (blank:s) b k a cfg ser net width opener original
  (v:W.local{retains original v.progress}) gap fuel world :
  Lemma (ensures D.supported (W.until client blank b k a cfg ser net width opener v gap fuel world)
    (fun p -> retains original (fst p).progress)) (decreases W.rank v.progress) =
  [@@FStar.Attributes.inline_let_vc] let ok (p:W.local & V.boundary s) = retains original (fst p).progress in
  [@@FStar.Attributes.inline_let_vc] let next (u:W.local{W.rank u.progress < W.rank v.progress}) g r w = W.until client blank b k a cfg ser net width opener u g r w in
  [@@FStar.Attributes.inline_let_vc] let route z = W.on_cut client blank b cfg ser net width opener v next z in
  let one (raw:V.boundary s) : Lemma (D.supported (route (V.visible client blank raw)) ok) =
    let z = V.visible client blank raw in match v.progress,z with
    | W.Prefix _,V.ClientDrive w o cap g r ->
      (match w.at client with | None -> () | Some cell ->
        if cell.live && cell.side = N.Client && cap <= w.output_left && w.work_left > 0 then (
          let input = B.take (min o (B.length cell.pending)) cell.pending in
          turn cfg ser net cap width opener input v original;
          match W.turn cfg ser net cap width opener input v with | None -> () | Some (u,e) ->
            until client blank b k a cfg ser net width opener original u g r (W.commit b client blank w cell o cap e)))
    | _ -> () in
  FStar.Classical.forall_intro one;
  let law = V.until client b k a gap fuel world in
  D.supported_all law (fun raw -> D.supported (route (V.visible client blank raw)) ok);
  D.supported_bind law (fun raw -> route (V.visible client blank raw)) ok;
  assert (W.until client blank b k a cfg ser net width opener v gap fuel world ==
    D.bind (V.until client b k a gap fuel world) (fun raw -> W.on_cut client blank b cfg ser net width opener v
      (fun u g r w -> W.until client blank b k a cfg ser net width opener u g r w) (V.visible client blank raw))) by
    (FStar.Tactics.norm [delta_once [`%W.until]; iota; zeta]; FStar.Tactics.trefl ())

let matches client d codec (stamp:Stamp.output) : bool =
  let ((prior,z),_),_ = stamp in
  match share prior.progress,R.select client d codec z with
  | Some key,Some p -> key = p.R.peer
  | _ -> false

module A = Atlas.KeySchedule.ActiveSharedOffer
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module DH = Atlas.KeySchedule.DH
module F = Atlas.KeySchedule.ActiveFocusedStartup
module P = Atlas.KeySchedule.ClientHelloSampling
module SZ = FStar.SizeT

let generated (pk:option nat) = match pk with | None -> None | Some y -> Some (DH.decode y)
let retained pk (out:A.output) = retains (generated pk) (fst out).progress

private let transport (#s:Type0) (d e:D.dist s{d == e}) (p:s -> prop) :
  Lemma (requires D.supported d p) (ensures D.supported e p) = ()

let shadow client blank (b:N.limits) k a (pf:U.profile) ticks physical ahead
  (world:N.world E.local) (cell:N.cell E.local{world.at client == Some cell /\ cell.live /\ cell.side == N.Client})
  offered (cap:nat{cap <= world.output_left}) gap fuel (pub:P.p256_public_function) (r aux:F.draw) pk :
  Lemma (let o = Init.issued pub pf.cfg r pk aux in
    D.supported (A.shadow client blank b k a pf ticks physical ahead world cell offered cap gap fuel o)
      (retained pk)) =
  let o = Init.issued pub pf.cfg r pk aux in
  let v:W.local = {progress=W.Prefix (C.start o ticks);physical;ahead} in
  (match r,pk,aux with | Some _,Some _,Some _ | _,_,_ -> ());
  let post = Atlas.KeySchedule.ActivePairStartupCommit.commit b client blank
    (Atlas.KeySchedule.ActivePairMonitorErase.erase world) cell offered cap o in
  assert (N.Output? o.reply);
  assert (A.shadow client blank b k a pf ticks physical ahead world cell offered cap gap fuel o ==
    W.wait client blank b k a pf.cfg pf.ser (SZ.v pf.network) ticks pf.width pf.clear physical ahead
      world cell offered cap gap fuel o);
  assert (W.wait client blank b k a pf.cfg pf.ser (SZ.v pf.network) ticks pf.width pf.clear physical ahead
    world cell offered cap gap fuel o == W.until client blank b k a pf.cfg pf.ser (SZ.v pf.network) pf.width pf.clear v gap fuel post);
  until client blank b k a pf.cfg pf.ser (SZ.v pf.network) pf.width pf.clear (generated pk) v gap fuel post;
  let law = W.until client blank b k a pf.cfg pf.ser (SZ.v pf.network) pf.width pf.clear v gap fuel post in
  D.supported_mono law (fun out -> retains (generated pk) (fst out).progress) (retained pk);
  transport #A.output law
    (A.shadow client blank b k a pf ticks physical ahead world cell offered cap gap fuel (Init.issued pub pf.cfg r pk aux))
    (retained pk)

let matched client d codec pk (stamp:Stamp.output) :
  Lemma (requires (let ((prior,_),_),_ = stamp in retains (generated pk) prior.progress /\ matches client d codec stamp))
    (ensures (let ((_,z),_),_ = stamp in match pk,R.select client d codec z with
      | Some y,Some p -> p.R.peer == DH.decode y | _ -> False)) =
  let ((prior,z),_),_ = stamp in match share prior.progress,pk,R.select client d codec z with
  | Some _,Some _,Some _ | _,_,_ -> ()

module J = Atlas.KeySchedule.ActivePairOfferJournal
module T = Atlas.KeySchedule.ActiveChronology
module Z = Atlas.KeySchedule.ActivePairOfferStartup
module S = Atlas.KeySchedule.ClientStartupSampling
module Start = Atlas.KeySchedule.ActiveClientStart
module SW = Atlas.KeySchedule.ActiveSharedWait

private let driven client b k (pf:U.profile) (v:W.local) (next:A.cont v) (at:T.state E.local)
  (c:N.cell E.local{at.world.at client == Some c}) (o cap g r:nat) (u:W.local{W.rank u.progress < W.rank v.progress}) e :
  Lemma (requires W.turn pf.cfg pf.ser (SZ.v pf.network) cap pf.width pf.clear (B.take (min o (B.length c.pending)) c.pending) v == Some (u,e))
    (ensures A.route client b k pf v next (J.Drive at o cap g r) == D.bind (T.step b k at (N.Drive client o cap)) (next u g r)) = ()

private let rec native client b k a (pf:U.profile) original (v:W.local{retains original v.progress}) gap fuel st :
  Lemma (ensures D.supported (A.until client b k a pf v gap fuel st)
    (fun t -> retains original (fst t).progress)) (decreases W.rank v.progress) =
  [@@FStar.Attributes.inline_let_vc] let ok (t:A.frontier) = retains original (fst t).progress in
  [@@FStar.Attributes.inline_let_vc] let next (u:W.local{W.rank u.progress < W.rank v.progress}) g r post =
    A.until client b k a pf u g r post in
  let one (z:J.boundary E.local) : Lemma (D.supported (A.route client b k pf v next z) ok) =
    match z with | J.Ended _ | J.Guess _ _ _ -> () | J.Drive at o cap g r ->
    match at.world.at client with | None -> () | Some c ->
    let input = B.take (min o (B.length c.pending)) c.pending in
    turn pf.cfg pf.ser (SZ.v pf.network) cap pf.width pf.clear input v original;
    match W.turn pf.cfg pf.ser (SZ.v pf.network) cap pf.width pf.clear input v with | None -> () | Some (u,e) ->
    let step = T.step b k at (N.Drive client o cap) in
    introduce forall post. D.supported (next u g r post) ok with (native client b k a pf original u g r post);
    D.supported_all step (fun post -> D.supported (next u g r post) ok);
    driven client b k pf v next at c o cap g r u e;
    D.supported_bind step (next u g r) ok in
  FStar.Classical.forall_intro one;
  let law = J.until client b k a gap fuel st in
  D.supported_all law (fun z -> D.supported (A.route client b k pf v next z) ok);
  D.supported_bind law (A.route client b k pf v next) ok;
  assert (A.until client b k a pf v gap fuel st == D.bind (J.until client b k a gap fuel st)
    (A.route client b k pf v (fun u g r post -> A.until client b k a pf u g r post))) by
    (FStar.Tactics.norm [delta_once [`%A.until]; iota; zeta]; FStar.Tactics.trefl ())

let from_start x (_:unit{not TLS13.KEX.client_offers_hybrid}) (t:A.path) =
  let coins,(v,_) = t in let _,sk,_ = Start.unpack coins in retains (generated (F.pk x sk)) v.progress

let joint #client #pf b k a (z:Z.cut client pf) x pub policy (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (D.supported (A.joint b k a z x pub policy) (from_start x ())) =
  let branch = A.branch b k a z x pub in
  let one (coins:S.outcome) : Lemma (D.supported (branch coins) (from_start x ())) =
    let r,sk,aux = Start.unpack coins in let original = generated (F.pk x sk) in
    let v = A.start z (A.receipt z x pub coins) in
    (match r,sk,aux with | Some _,Some _,Some _ | _,_,_ -> ());
    let post = SW.after b k z x pub coins in let law = A.until client b k a pf v z.skip z.fuel post in
    native client b k a pf original v z.skip z.fuel post;
    D.supported_mono law (fun t -> retains original (fst t).progress) (fun t -> from_start x () (A.tagged coins t));
    D.supported_map #A.frontier #A.path law (A.tagged coins) (from_start x ()) in
  FStar.Classical.forall_intro one;
  let draws = Start.sample policy z.st.world.rng in
  D.supported_all draws (fun coins -> D.supported (branch coins) (from_start x ()));
  D.supported_bind draws branch (from_start x ())

module Reach = Atlas.KeySchedule.ActiveOfferReachability
module Entry = Atlas.KeySchedule.ActiveOfferIssuedEntry
module Mass = Atlas.KeySchedule.ActiveOfferChargedMass
module Res = Atlas.KeySchedule.ActivePairOfferResidual
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module X = Atlas.KeySchedule.X25519
module Stop = SSProve.Stopped
module O = SSProve.Oracle
module Ad = Atlas.KeySchedule.Adaptive
open FStar.Real

let accepted client d codec (stamp:Stamp.output) =
  matches client d codec stamp && (match snd (fst stamp) with
    | Some out -> Some? out.Atlas.KeySchedule.ActivePairHelloGame.issued | None -> false)

let guard client d codec (go:Stamp.output -> Ad.code) (stamp:Stamp.output) =
  if accepted client d codec stamp then go stamp else O.Ret false

let preserves client blank i j limit b (pf:U.profile) (k:Res.kernel pf) a hash d codec
  (x:X.functions{X.realizes x}) pub (_:unit{not TLS13.KEX.client_offers_hybrid}) (path:R.path) :
  Lemma (requires (let t = fst path in from_start x () t /\ Reach.tracked client i j limit k pf x pub () t /\
    R.selected_on client blank d codec path /\ Entry.issued_path x path /\ 0.0R <. Mass.score b k a hash i j t))
    (ensures (match Stamp.projection client blank x TLS.Components.initial () path with
      | Stop.Normal (stamp,_) -> accepted client d codec stamp | Stop.Win -> False)) =
  let t,sample = path in let coins,(prior,z) = t in
  Reach.charged_at client i j limit b pf k a hash blank d codec x pub () t;
  let Some random,Some sk,Some aux = Start.unpack coins in
  let R.Attempt p (Some draw) = sample in let out = Entry.receipt p x draw in
  assert (Setup.initial out prior == Setup.Offer prior);
  (match prior.progress with | W.Prefix C.Closed -> false_elim () | _ -> ());
  DH.roundtrip (x.public sk);
  assert (share prior.progress == Some (x.public sk));
  let public = A.report client blank (prior,z) in
  let stamp:Stamp.output = ((public,Some out),Some true) in
  assert (matches client d codec stamp);
  let db = Atlas.KeySchedule.DHExecution.written x (Atlas.KeySchedule.ActivePairHelloGame.exponent draw)
    (Atlas.KeySchedule.DHExecution.written x sk TLS.Components.initial) in
  assert (Stamp.projection client blank x TLS.Components.initial () path == Stop.Normal (stamp,db))
