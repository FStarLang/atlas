module Atlas.KeySchedule.ActiveClassicalSampled

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module F = Atlas.KeySchedule.ActiveFirstReport
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Auth = Atlas.KeySchedule.ActiveClassicalAuthentication
module Public = Atlas.KeySchedule.ActiveSampledSignature
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Pre = Atlas.KeySchedule.ActiveClassicalPreplay
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module C = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Server = Atlas.KeySchedule.ActiveClassicalServerProjection
module Source = Atlas.KeySchedule.ActiveSigningSource
module AC = Atlas.KeySchedule.ActiveAuditCut
module Mon = Atlas.KeySchedule.ActiveOnlineReport
module Live = Atlas.KeySchedule.ActiveGuardedLiveSource
module P = Atlas.KeySchedule.ActiveTraceProjection
module Sig = Atlas.KeySchedule.ActiveSignatureGame
module I = Atlas.KeySchedule.ActiveCredentialProgram
module T = Atlas.KeySchedule.ActiveChronology
module Count = Atlas.KeySchedule.ActiveSchedulerLoss
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Collision = Atlas.KeySchedule.ActiveCollisionGame
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module SZ = FStar.SizeT
module CS = TLS13.Spec.StateMachine
module L = FStar.List.Tot

private let trial (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) =
  D.map (fun (w:N.world s) -> w.bad) (N.real b k a.act)

private let at (#s #t:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (z:N.setup s) =
  let (|pub,k|) = z in D.bind coins (fun rho -> trial b k (f pub rho))

private let lift (#s #t #z:Type0) (b:N.limits) (d:N.law z) (tls:z -> N.setup s)
  (setup:N.law (N.setup s){setup == D.map tls d}) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (loss:z -> t -> GTot real) :
  Lemma (requires forall x rho. let (|pub,k|) = tls x in N.auth_probability b k (f pub rho).act <=. loss x rho)
    (ensures D.probability (N.experiments b setup coins f N.Authentication) F.yes <=.
      G.expect d (fun x -> G.expect coins (loss x))) =
  let score (v:N.setup s) = D.probability (at b coins f v) F.yes in
  let avg (x:z) = score (tls x) in
  let one (x:z) : Lemma (avg x <=. G.expect coins (loss x)) =
    let (|pub,k|) = tls x in
    let play rho = trial b k (f pub rho) in
    let prob rho = D.probability (play rho) F.yes in
    let each (rho:t) : Lemma (prob rho <=. loss x rho) =
      let a = f pub rho in
      D.expect_map_as (N.real b k a.act) (fun w -> w.N.bad) (D.indicator F.yes) (D.indicator (fun w -> w.N.bad));
      eliminate forall y r. (let (|public,kern|) = tls y in N.auth_probability b kern (f public r).act <=. loss y r) with x rho in
    FStar.Classical.forall_intro each;
    D.supported_all coins (fun rho -> prob rho <=. loss x rho +. 0.0R);
    G.plus coins prob (loss x) 0.0R;
    D.supported_all coins (fun rho -> prob rho == prob rho); G.agrees coins prob prob;
    D.expect_bind coins play (D.indicator F.yes);
    assert (at b coins f (|pub,k|) == D.bind coins (fun rho -> trial b k (f pub rho))) by (FStar.Tactics.trefl ());
    D.bind_ext coins play (fun rho -> trial b k (f pub rho)) in
  FStar.Classical.forall_intro one;
  D.supported_all d (fun x -> avg x <=. G.expect coins (loss x) +. 0.0R);
  G.plus d avg (fun x -> G.expect coins (loss x)) 0.0R;
  D.supported_all d (fun x -> avg x == avg x); G.agrees d avg avg;
  D.expect_map_as d tls score avg;
  D.expect_bind setup (at b coins f) (D.indicator F.yes);
  assert (D.bind setup (at b coins f) == N.experiments b setup coins f N.Authentication) by (FStar.Tactics.trefl ())

noeq type provision (#c:pos) (p:Public.implementation E.local c) (time fuel:SZ.t) (n:nat) = {
  pub:N.public_setup;
  keys:U.provisioning c;
  aliases:bs:list (Alias.binding keys){Init.trusted time pub (Alias.directory bs) /\ Pre.bounded_directory (Alias.directory bs) /\
    p.names pub == L.map (S.publish keys) bs};
  tools:EP.parameters pub time n;
  tail:k:N.kernel E.local{X.realizes tools.x /\ H.realizes_p256 tools.p256 /\ Guard.implements C.domain k E.project Check.spec};
  signed:Mon.signing_update E.local c;
  spec:N.kernel CS.connection_state
}

let endpoint (#c:pos) (#p:Public.implementation E.local c) (#time #fuel:SZ.t) (#n:nat) (x:provision p time fuel n)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) = EP.kernel x.keys x.aliases x.tools fuel x.tail ()

let ready (#c:pos) (#p:Public.implementation E.local c) (#time #fuel:SZ.t) (#n:nat) (x:provision p time fuel n)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) =
  let k = endpoint x () in let m = Public.monitor p x.keys x.signed in
  Sig.verifiers x.aliases m /\ P.setup E.project k x.spec /\
  Guard.implements (Server.domain x.spec) x.tail E.project (Source.contract x.spec) /\
  AC.local x.keys k (AC.raw x.signed) /\
  Mon.raw_law (Live.guard (Server.domain x.spec) E.project x.spec) x.keys k p.input p.verify x.signed (p.run x.pub)

let cost_with_pair (#c:pos) (#p:Public.implementation E.local c) (#time #fuel:SZ.t) (#n:nat) (x:provision p time fuel n)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (h:Hash.hash) (b:N.limits) (a:N.adversary) (pair:real) : GTot real =
  let d = T.experiment b (endpoint x ()) a.act in let drive = Mon.monitor (p.names x.pub) E.project p.reader (p.run x.pub) in
  let program = S.online b (p.names x.pub) (Init.init fuel time x.pub) drive a.act b.actions (N.initial b) in
  U.sum (U.primitive_cost (U.oracle x.keys) (U.key x.keys) p.input (U.public x.keys) p.verify (I.compile program)) c +.
  D.probability (Collision.game E.project h d) (Collision.valid h) +.
  of_int (Count.pairs 0 b.actions) *. pair +.
  of_int (2 * Count.pairs 0 b.actions) *. SSProve.Word.point_mass 256

let cost (#c:pos) (#p:Public.implementation E.local c) (#time #fuel:SZ.t) (#n:nat) (x:provision p time fuel n)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (h:Hash.hash) (b:N.limits) (a:N.adversary) : GTot real =
  cost_with_pair x () h b a (Hit.picked b.actions h (T.experiment b (endpoint x ()) a.act))

let bound_pair (#c:pos) (#p:Public.implementation E.local c) (#time #fuel:SZ.t) (#n:nat) (x:provision p time fuel n)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (h:Hash.hash) (b:N.limits) (a:N.adversary) (upper:real) :
  Lemma (requires Hit.picked b.actions h (T.experiment b (endpoint x ()) a.act) <=. upper)
    (ensures cost x () h b a <=. cost_with_pair x () h b a upper) =
  let mono (n:nat) (u v rest extra:real) : Lemma (u <=. v ==>
    rest +. of_int n *. u +. extra <=. rest +. of_int n *. v +. extra) = () in
  let k = endpoint x () in let d = T.experiment b k a.act in
  let drive = Mon.monitor (p.names x.pub) E.project p.reader (p.run x.pub) in
  let program = S.online b (p.names x.pub) (Init.init fuel time x.pub) drive a.act b.actions (N.initial b) in
  mono (Count.pairs 0 b.actions) (Hit.picked b.actions h d) upper
    (U.sum (U.primitive_cost (U.oracle x.keys) (U.key x.keys) p.input (U.public x.keys) p.verify (I.compile program)) c +.
     D.probability (Collision.game E.project h d) (Collision.valid h))
    (of_int (2 * Count.pairs 0 b.actions) *. SSProve.Word.point_mass 256)

type checked (#c:pos) (p:Public.implementation E.local c) (time fuel:SZ.t) (n:nat)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) =
  x:provision p time fuel n{ready x () /\ x.pub.certificates == N.public_directory (endpoint x ()).credentials}

let tls (#c:pos) (#p:Public.implementation E.local c) (#time #fuel:SZ.t) (#n:nat)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (x:checked p time fuel n ()) : N.setup E.local = (|x.pub,endpoint x ()|)

private let normalized (#a:Type0) (d:N.law a) : Lemma (D.mass #a d == 1.0R) = ()

let setup (#c:pos) (#p:Public.implementation E.local c) (#time #fuel:SZ.t) (#n:nat)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (d:N.law (checked p time fuel n ())) :
  e:N.law (N.setup E.local){e == D.map (tls #c #p #time #fuel #n ()) d} =
  normalized #(checked p time fuel n ()) d;
  D.expect_map_as d (tls #c #p #time #fuel #n ()) (fun _ -> 1.0R) (fun _ -> 1.0R); D.map (tls ()) d

// The authentication bound of one sampled configuration and adversary.
let authentic (#c:pos) (#p:Public.implementation E.local c{p.project == E.project})
  (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 1}) (#n:nat) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:checked p time fuel n ()) (h:Hash.hash{Hash.realizes h}) (b:N.limits) (a:N.adversary) :
  Lemma (N.auth_probability b (endpoint x ()) a.act <=. cost x () h b a) =
  Auth.authentication x.keys x.aliases x.tools fuel x.tail () b x.spec h a.act
    (Public.monitor p x.keys x.signed) (p.run x.pub)

let sampled (#c:pos) (p:Public.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (n:nat) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (h:Hash.hash{Hash.realizes h}) (b:N.limits)
  (d:N.law (checked p time fuel n ()))
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) :
  Lemma (D.probability (N.experiments b (setup () d) coins f N.Authentication) F.yes <=.
    G.expect d (fun x -> G.expect coins (fun rho -> cost x () h b (f x.pub rho)))) =
  let one (x:checked p time fuel n ()) (rho:t) :
    Lemma (let (|pub,k|) = tls () x in N.auth_probability b k (f pub rho).act <=. cost x () h b (f x.pub rho)) =
    authentic () x h b (f x.pub rho) in
  FStar.Classical.forall_intro_2 one;
  lift b d (tls ()) (setup () d) coins f (fun x rho -> cost x () h b (f x.pub rho))

module Interpreter = Atlas.KeySchedule.ActiveEndpointInterpreter
module ClientRun = Atlas.KeySchedule.ActiveClientInterpreter
module Leaves = Atlas.KeySchedule.ActiveRefreshInterpreter
module Audit = Atlas.KeySchedule.ActiveSigningAudit
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds

let provision_endpoint (#c:pos) (p:Public.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (pub:N.public_setup) (s:U.provisioning c)
  (bs:list (Alias.binding s){Init.trusted time pub (Alias.directory bs) /\ Pre.bounded_directory (Alias.directory bs) /\
    p.names pub == L.map (S.publish s) bs /\ pub.certificates == N.public_directory (Alias.directory bs) /\
    Sig.verifiers bs (Public.monitor p s (Audit.signed s))})
  (f:EP.parameters pub time Bound.limit{f.protected.signing == p.input}) (client:ClientRun.client_drive)
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256 /\ ClientRun.matches client tail /\ Audit.fits_kernel tail /\
    Guard.implements C.domain tail E.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid})
  (spec:N.kernel CS.connection_state{P.setup E.project (EP.kernel s bs f fuel tail ()) spec /\
    Guard.implements (Server.domain spec) tail E.project (Source.contract spec)})
  (rest:Mon.drive E.local c{Mon.raw_law (Live.guard (Server.domain spec) E.project spec) s tail p.input p.verify (Audit.signed s) rest}) :
  Pure (checked p time fuel Bound.limit ())
    (requires p.run pub == Interpreter.run f (p.names pub) (Leaves.leaves (Alias.directory bs)) client rest ())
    (ensures fun x -> x.pub == pub /\ x.keys == s /\ x.aliases == bs /\ x.tools == f /\ x.tail == tail /\ x.spec == spec /\
      endpoint x () == EP.kernel s bs f fuel tail ()) =
  let k = EP.kernel s bs f fuel tail () in let guard = Live.guard (Server.domain spec) E.project spec in
  Atlas.KeySchedule.ActiveEndpointStartup.initial pub (Alias.directory bs) fuel time (EP.rest s bs f tail) f.policy f.x f.p256 ();
  Server.initialized fuel time pub k spec;
  Interpreter.law s bs f fuel client tail spec guard p.verify rest ();
  Interpreter.audit s bs f fuel client tail ();
  let z:provision p time fuel Bound.limit = {pub;keys=s;aliases=bs;tools=f;tail;signed=Audit.signed s;spec} in
  assert (Mon.raw_law guard s k p.input p.verify (Audit.signed s) (p.run pub));
  let raw = Interpreter.audit s bs f fuel client tail () in
  let assemble (a b c d e:prop) (_:squash a) (_:squash b) (_:squash c) (_:squash d) (_:squash e) :
    squash (a /\ b /\ c /\ d /\ e) = () in
  let proof = assemble (Sig.verifiers bs (Public.monitor p s (Audit.signed s))) (P.setup E.project k spec)
    (Guard.implements (Server.domain spec) tail E.project (Source.contract spec)) (AC.local s k (AC.raw (Audit.signed s)))
    (Mon.raw_law guard s k p.input p.verify (Audit.signed s) (p.run pub)) () () () raw () in
  assert (ready z ()) by (
    FStar.Tactics.grewrite (quote z) (quote ({pub;keys=s;aliases=bs;tools=f;tail;signed=Audit.signed s;spec} <: provision p time fuel Bound.limit));
    FStar.Tactics.norm [delta_only [`%ready; `%endpoint]; iota; zeta];
    FStar.Tactics.grewrite (quote (EP.kernel s bs f fuel tail ())) (quote k);
    FStar.Tactics.grewrite (quote (Live.guard (Server.domain spec) E.project spec)) (quote guard);
    FStar.Tactics.exact (quote proof));
  z
