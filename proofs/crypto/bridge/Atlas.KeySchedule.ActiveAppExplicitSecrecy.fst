module Atlas.KeySchedule.ActiveAppExplicitSecrecy

// The sampled App0 theorem of `ActiveAppTopSecrecy` with every per-index
// secrecy charge replaced by explicit terms: the DR/RH/ER reduction cost,
// the walk's share-collision term, the authentication bound of the same
// configuration, and the share-origin ceiling of `ActiveAppShareCount`.
// The walk's coverage premise is discharged; the sampled configuration
// need only satisfy the curve guard and the client P-256 PKI premises.

open FStar.Real
module S = Atlas.KeySchedule.ActiveClassicalSampled
module HB = Atlas.KeySchedule.ActiveClassicalHandshakeBound
module Pub = Atlas.KeySchedule.ActiveSampledSignature
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module Auth = Atlas.KeySchedule.ActiveClassicalAuthentication
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module SZ = FStar.SizeT
module Game = SSProve.Game
module Top = Atlas.KeySchedule.ActiveAppTopSecrecy
module BS = Atlas.KeySchedule.ActiveAppBoundedSecrecy
module SC = Atlas.KeySchedule.ActiveAppShareCount
module ID = FStar.IndefiniteDescription
module Cov = Atlas.KeySchedule.ActiveAppServerCovered
module CC = Atlas.KeySchedule.ActiveAppClientCoverage
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module B = TLS13.Bytes

// The explicit per-(configuration, adversary, index) secrecy bound.
let local_bound (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (q:Sec.parameters)
  (b:N.limits) (a:N.adversary) (j:nat) : GTot real =
  BS.local_reduction () x s sec b a j +. 2.0R *. (BS.collision_term b.N.actions sec.Top.calls +.
    (S.cost_with_pair x () q.Sec.hash b a (Sec.cost q) +. SC.ceiling b.N.actions 0))

private let assemble (charge red col rem auth pair ceil:real) :
  Lemma (requires charge <=. red +. 2.0R *. (col +. rem) /\ rem <=. auth +. ceil /\ auth <=. pair)
    (ensures charge <=. red +. 2.0R *. (col +. (pair +. ceil))) = ()

private let authenticated (#c:pos) (#p:Pub.implementation E.local c{p.project == E.project}) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 1})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (x:S.checked p time fuel TB.limit ())
  (q:Sec.parameters) (s:HB.settings{HB.configured x s q}) (b:N.limits{Sec.usable q b})
  (a:N.adversary{HB.reductions x () s q b a.N.act}) :
  Lemma (N.auth_probability b (S.endpoint x ()) a.N.act <=. S.cost_with_pair x () q.Sec.hash b a (Sec.cost q)) =
  S.authentic () x q.Sec.hash b a;
  HB.fixed () x q s b a

let local (#c:pos) (#p:Pub.implementation E.local c{p.project == E.project}) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 1})
  (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (q:Sec.parameters) (s:HB.settings{Top.ready () x s /\ HB.configured x s q})
  (sec:Top.secrecy) (b:N.limits{Sec.usable q b}) (a:N.adversary{HB.reductions x () s q b a.N.act}) (j:nat) :
  Lemma (requires BS.local_premises () x s sec b a j)
    (ensures Top.local_charge () x s sec b a j <=. local_bound () x s sec q b a j) =
  BS.local () x s sec b a j;
  BS.remainder_ceiling () x s sec b a j;
  authenticated () x q s b a;
  assemble (Top.local_charge () x s sec b a j) (BS.local_reduction () x s sec b a j)
    (BS.collision_term b.N.actions sec.Top.calls) (BS.local_remainder () x s sec b a j)
    (N.auth_probability b (S.endpoint x ()) a.N.act) (S.cost_with_pair x () q.Sec.hash b a (Sec.cost q))
    (SC.ceiling b.N.actions 0)

let bound_at (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (cfg:S.checked p time fuel TB.limit () -> HB.settings) (sec:Top.secrecy) (q:Sec.parameters) (b:N.limits) (#t:Type0)
  (f:N.public_setup -> t -> N.adversary) (x:S.checked p time fuel TB.limit ()) (rho:t) (j:nat) : GTot real =
  if ID.strong_excluded_middle (Top.ready () x (cfg x)) then local_bound () x (cfg x) sec q b (f x.S.pub rho) j else 1.0R

// The averaged explicit per-index bound.
let explicit_charge (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> HB.settings) (sec:Top.secrecy)
  (q:Sec.parameters) (b:N.limits) (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (j:nat) : GTot real =
  G.expect d (fun x -> G.expect coins (fun rho -> bound_at () cfg sec q b f x rho j))

// The coverage premise of the walk is discharged (`ActiveAppServerCovered`):
// only the curve guard and the client P-256 PKI premises remain.
let covered (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 0}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:S.checked p time fuel TB.limit ()) (s:HB.settings{Top.ready () x s}) (sec:Top.secrecy) (b:N.limits) (a:N.adversary) (j:nat) :
  Lemma (requires Atlas.KeySchedule.X25519CurveGuard.scalar_blind /\
      (forall (name:B.bytes). CC.premises (x.S.tools.End.profiles name)))
    (ensures BS.local_premises () x s sec b a j) =
  Top.profiled () x s;
  Cov.premises x.S.keys x.S.aliases x.S.tools fuel x.S.tail (Top.shape s) () sec.Top.rt x.S.spec (Top.apart_setup () x sec b a j)

// Everything the explicit theorem asks of a sampled configuration.
let premises (#c:pos) (#p:Pub.implementation E.local c) (#time:SZ.t) (#fuel:SZ.t) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (cfg:S.checked p time fuel TB.limit () -> HB.settings) (sec:Top.secrecy) (q:Sec.parameters) (b:N.limits) (#t:Type0)
  (f:N.public_setup -> t -> N.adversary) (x:S.checked p time fuel TB.limit ()) : prop =
  HB.configured x (cfg x) q /\ (forall rho. HB.reductions x () (cfg x) q b (f x.S.pub rho).N.act) /\
  Top.primitive () cfg sec b f x /\
  Atlas.KeySchedule.X25519CurveGuard.scalar_blind /\
  (forall (name:B.bytes). CC.premises (x.S.tools.End.profiles name))

private let rec sum_mono (f g:nat -> GTot real) (n:nat) :
  Lemma (requires forall j. j < n ==> f j <=. g j) (ensures Top.sum f n <=. Top.sum g n) (decreases n) =
  if n > 0 then sum_mono f g (n-1)

let per_index (#c:pos) (#p:Pub.implementation E.local c{p.project == E.project}) (#time:SZ.t) (#fuel:SZ.t{SZ.v fuel > 1})
  (_:unit{not TLS13.KEX.client_offers_hybrid})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> HB.settings) (sec:Top.secrecy)
  (q:Sec.parameters) (b:N.limits{Sec.usable q b}) (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (j:nat{j < b.N.actions}) :
  Lemma (requires D.supported d (premises () cfg sec q b f))
    (ensures Top.sampled_charge () d cfg sec b coins f j <=. explicit_charge () d cfg sec q b coins f j) =
  [@@FStar.Attributes.inline_let_vc] let before (x:S.checked p time fuel TB.limit ()) (rho:t) = Top.charge () cfg sec b f x rho j in
  [@@FStar.Attributes.inline_let_vc] let after (x:S.checked p time fuel TB.limit ()) (rho:t) = bound_at () cfg sec q b f x rho j in
  let point (x:S.checked p time fuel TB.limit ()) (rho:t) : Lemma (premises () cfg sec q b f x ==> before x rho <=. after x rho +. 0.0R) =
    if ID.strong_excluded_middle (premises () cfg sec q b f x) then (
      covered () x (cfg x) sec b (f x.S.pub rho) j;
      local () x q (cfg x) sec b (f x.S.pub rho) j) in
  let outer (x:S.checked p time fuel TB.limit ()) : Lemma (premises () cfg sec q b f x ==>
      G.expect coins (fun rho -> before x rho) <=. G.expect coins (fun rho -> after x rho) +. 0.0R) =
    if ID.strong_excluded_middle (premises () cfg sec q b f x) then (
      FStar.Classical.forall_intro (point x);
      D.supported_all coins (fun rho -> before x rho <=. after x rho +. 0.0R);
      G.plus coins (fun rho -> before x rho) (fun rho -> after x rho) 0.0R) in
  FStar.Classical.forall_intro outer;
  D.supported_mono d (premises () cfg sec q b f)
    (fun x -> G.expect coins (fun rho -> before x rho) <=. G.expect coins (fun rho -> after x rho) +. 0.0R);
  G.plus d (fun x -> G.expect coins (fun rho -> before x rho)) (fun x -> G.expect coins (fun rho -> after x rho)) 0.0R

// The sampled App0 theorem with an explicit secrecy budget.
let application (#c:pos) (p:Pub.implementation E.local c{p.project == E.project})
  (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (b:N.limits{Sec.usable q b})
  (d:N.law (S.checked p time fuel TB.limit ())) (cfg:S.checked p time fuel TB.limit () -> HB.settings) (sec:Top.secrecy)
  (#t:Type0) (coins:N.law t) (f:N.public_setup -> t -> N.adversary) :
  Lemma (requires D.supported d (premises () cfg sec q b f))
    (ensures (let auth = G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () q.Sec.hash b (f x.S.pub rho) (Sec.cost q))) in
      N.meets_budget b (S.setup () d) coins f auth (auth +. Top.sum (explicit_charge () d cfg sec q b coins f) b.N.actions))) =
  let auth = G.expect d (fun x -> G.expect coins (fun rho -> S.cost_with_pair x () q.Sec.hash b (f x.S.pub rho) (Sec.cost q))) in
  D.supported_mono d (premises () cfg sec q b f) (fun x -> HB.configured x (cfg x) q /\
    (forall rho. HB.reductions x () (cfg x) q b (f x.S.pub rho).N.act) /\ Top.primitive () cfg sec b f x);
  Top.application p time fuel () q b d cfg sec coins f;
  let one (j:nat) : Lemma (j < b.N.actions ==>
      Top.sampled_charge () d cfg sec b coins f j <=. explicit_charge () d cfg sec q b coins f j) =
    if j < b.N.actions then per_index () d cfg sec q b coins f j in
  FStar.Classical.forall_intro one;
  sum_mono (Top.sampled_charge () d cfg sec b coins f) (explicit_charge () d cfg sec q b coins f) b.N.actions
