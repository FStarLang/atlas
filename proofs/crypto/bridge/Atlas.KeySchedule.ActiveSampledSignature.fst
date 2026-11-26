module Atlas.KeySchedule.ActiveSampledSignature

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Mon = Atlas.KeySchedule.ActiveOnlineReport
module AC = Atlas.KeySchedule.ActiveAuditCut
module Audit = Atlas.KeySchedule.ActiveSigningAudit
module Live = Atlas.KeySchedule.ActiveLiveBinding
module Binding = Atlas.KeySchedule.ActiveLiveSource
module G = Atlas.KeySchedule.ActiveSignatureGame
module F = Atlas.KeySchedule.ActiveFirstReport
module CR = Atlas.KeySchedule.ActiveCollisionReport
module CG = Atlas.KeySchedule.ActiveCollisionGame
module I = Atlas.KeySchedule.ActiveCredentialProgram
module X = Atlas.KeySchedule.ActiveTraceProjection
module Client = Atlas.KeySchedule.ActiveClientSession
module Source = Atlas.KeySchedule.ActiveSigningSource
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module R = Atlas.KeySchedule.ActiveCredentialReceipt
module A = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
module CS = TLS13.Spec.StateMachine
module L = FStar.List.Tot
module D = SSProve.Distribution

// Only the public setup selects the reduction's directory, initializers and
// signing interpreter. The private coupling update below is not an input to it.
noeq type implementation (s:Type0) (c:pos) = {
  project:s -> CS.connection_state;
  reader:r:R.reader{R.faithful r};
  input:f:A.cv_input Bounds.limit{forall t. f t == A.input_spec t};
  verify:V.verifier;
  names:N.public_setup -> list (S.published c);
  init:N.public_setup -> S.initializers s;
  run:N.public_setup -> Mon.drive s c
}

unfold let monitor (#s:Type0) (#c:pos) (p:implementation s c) (prov:U.provisioning c) (signed:Mon.signing_update s c)
  : AC.monitor s c prov = {project=p.project; reader=p.reader; input=p.input; verify=p.verify; signed}

noeq type provisioned (#s:Type0) (#c:pos) (p:implementation s c) = {
  pub:N.public_setup;
  prov:U.provisioning c;
  bs:bs:list (Alias.binding prov){p.names pub == L.map (S.publish prov) bs};
  guard:g:Live.binding s{Live.initialized g (p.names pub) (p.init pub)};
  kernel:k:N.kernel s{k.credentials == Alias.directory bs /\ S.initializes k (p.init pub) /\
    pub.certificates == N.public_directory k.credentials /\ Live.preserved guard k};
  spec:v:N.kernel CS.connection_state{G.profile v /\ X.setup p.project kernel v /\
    X.implements kernel p.project Client.contract /\ X.implements kernel p.project (Source.contract v)};
  signed:u:Mon.signing_update s c{AC.local prov kernel (AC.raw u) /\ G.verifiers bs (monitor p prov u) /\
    Mon.raw_law guard prov kernel p.input p.verify u (p.run pub)}
}

let provision (#s:Type0) (#c:pos) (p:implementation s c) (pub:N.public_setup) (prov:U.provisioning c)
  (bs:list (Alias.binding prov){p.names pub == L.map (S.publish prov) bs})
  (kernel:N.kernel s{kernel.credentials == Alias.directory bs /\ S.initializes kernel (p.init pub) /\
    pub.certificates == N.public_directory kernel.credentials /\ Audit.fits_kernel kernel})
  (spec:N.kernel CS.connection_state{G.profile spec /\ X.setup p.project kernel spec /\
    X.implements kernel p.project Client.contract /\ X.implements kernel p.project (Source.contract spec)})
  : Pure (provisioned p)
    (requires G.verifiers bs (monitor p prov (Audit.signed prov)) /\
      Mon.raw_law (Binding.guard p.project spec) prov kernel p.input p.verify (Audit.signed prov) (p.run pub))
    (ensures fun z -> z.pub == pub /\ z.prov == prov /\ z.kernel == kernel /\ z.signed == Audit.signed prov) =
  Audit.local prov kernel;
  let guard = Binding.guard p.project spec in
  Binding.initialized prov bs p.project kernel spec (p.init pub);
  Binding.preserved p.project spec kernel;
  {pub;prov;bs;guard;kernel;spec;signed=Audit.signed prov}

let native_helpers (#s:Type0) (#c:pos) (key_limit:nat) (project:s -> CS.connection_state)
  (names:N.public_setup -> list (S.published c)) (init:N.public_setup -> S.initializers s)
  (run:N.public_setup -> Mon.drive s c)
  : GTot (p:implementation s c{p.project == project /\ p.names == names /\ p.init == init /\ p.run == run /\
      V.realizes key_limit 130 A.signature_limit p.verify}) =
  {project;names;init;run; reader=R.concrete (); input=A.concrete_input Bounds.limit;
    verify=V.concrete key_limit 130 A.signature_limit}

private let rec common_limit (#a:Type0) (size:a -> Tot nat) (d:D.dist a)
  : Tot (k:nat{D.supported d (fun x -> size x <= k)}) (decreases d) =
  match d with
  | D.Abort -> 0
  | D.Return x -> size x
  | D.Choice l r | D.Weighted _ l r ->
    let kl = common_limit size l in let kr = common_limit size r in
    let k = if kl < kr then kr else kl in
    D.supported_mono l (fun x -> size x <= kl) (fun x -> size x <= k);
    D.supported_mono r (fun x -> size x <= kr) (fun x -> size x <= k);
    k

// Pick the helper once, before drawing setup, not from the realized private slot.
let sampled_helpers (#a #s:Type0) (#c:pos) (d:D.dist a) (provisioning:a -> U.provisioning c)
  (bindings:(x:a -> list (Alias.binding (provisioning x)))) (project:s -> CS.connection_state)
  (names:N.public_setup -> list (S.published c)) (init:N.public_setup -> S.initializers s)
  (run:N.public_setup -> Mon.drive s c)
  : GTot (out:(nat & implementation s c){let k,p = out in
    D.supported d (fun x -> G.verifier_limit (provisioning x) (bindings x) <= k) /\
    p.project == project /\ p.names == names /\ p.init == init /\ p.run == run /\
    V.realizes k 130 A.signature_limit p.verify}) =
  let k = common_limit (fun x -> G.verifier_limit (provisioning x) (bindings x)) d in
  k, native_helpers k project names init run

let provision_bounded (#s:Type0) (#c:pos) (key_limit:nat)
  (p:implementation s c{V.realizes key_limit 130 A.signature_limit p.verify})
  (pub:N.public_setup) (prov:U.provisioning c)
  (bs:list (Alias.binding prov){p.names pub == L.map (S.publish prov) bs /\ G.verifier_limit prov bs <= key_limit})
  (kernel:N.kernel s{kernel.credentials == Alias.directory bs /\ S.initializes kernel (p.init pub) /\
    pub.certificates == N.public_directory kernel.credentials /\ Audit.fits_kernel kernel})
  (spec:N.kernel CS.connection_state{G.profile spec /\ X.setup p.project kernel spec /\
    X.implements kernel p.project Client.contract /\ X.implements kernel p.project (Source.contract spec)})
  : Pure (provisioned p)
    (requires Mon.raw_law (Binding.guard p.project spec) prov kernel p.input p.verify (Audit.signed prov) (p.run pub))
    (ensures fun z -> z.pub == pub /\ z.prov == prov /\ z.kernel == kernel /\ z.signed == Audit.signed prov) =
  G.bounded_verifiers prov bs key_limit (monitor p prov (Audit.signed prov));
  provision p pub prov bs kernel spec

let tls (#s:Type0) (#c:pos) (#p:implementation s c) (z:provisioned p) : N.setup s = (|z.pub,z.kernel|)

private let normalized (#a:Type0) (d:N.law a) : Lemma (D.mass #a d == 1.0R) = ()

let setup (#s:Type0) (#c:pos) (#p:implementation s c) (d:N.law (provisioned p))
  : e:N.law (N.setup s){e == D.map tls d /\ D.supported e (F.ready p.project)} =
  normalized #(provisioned p) d;
  D.expect_map_as d tls (fun _ -> 1.0R) (fun _ -> 1.0R);
  let one (z:provisioned p) : Lemma (F.ready p.project (tls z)) =
    introduce exists (v:N.kernel CS.connection_state).
      Source.initializes v /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\
      Atlas.KeySchedule.ActiveClientProvisioning.trust v /\
      (forall name. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client name)) /\
      X.setup p.project z.kernel v /\ X.implements z.kernel p.project (Source.contract v) /\
      X.implements z.kernel p.project Client.contract with z.spec and () in
  FStar.Classical.forall_intro one;
  D.supported_all d (fun z -> F.ready p.project (tls z));
  D.supported_map d tls (F.ready p.project);
  D.map tls d

let program (#s:Type0) (#c:pos) (p:implementation s c) (b:N.limits) (pub:N.public_setup) (a:N.adversary) =
  let names = p.names pub in
  S.online b names (p.init pub) (Mon.monitor names p.project p.reader (p.run pub)) a.act b.actions (N.initial b)

let cost (#s:Type0) (#c:pos) (#p:implementation s c) (b:N.limits) (z:provisioned p) (a:N.adversary) =
  U.sum (U.primitive_cost (U.oracle z.prov) (U.key z.prov) p.input (U.public z.prov) p.verify
    (I.compile (program p b z.pub a))) c

private let run_at (#s:Type0) (#c:pos) (#p:implementation s c) (#t:Type0) (b:N.limits)
  (f:N.public_setup -> t -> N.adversary) (z:provisioned p) (rho:t) : D.dist (T.state s) =
  T.experiment b z.kernel (f z.pub rho).act

private let rec mix (#a #s:Type0) (p:s -> CS.connection_state) (h:CR.hash) (d:D.dist a)
  (run:a -> D.dist (T.state s)) (loss:a -> Tot real)
  : Lemma (requires D.supported d (fun x -> D.probability (F.observe (F.report p h) (run x)) F.Signature? <=. loss x))
    (ensures D.probability (F.observe (F.report p h) (D.bind d run)) F.Signature? <=. D.expect d loss)
    (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Choice l r -> mix p h l run loss; mix p h r run loss
  | D.Weighted w l r -> mix p h l run loss; mix p h r run loss;
    let order (a b x y:real) : Lemma (requires a <=. x /\ b <=. y)
      (ensures (let f = D.weight_value w in f *. a +. (1.0R -. f) *. b <=. f *. x +. (1.0R -. f) *. y)) = () in
    order (D.probability (F.observe (F.report p h) (D.bind l run)) F.Signature?)
      (D.probability (F.observe (F.report p h) (D.bind r run)) F.Signature?) (D.expect l loss) (D.expect r loss)

let averaged (#s:Type0) (#c:pos) (#p:implementation s c) (#t:Type0) (b:N.limits) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) (z:provisioned p) = D.expect coins (fun rho -> cost b z (f z.pub rho))

let sampled (#s:Type0) (#c:pos) (p:implementation s c) (#t:Type0) (b:N.limits) (d:N.law (provisioned p))
  (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (h:CR.hash{CR.realizes h})
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let native = setup d in let traces = D.bind native (F.trace_at b coins f) in
      D.probability (N.experiments b native coins f N.Authentication) F.yes <=.
        D.expect d (averaged b coins f) +.
        D.probability (CG.game p.project h traces) (CG.valid h) +.
        D.probability (F.observe (F.report p.project h) traces) F.Finished?)) =
  let native = setup d in let at = F.trace_at b coins f in
  let run (z:provisioned p) = at (tls z) in
  let one (z:provisioned p) : Lemma
    (D.probability (F.observe (F.report p.project h) (run z)) F.Signature? <=. averaged b coins f z) =
    let each (rho:t) : Lemma
      (D.probability (F.observe (F.report p.project h) (run_at b f z rho)) F.Signature? <=. cost b z (f z.pub rho)) =
      G.security z.guard z.prov z.bs z.kernel b (p.init z.pub) (monitor p z.prov z.signed) z.spec (p.run z.pub) h (f z.pub rho).act in
    FStar.Classical.forall_intro each;
    let loss (rho:t) = cost b z (f z.pub rho) in
    D.supported_all coins (fun rho -> D.probability (F.observe (F.report p.project h) (run_at b f z rho)) F.Signature? <=. loss rho);
    mix p.project h coins (run_at b f z) loss;
    F.trace_at_eq b coins f z.pub z.kernel;
    D.bind_ext coins (run_at b f z) (fun rho -> T.experiment b z.kernel (f z.pub rho).act);
    D.expect_ext coins loss (fun rho -> cost b z (f z.pub rho)) in
  FStar.Classical.forall_intro one;
  D.supported_all d (fun z -> D.probability (F.observe (F.report p.project h) (run z)) F.Signature? <=. averaged b coins f z);
  mix p.project h d run (averaged b coins f);
  D.bind_assoc d (fun z -> D.Return (tls z)) at;
  D.bind_ext d (fun z -> D.bind (D.Return (tls z)) at) run;
  CG.sampled p.project h b native coins f

// The two application-key games use the original nomination and joint test.
// Removing bad terminal worlds costs the authentication bound once, not twice.
let application_budget (#s:Type0) (#c:pos) (p:implementation s c) (#t:Type0) (b:N.limits)
  (d:N.law (provisioned p)) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (h:CR.hash{CR.realizes h}) (good:real)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid /\
    (let game = Atlas.KeySchedule.ActiveKeyAuthenticationHop.filtered_experiment b (setup d) coins f in
     SSProve.Game.gap_le (Atlas.KeySchedule.TerminalFilter.win (game false))
       (Atlas.KeySchedule.TerminalFilter.win (game true)) good))
    (ensures (let native = setup d in let traces = D.bind native (F.trace_at b coins f) in
      let auth = D.expect d (averaged b coins f) +. D.probability (CG.game p.project h traces) (CG.valid h) +.
        D.probability (F.observe (F.report p.project h) traces) F.Finished? in
      N.meets_budget b native coins f auth (auth +. good))) =
  let native = setup d in let traces = D.bind native (F.trace_at b coins f) in
  let auth = D.expect d (averaged b coins f) +. D.probability (CG.game p.project h traces) (CG.valid h) +.
    D.probability (F.observe (F.report p.project h) traces) F.Finished? in
  sampled p b d coins f h;
  D.expect_ext (N.experiments b native coins f N.Authentication) (D.indicator F.yes)
    (D.indicator Atlas.KeySchedule.TerminalFilter.accepts);
  Atlas.KeySchedule.ActiveKeyAuthenticationHop.budget b native coins f auth good
