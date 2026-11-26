module Atlas.KeySchedule.ActiveOfferIdealWait

open FStar.Real
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module R = Atlas.KeySchedule.ActivePairControllerReplay
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module F = TLS.OutputFunctionality
module S = TLS.Secrets
module D = SSProve.Distribution
module O = SSProve.Oracle
module Sch = Atlas.KeySchedule.NoPSKExecution
module Swap = Atlas.KeySchedule.EntropyFactor
module Read = Atlas.KeySchedule.ActivePairIdealReads
module A = Atlas.KeySchedule.Adaptive

// The next network boundary depends on the committed public reply, not
// on the two answers read by the key schedule. Sample it once, outside
// the ideal trial, without making either traffic secret a scheduler input.
let run (#s:Type0) (r:Sch.nodes) (law:D.dist s) (go:s -> Sc.resume) (kc ks:Read.answer) : A.code =
  O.bind (O.sample law) (fun cut -> R.replay r (go cut) kc ks)

let wait (#s:Type0) (m:V.model) (st:TLS.OutputSimulator.state) (r:Sch.nodes) (law:D.dist s) (go:s -> Sc.resume) : Sc.resume =
  fun kc ks -> V.run m (run r law go kc ks) st

private let commute (#s:Type0) (#draws:D.dist S.secret)
  (average:(r:Sch.nodes -> go:Sc.resume -> Lemma (Gen.probability (Atlas.KeySchedule.ActivePairAdaptiveReads.trial r go) F.initial ==
    D.expect draws (fun u -> D.expect draws (R.inner r go u)))))
  (m:V.model) (st:TLS.OutputSimulator.state) (r:Sch.nodes) (law:D.dist s) (go:s -> Sc.resume) :
  Lemma (Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) (wait m st r law go)) F.initial ==
    D.expect law (fun cut -> Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) (go cut)) F.initial)) =
  let sim = wait m st r law go in
  let entry u v cut = R.inner r (go cut) u v in
  let per (u v:S.secret) : Lemma (R.inner r sim u v == D.expect law (entry u v)) =
    let kc = Read.honest u in let ks = Read.honest v in let db = R.recorded r kc ks in
    assert (R.inner r sim u v == Gen.probability (sim kc ks) db);
    assert (sim kc ks == V.run m (run r law go kc ks) st);
    assert (V.score m (run r law go kc ks) st db == Gen.probability (V.run m (run r law go kc ks) st) db) by (FStar.Tactics.trefl ());
    assert (R.inner r sim u v == V.score m (run r law go kc ks) st db);
    assert (run r law go kc ks == O.bind (O.sample law) (fun cut -> R.replay r (go cut) kc ks)) by (FStar.Tactics.trefl ());
    V.samples m law (fun cut -> R.replay r (go cut) kc ks) st db;
    assert (V.score m (run r law go kc ks) st db == D.expect law (fun cut -> V.score m (R.replay r (go cut) kc ks) st db))
      by (FStar.Tactics.norm [delta_only [`%run]; iota; zeta]; FStar.Tactics.assumption ());
    let one cut : Lemma (V.score m (R.replay r (go cut) kc ks) st db == entry u v cut) = R.leaf m r (go cut) kc ks st db in
    FStar.Classical.forall_intro one;
    D.expect_ext law (fun cut -> V.score m (R.replay r (go cut) kc ks) st db) (entry u v) in
  let outer (u:S.secret) : Lemma (D.expect draws (R.inner r sim u) ==
    D.expect law (fun cut -> D.expect draws (R.inner r (go cut) u))) =
    FStar.Classical.forall_intro (per u);
    D.expect_ext draws (R.inner r sim u) (fun v -> D.expect law (entry u v));
    Swap.exchange draws law (entry u);
    let one cut : Lemma (D.expect draws (fun v -> entry u v cut) == D.expect draws (R.inner r (go cut) u)) =
      D.expect_ext draws (fun v -> entry u v cut) (R.inner r (go cut) u) in
    FStar.Classical.forall_intro one;
    D.expect_ext law (fun cut -> D.expect draws (fun v -> entry u v cut)) (fun cut -> D.expect draws (R.inner r (go cut) u)) in
  R.normalized r sim; average r sim;
  FStar.Classical.forall_intro outer;
  D.expect_ext draws (fun u -> D.expect draws (R.inner r sim u))
    (fun u -> D.expect law (fun cut -> D.expect draws (R.inner r (go cut) u)));
  Swap.exchange draws law (fun u cut -> D.expect draws (R.inner r (go cut) u));
  let one cut : Lemma (D.expect draws (fun u -> D.expect draws (R.inner r (go cut) u)) ==
    Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) (go cut)) F.initial) =
    R.normalized r (go cut); average r (go cut) in
  FStar.Classical.forall_intro one;
  D.expect_ext law (fun cut -> D.expect draws (fun u -> D.expect draws (R.inner r (go cut) u)))
    (fun cut -> Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) (go cut)) F.initial)

let averaged (#s:Type0) m st r (law:D.dist s) go = commute R.average m st r law go

module P = Atlas.KeySchedule.ActiveOfferProtectedBoundary
module I = Atlas.KeySchedule.ActivePairInterleaving
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Plan = Atlas.KeySchedule.ActivePairRefreshSelect
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module PRF = Atlas.KeySchedule.ActiveTrafficPRF
module Mac = Atlas.KeySchedule.ActiveFinished
module Sec = Atlas.KeySchedule.ActivePairControllerFinished
module Slots = Atlas.KeySchedule.ActiveOutputSlots

let protected (m:V.model) st (law:D.dist (I.boundary E.local)) client blank b k a network ser clear cfg width
  (plan:Plan.plan) ticks rd fin tools prior out (nodes:Sch.nodes) hash (turns:nat)
  (expand:Tr.expand (TLS13.Spec.StateMachine.aead_alg_of_cipher_suite plan.header.suite){
    forall key l. expand key l == Tr.native (TLS13.Spec.StateMachine.aead_alg_of_cipher_suite plan.header.suite) key l})
  (prf:PRF.hash{PRF.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) label tag :
  Lemma (requires PRF.prf prf 3 label /\ Mac.prf mac (turns+1) tag /\ 0.0R <=. Sec.cost turns label tag)
    (ensures (let go cut = P.continuation client blank b k a network ser clear cfg width plan ticks rd fin tools
      prior out nodes cut hash turns expand mac in
      Gen.probability (Sc.ideal (Sc.client nodes) (Sc.server nodes) (wait m st nodes law go)) F.initial <=. Sec.cost turns label tag)) =
  let go cut = P.continuation client blank b k a network ser clear cfg width plan ticks rd fin tools prior out nodes cut hash turns expand mac in
  let score cut = Gen.probability (Sc.ideal (Sc.client nodes) (Sc.server nodes) (go cut)) F.initial in
  Slots.initial ();
  let each cut : Lemma (score cut <=. Sec.cost turns label tag) =
    P.ideal client blank b k a network ser clear cfg width plan ticks rd fin tools prior out nodes cut hash turns expand prf mac
      label tag F.initial Slots.empty in
  FStar.Classical.forall_intro each; D.supported_all law (fun cut -> score cut <=. Sec.cost turns label tag);
  V.upper law score (Sec.cost turns label tag); averaged m st nodes law go

module Route = Atlas.KeySchedule.ActiveOfferBoundaryRoute
module Commit = Atlas.KeySchedule.ActiveOfferRefreshCommit
module Stamp = Atlas.KeySchedule.ActiveOfferRefreshStamp
module H = Atlas.KeySchedule.ActivePairHelloGame
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module Adaptive = Atlas.KeySchedule.ActivePairAdaptiveReads
module Refresh = Atlas.KeySchedule.ActiveOfferRefresh
module Vis = Atlas.KeySchedule.ActivePairRefreshWait
module N = Atlas.KeySchedule.ActiveHandshake
module RD = Atlas.KeySchedule.RecordRead
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module HO = Atlas.KeySchedule.ActivePairAdaptiveRoute
module Private = Atlas.KeySchedule.ActivePairPrivatePrefix
module X = Atlas.KeySchedule.X25519
module Seed = Atlas.KeySchedule.ActivePairPrivateDH
module Stop = Atlas.KeySchedule.ActivePairAdaptiveSelection
module DX = Atlas.KeySchedule.DHExecution

private let rec samples_equal (#s:Type0) (d:D.dist s) (f g:s -> A.code) :
  Lemma (requires forall x. f x == g x)
    (ensures O.bind (O.sample d) f == O.bind (O.sample d) g) (decreases d) =
  match d with | D.Return x -> eliminate forall x. f x == g x with x
  | D.Abort -> () | D.Weighted _ l r | D.Choice l r -> samples_equal l f g; samples_equal r f g

private let sampled_run (#s:Type0) (nodes:Sch.nodes) (law:D.dist s) go kc ks (f:s -> A.code) :
  Lemma (requires forall cut. f cut == R.replay nodes (go cut) kc ks)
    (ensures O.bind (O.sample law) f == run nodes law go kc ks) =
  samples_equal law f (fun cut -> R.replay nodes (go cut) kc ks);
  assert (O.bind (O.sample law) f == run nodes law go kc ks) by
    (FStar.Tactics.norm [delta_only [`%run]; iota; zeta]; FStar.Tactics.assumption ())

let committed (m:V.model) client blank b k a network ser clear cfg width d codec policy ticks
  (rd:C.aead_alg -> RD.message_decoder) fin (tools:P.handlers) hash turns
  (expand:(alg:C.aead_alg -> Tr.expand alg){forall alg key l. expand alg key l == Tr.native alg key l})
  (prf:PRF.hash{PRF.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) label tag fallback miss
  (stamp:Stamp.output) (p:Refresh.plan) (plan:Plan.plan) (out:H.receipt{Some? out.issued})
  server w rem :
  Lemma (requires PRF.prf prf 3 label /\ Mac.prf mac (turns+1) tag /\ 0.0R <=. Sec.cost turns label tag /\
    Commit.committed b blank stamp == Some (w,rem) /\ snd (fst stamp) == Some out /\
    (match snd (fst (fst stamp)) with | Vis.Guessed _ (Some (N.Drive id _ _)) _ -> id == server | _ -> False) /\
    P.plan_at client blank d codec policy (snd (fst (fst stamp))) == Some (p,plan) /\ Some? (tools plan))
    (ensures (let next = P.after client blank b k a network ser clear cfg width d codec policy ticks rd fin tools hash turns expand mac fallback in
      let resume = Route.ready (Route.resume client blank b k a next miss stamp) in
      let y,raw = Some?.v out.issued in let nodes = Sch.make_nodes (DH.encode p.peer) y (Enc.from_bytes raw) [] in
      Adaptive.after_reads m nodes resume out F.initial (Sec.cost turns label tag))) =
  let next = P.after client blank b k a network ser clear cfg width d codec policy ticks rd fin tools hash turns expand mac fallback in
  let resume = Route.ready (Route.resume client blank b k a next miss stamp) in
  let y,raw = Some?.v out.issued in let nodes = Sch.make_nodes (DH.encode p.peer) y (Enc.from_bytes raw) [] in
  let prior = fst (fst (fst stamp)) in let alg = CS.aead_alg_of_cipher_suite plan.header.suite in
  let t = Some?.v (tools plan) in let law = Commit.wait client server blank b k a rem w in
  let go cut = P.continuation client blank b k a network ser clear cfg width plan ticks (rd alg) fin t prior out nodes cut hash turns (expand alg) mac in
  let same kc ks : Lemma (resume out kc ks == run nodes law go kc ks) =
    let Vis.Guessed _ (Some (N.Drive id _ _)) _ = snd (fst (fst stamp)) in
    let one cut : Lemma (next stamp (Some (kc,ks)) cut == R.replay nodes (go cut) kc ks) = () in
    FStar.Classical.forall_intro one;
    calc (==) {
      resume out kc ks;
      == {} O.bind (O.sample law) (next stamp (Some (kc,ks)));
      == {sampled_run nodes law go kc ks (next stamp (Some (kc,ks)))} run nodes law go kc ks;
    } in
  let at st : Lemma (Gen.probability (Sc.ideal (Sc.client nodes) (Sc.server nodes) (Adaptive.go m resume out st)) F.initial <=. Sec.cost turns label tag) =
    let eq (u v:S.secret) : Lemma (R.inner nodes (Adaptive.go m resume out st) u v == R.inner nodes (wait m st nodes law go) u v) =
      same (Read.honest u) (Read.honest v) in
    R.ext nodes (Adaptive.go m resume out st) (wait m st nodes law go) eq;
    protected m st law client blank b k a network ser clear cfg width plan ticks (rd alg) fin t prior out nodes hash turns (expand alg) prf mac label tag in
  FStar.Classical.forall_intro at

// Combine and derive both handshake outputs in the simulator before the
// network resumes. Neither their read values nor the post-derivation store
// are chosen by the network.
let issued (m:V.model{X.realizes m.f}) (client_seed server_seed:Seed.seed)
  client blank b k a network ser clear cfg width d codec policy ticks rd fin (tools:P.handlers) hash turns
  (expand:(alg:C.aead_alg -> Tr.expand alg){forall alg key l. expand alg key l == Tr.native alg key l})
  (prf:PRF.hash{PRF.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) label tag fallback miss
  (stamp:Stamp.output) (p:Refresh.plan) (plan:Plan.plan) (out:H.receipt) raw server w rem :
  Lemma (requires PRF.prf prf 3 label /\ Mac.prf mac (turns+1) tag /\ 0.0R <=. Sec.cost turns label tag /\
    out.issued == Some (DH.encode (m.f.public server_seed),raw) /\ snd (fst stamp) == Some out /\
    p.peer == m.f.public client_seed /\ Refresh.select client d codec (snd (fst (fst stamp))) == Some p /\
    Commit.committed b blank stamp == Some (w,rem) /\
    (match snd (fst (fst stamp)) with | Vis.Guessed _ (Some (N.Drive id _ _)) _ -> id == server | _ -> False) /\
    P.plan_at client blank d codec policy (snd (fst (fst stamp))) == Some (p,plan) /\ Some? (tools plan))
    (ensures (let next = P.after client blank b k a network ser clear cfg width d codec policy ticks rd fin tools hash turns expand mac fallback in
      let pre = TLS.Mapping.initial,DX.written m.f server_seed (DX.written m.f client_seed TLS.Components.initial) in
      V.score m (Route.route client blank b k a d codec next miss stamp) pre F.initial <=. Sec.cost turns label tag)) =
  let next = P.after client blank b k a network ser clear cfg width d codec policy ticks rd fin tools hash turns expand mac fallback in
  let resume = Route.ready (Route.resume client blank b k a next miss stamp) in
  let u = DH.encode (m.f.public client_seed) in let y = DH.encode (m.f.public server_seed) in
  let bytes = Enc.from_bytes raw in let nodes = Sch.make_nodes u y bytes [] in let cost = Sec.cost turns label tag in
  committed m client blank b k a network ser clear cfg width d codec policy ticks rd fin tools hash turns
    expand prf mac label tag fallback miss stamp p plan out server w rem;
  assert (Adaptive.after_reads m nodes resume out F.initial cost);
  let bound (st:TLS.OutputSimulator.state{Private.honest nodes () st}) :
    Lemma (V.score m (HO.tail nodes out resume ()) st F.initial <=. cost) =
    Adaptive.bound m u y bytes nodes resume out st F.initial cost in
  FStar.Classical.forall_intro bound;
  HO.leaf m client_seed server_seed out resume F.initial cost;
  assert (Route.route client blank b k a d codec next miss stamp == HK.route u out resume Stop.miss)

module Public = Atlas.KeySchedule.ActiveOfferPublicPeer
module Offer = Atlas.KeySchedule.ActiveSharedOffer
module FS = Atlas.KeySchedule.ActiveFocusedStartup
module FR = Atlas.KeySchedule.ActiveFocusedRefresh
module Zero = Atlas.KeySchedule.ActivePairAdaptiveSelection
module J = Atlas.KeySchedule.ActivePairIdealPrefix

let miss (_:Stamp.output) : A.code = O.Ret false
let fallback (_:Stamp.output) (_:option (A.answer & A.answer)) (_:I.boundary E.local) : A.code = O.Ret false

private let issued_route client blank b k a d codec next (stamp:Stamp.output) u out :
  Lemma (requires Atlas.KeySchedule.ActiveOfferSchedule.peer client d codec (fst stamp) == Some u /\
    snd (fst stamp) == Some out /\ Some? out.H.issued)
    (ensures Route.route client blank b k a d codec next miss stamp ==
      HK.route u out (Route.ready (Route.resume client blank b k a next miss stamp)) Zero.miss) =
  let Some (_,_) = out.issued in ()

private let rejected (m:V.model) client blank b k a (stamp:Stamp.output) (out:H.receipt)
  (next:Route.after) (nodes:Sch.nodes) (cost:real{0.0R <=. cost}) :
  Lemma (requires forall kc ks cut. next stamp (Some (kc,ks)) cut == Zero.miss)
    (ensures Adaptive.after_reads m nodes (Route.ready (Route.resume client blank b k a next miss stamp)) out F.initial cost) =
  let resume = Route.ready (Route.resume client blank b k a next miss stamp) in
  let at st : Lemma (Gen.probability (Sc.ideal (Sc.client nodes) (Sc.server nodes) (Adaptive.go m resume out st)) F.initial <=. cost) =
    let go = Adaptive.go m resume out st in
    let per (u v:S.secret) : Lemma (R.inner nodes go u v <=. 0.0R) =
      let kc = Read.honest u in let ks = Read.honest v in let db = R.recorded nodes kc ks in
      assert (R.inner nodes go u v == V.score m (resume out kc ks) st db);
      match Commit.committed b blank stamp,snd (fst (fst stamp)) with
      | Some (w,rem),Vis.Guessed _ (Some (N.Drive server _ _)) _ ->
        let law = Commit.wait client server blank b k a rem w in let after = next stamp (Some (kc,ks)) in
        let each cut : Lemma (V.score m (after cut) st db <=. 0.0R) =
          eliminate forall kc ks cut. next stamp (Some (kc,ks)) cut == Zero.miss with kc ks cut;
          Zero.stopped m st db in
        FStar.Classical.forall_intro each;
        D.supported_all law (fun cut -> V.score m (after cut) st db <=. 0.0R);
        V.sampled m law after st db 0.0R;
        assert (resume out kc ks == O.bind (O.sample law) after)
      | _ -> Zero.stopped m st db in
    FStar.Classical.forall_intro_2 per;
    R.upper nodes go 0.0R in
  FStar.Classical.forall_intro at

let stamped (m:V.model{X.realizes m.f}) (client_seed:FS.draw) (server_seed:Seed.seed)
  client blank b k a network ser clear cfg width d codec policy ticks rd fin (tools:P.handlers) hash turns
  (expand:(alg:C.aead_alg -> Tr.expand alg){forall alg key l. expand alg key l == Tr.native alg key l})
  (prf:PRF.hash{PRF.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) label tag
  (public:Offer.output{Public.retained (FS.pk m.f client_seed) public}) (p:Refresh.plan{Refresh.select client d codec (snd public) == Some p})
  (random:FR.nonce) :
  Lemma (requires PRF.prf prf 3 label /\ Mac.prf mac (turns+1) tag /\ 0.0R <=. Sec.cost turns label tag)
    (ensures (let y = DH.encode (m.f.public server_seed) in
      let out = H.finish p.build (H.probe m.f p.peer) p.room p.cap p.ticks random y in
      let stamp:Stamp.output = ((public,Some out),Some true) in
      let next = P.after client blank b k a network ser clear cfg width d codec policy ticks rd fin tools hash turns expand mac fallback in
      let route = Public.guard client d codec (Route.route client blank b k a d codec next miss) in
      let pre = TLS.Mapping.initial,DX.written m.f server_seed (FS.state m.f TLS.Components.initial client_seed) in
      V.score m (route stamp) pre F.initial <=. Sec.cost turns label tag)) =
  let y = DH.encode (m.f.public server_seed) in let out = H.finish p.build (H.probe m.f p.peer) p.room p.cap p.ticks random y in
  let stamp:Stamp.output = ((public,Some out),Some true) in let cost = Sec.cost turns label tag in
  let next = P.after client blank b k a network ser clear cfg width d codec policy ticks rd fin tools hash turns expand mac fallback in
  let resume = Route.ready (Route.resume client blank b k a next miss stamp) in
  let pre = TLS.Mapping.initial,DX.written m.f server_seed (FS.state m.f TLS.Components.initial client_seed) in
  if not (Public.accepted client d codec stamp) then Zero.stopped m pre F.initial else (
    Public.matched client d codec (FS.pk m.f client_seed) stamp;
    let Some sk = client_seed in DH.roundtrip (m.f.public sk);
    let Some (pk,raw) = out.issued in let u = DH.encode (m.f.public sk) in let bytes = Enc.from_bytes raw in
    assert (p.peer == m.f.public sk /\ pk == y);
    let nodes = Sch.make_nodes u y bytes [] in
    let rejected_path (_:unit{forall kc ks cut. next stamp (Some (kc,ks)) cut == Zero.miss}) :
      Lemma (V.score m (Route.route client blank b k a d codec next miss stamp) pre F.initial <=. cost) =
      rejected m client blank b k a stamp out next nodes cost;
      let bound (st:TLS.OutputSimulator.state{Private.honest nodes () st}) :
        Lemma (V.score m (HO.tail nodes out resume ()) st F.initial <=. cost) =
        Adaptive.bound m u y bytes nodes resume out st F.initial cost in
      FStar.Classical.forall_intro bound;
      HO.leaf m sk server_seed out resume F.initial cost;
      issued_route client blank b k a d codec next stamp u out in
    match P.plan_at client blank d codec policy (snd public) with
    | None -> rejected_path ()
    | Some (selected,plan) ->
      let Vis.Guessed world (Some (N.Drive server o cap)) rem = snd public in
      assert (selected == p);
      match tools plan with | None -> rejected_path () | Some t ->
      Refresh.selected_cell client d codec world server o cap rem p;
      assert (N.Output? out.reply);
      let Some (w,r) = Commit.committed b blank stamp in
      issued m sk server_seed client blank b k a network ser clear cfg width d codec policy ticks rd fin tools hash turns
        expand prf mac label tag fallback miss stamp p plan out raw server w r)

module Prefix = Atlas.KeySchedule.ActiveOfferIdealPrefix
module Start = Atlas.KeySchedule.ActiveClientStart
module DB = TLS.Components
module Stopped = SSProve.Stopped

let point (m:V.model{X.realizes m.f}) client blank b k a network ser clear cfg width d codec policy ticks rd fin
  (tools:P.handlers) hash turns
  (expand:(alg:C.aead_alg -> Tr.expand alg){forall alg key l. expand alg key l == Tr.native alg key l})
  (prf:PRF.hash{PRF.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) label tag (_:unit{not TLS13.KEX.client_offers_hybrid})
  (path:Refresh.path{Public.from_start m.f () (fst path) /\ Refresh.selected_on client blank d codec path}) :
  Lemma (requires PRF.prf prf 3 label /\ Mac.prf mac (turns+1) tag /\ 0.0R <=. Sec.cost turns label tag)
    (ensures (let next = P.after client blank b k a network ser clear cfg width d codec policy ticks rd fin tools hash turns expand mac fallback in
      let go = Public.guard client d codec (Route.route client blank b k a d codec next miss) in
      Prefix.observation m go TLS.Mapping.initial F.initial (Stamp.projection client blank m.f DB.initial () path) <=. Sec.cost turns label tag)) =
  let t,v = path in let _,sk,_ = Start.unpack (fst t) in let public = Offer.report client blank (snd t) in
  let db = FS.state m.f DB.initial sk in
  assert (Public.retained (FS.pk m.f sk) public);
  match v with
  | Refresh.Skipped | Refresh.Attempt _ None -> Zero.stopped m (TLS.Mapping.initial,db) F.initial
  | Refresh.Attempt p (Some draw) ->
    H.sizes draw;
    stamped m sk (H.exponent draw) client blank b k a network ser clear cfg width d codec policy ticks rd fin tools hash turns
      expand prf mac label tag public p (FStar.Seq.slice draw 0 32)

module Profile = Atlas.KeySchedule.ActivePairOfferCoupling
module Cut = Atlas.KeySchedule.ActivePairOfferStartup
module Client = Atlas.KeySchedule.ClientHelloSampling
module Size = FStar.SizeT

let ideal (m:V.model{X.realizes m.f}) client blank b k a (pf:Profile.profile{Profile.dispatch pf k})
  (z:Cut.cut client pf) (pub:Client.p256_public_function{Client.realizes_p256 pub})
  d codec policy rd fin (tools:P.handlers) hash turns
  (expand:(alg:C.aead_alg -> Tr.expand alg){forall alg key l. expand alg key l == Tr.native alg key l})
  (prf:PRF.hash{PRF.realizes prf}) (mac:Mac.mac{Mac.realizes mac}) label tag (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (requires PRF.prf prf 3 label /\ Mac.prf mac (turns+1) tag /\ 0.0R <=. Sec.cost turns label tag)
    (ensures (let wait = Offer.shadow client blank b k a pf z.ticks z.ep.physical (Cut.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
      let pre = Stamp.program client d codec m.f policy (Offer.program pf.cfg pub policy z.st.world.rng wait) in
      let next = P.after client blank b k a (Size.v pf.network) pf.ser pf.clear pf.cfg pf.width d codec policy (Size.v pf.other)
        rd fin tools hash turns expand mac fallback in
      let go = Public.guard client d codec (Route.route client blank b k a d codec next miss) in
      V.score m (O.bind pre go) (TLS.Mapping.initial,DB.initial) F.initial <=. Sec.cost turns label tag)) =
  let wait = Offer.shadow client blank b k a pf z.ticks z.ep.physical (Cut.ahead z) z.st.world z.cell z.offered z.cap z.skip z.fuel in
  let start = Offer.program pf.cfg pub policy z.st.world.rng wait in let prior = Offer.joint b k a z m.f pub policy in
  let next = P.after client blank b k a (Size.v pf.network) pf.ser pf.clear pf.cfg pf.width d codec policy (Size.v pf.other)
    rd fin tools hash turns expand mac fallback in
  let go = Public.guard client d codec (Route.route client blank b k a d codec next miss) in
  Offer.sampled client blank b k a pf z m.f pub policy m.pr m.parse DB.initial;
  Stamp.composed client blank d codec m.f policy m.pr m.parse DB.initial () start prior;
  Public.joint b k a z m.f pub policy ();
  let each (t:Refresh.path{Public.from_start m.f () (fst t) /\ Refresh.selected_on client blank d codec t}) :
    Lemma (Prefix.observation m go TLS.Mapping.initial F.initial (Stamp.projection client blank m.f DB.initial () t) <=. Sec.cost turns label tag) =
    point m client blank b k a (Size.v pf.network) pf.ser pf.clear pf.cfg pf.width d codec policy (Size.v pf.other)
      rd fin tools hash turns expand prf mac label tag () t in
  FStar.Classical.forall_intro each;
  Prefix.projected m client blank d codec pf.cfg pub policy z.st.world.rng wait () prior go (Sec.cost turns label tag)
