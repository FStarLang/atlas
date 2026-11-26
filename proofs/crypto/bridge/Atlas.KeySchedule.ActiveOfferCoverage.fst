module Atlas.KeySchedule.ActiveOfferCoverage

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module L = Atlas.KeySchedule.ActiveBufferedEndpoint
module Name = Atlas.KeySchedule.ActivePairCutName
module Names = Atlas.KeySchedule.ActiveSessionNames
module Pull = Atlas.KeySchedule.ActivePairStartupResidual
module A = Atlas.KeySchedule.ActiveSharedOffer
module W = Atlas.KeySchedule.ActiveSharedWait
module J = Atlas.KeySchedule.ActivePairOfferJournal
module R = Atlas.KeySchedule.ActiveOfferRefresh
module Init = Atlas.KeySchedule.ActiveClientStart
module Cut = Atlas.KeySchedule.ActivePairOfferStartup
module Sample = Atlas.KeySchedule.ClientStartupSampling
module Startup = Atlas.KeySchedule.ActiveClassicalStartupCut
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Dispatch = Atlas.KeySchedule.ActiveEndpointStartup
module D = SSProve.Distribution
module B = TLS13.Bytes

let named client (nm:B.bytes) (k:N.kernel L.local) (st:T.state L.local) =
  Name.named client nm st.world /\ Names.tracks k st.world

let step client nm b k (st:T.state L.local{named client nm k st}) act :
  Lemma (D.supported (T.step b k st act) (named client nm k)) =
  let d = T.step b k st act in Name.preserve client nm b k st act; Names.step b k st.world act;
  Pull.pull d (fun (u:T.state L.local) -> u.world) (Names.tracks k);
  D.supported_conj d (fun u -> Name.named client nm u.world) (fun u -> Names.tracks k u.world);
  D.supported_mono d (fun u -> Name.named client nm u.world /\ Names.tracks k u.world) (named client nm k)

let invariant (#client:N.sid) #profile b k a (z:Cut.cut client profile) x p policy (inv:T.state L.local -> prop) :
  Lemma (requires inv z.st /\ (forall u act. inv u ==> D.supported (T.step b k u act) inv) /\
      D.map #Sample.outcome #(T.state L.local) (W.after b k z x p) (Init.sample policy z.st.world.rng) ==
        T.step b k z.st (N.Drive client z.offered z.cap))
    (ensures D.supported (A.joint b k a z x p policy) (fun path -> inv (J.state_at (snd (snd path))))) =
  let draws = Init.sample policy z.st.world.rng in let post = W.after b k z x p in
  let branch = A.branch b k a z x p in let ok (path:A.path) = inv (J.state_at (snd (snd path))) in
  let one (v:Sample.outcome{inv (post v)}) : Lemma (D.supported (branch v) ok) =
    let loc = A.start z (A.receipt z x p v) in let dist = A.until client b k a profile loc z.skip z.fuel (post v) in
    A.preserve client b k a profile inv loc z.skip z.fuel (post v);
    D.supported_mono dist (fun t -> inv (J.state_at (snd t))) (fun t -> ok (A.tagged v t));
    D.supported_map #A.frontier #A.path dist (A.tagged v) ok in
  eliminate forall u act. inv u ==> D.supported (T.step b k u act) inv with z.st (N.Drive client z.offered z.cap);
  Pull.pull #Sample.outcome #(T.state L.local) (Init.sample policy z.st.world.rng) (W.after b k z x p) inv;
  FStar.Classical.forall_intro one;
  D.supported_mono (Init.sample policy z.st.world.rng) (fun v -> inv (W.after b k z x p v))
    (fun v -> D.supported (branch v) ok); D.supported_bind draws branch ok

module Table = Atlas.KeySchedule.ActiveOfferHandlers
module Sel = Atlas.KeySchedule.ActivePairRefreshSelect
module Flight = Atlas.KeySchedule.ServerFlight
module Domain = Atlas.KeySchedule.ActivePairServerDomain
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Sign = Atlas.KeySchedule.ActiveSigningSource
module CS = TLS13.Spec.StateMachine
module P = Atlas.KeySchedule.ActiveOfferProtectedBoundary
module Tools = Atlas.KeySchedule.ActivePairFlightTools
module Alias = Atlas.KeySchedule.ActiveAliases
module Pre = Atlas.KeySchedule.ActiveClassicalPreplay
module SZ = FStar.SizeT

let at_boundary client nm blank k cfg capacity limit d f policy z =
  let v = Atlas.KeySchedule.ActivePairOfferCoupling.leaf client blank z in
  Some? (R.select client d f v) ==> (match P.plan_at client blank d f policy v with
    | None -> False | Some (_,p) -> let g = Table.provision client nm k cfg capacity limit policy in
      Some? (g p) /\ g p == Tools.selected client k p cfg capacity limit policy)

let usable client nm blank k cfg capacity limit d f policy (path:A.path) =
  at_boundary client nm blank k cfg capacity limit d f policy (snd (snd path))

let local_coverage client nm blank k cfg capacity limit d f policy
  (spec:N.kernel CS.connection_state{Domain.admissible k spec /\ Proj.setup L.project k spec /\ Sign.initializes spec})
  (cc:N.credential{N.lookup nm k.credentials == Some cc})
  (chains:unit{Table.populated k})
  (z:J.boundary L.local{named client nm k (J.state_at z)}) :
  Lemma (at_boundary client nm blank k cfg capacity limit d f policy z) =
  match z with | J.Drive _ _ _ _ _ | J.Ended _ -> ()
  | J.Guess st ch rem -> match ch with | None -> () | Some act ->
    match act with | N.Drive i o cap -> Table.at_guess client nm blank k cfg capacity limit policy d f spec st cc i o cap rem ()
    | _ -> ()

let initialized #pub #time #n #count keys bs (f:EP.parameters pub time n) clock tail
  (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (requires Pre.bounded_directory (Alias.directory #count #keys bs))
    (ensures Table.populated (EP.kernel #pub #time #n #count keys bs f clock tail ())) =
  let k = EP.kernel keys bs f clock tail () in
  let chain (sn:B.bytes) (cr:N.credential) : Lemma (N.lookup sn k.credentials == Some cr ==>
    (exists (c:Flight.chain). Sel.certificate (k.init_server sn cr).conn == Some #B.bytes c)) =
    if N.lookup sn k.credentials == Some cr then (
      Atlas.KeySchedule.ActiveRefreshChain.nonempty cr.identity;
      assert (B.length cr.identity <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len);
      introduce exists (c:Flight.chain). Sel.certificate (k.init_server sn cr).conn == Some #B.bytes c with cr.identity and ()) in
  introduce forall (nm:B.bytes) (cr:N.credential). N.lookup nm k.credentials == Some cr ==>
    (exists (c:Flight.chain). Sel.certificate (k.init_server nm cr).conn == Some #B.bytes c)
    with (chain nm cr)

let covered #pub #time #n #count keys bs (f:EP.parameters pub time n) clock tail
  (_:unit{not TLS13.KEX.client_offers_hybrid}) client blank (b:N.limits) a nm
  (z:Cut.cut client (f.profiles nm){Dispatch.select z.ep /\ z.st.world.work_left > 0})
  (spec:N.kernel CS.connection_state) pr parse db :
  Lemma (requires (let k = EP.kernel #pub #time #n #count keys bs f clock tail () in
      named client nm k z.st /\ Some? (N.lookup nm k.credentials) /\ Pre.bounded_directory k.credentials /\
      Domain.admissible k spec /\ Proj.setup L.project k spec /\ Sign.initializes spec))
    (ensures (let k = EP.kernel keys bs f clock tail () in let d = Alias.directory bs in let pf = f.profiles nm in
      D.supported (A.joint b k a z f.x f.p256 f.policy)
        (usable client nm blank k pf.cfg f.room b.actions d f.hello f.policy))) =
  let k = EP.kernel keys bs f clock tail () in let d = Alias.directory bs in let pf = f.profiles nm in
  let inv = named client nm k in
  Startup.cut keys bs f clock tail b client z.offered z.cap z.st z.cell z.ticks z.ep pr parse db;
  let draws = Init.sample f.policy z.st.world.rng in
  D.bind_ext #Sample.outcome #(T.state L.local) (Init.sample f.policy z.st.world.rng)
    (fun v -> D.Return (Atlas.KeySchedule.ActiveSharedRefresh.advance b (EP.kernel keys bs f clock tail ()) client z.offered z.cap z.st z.cell
      (Atlas.KeySchedule.ActiveSharedStartup.quantum z.ticks z.ep f.x f.p256 (min z.offered (B.length z.cell.pending)) z.cap v)))
    (fun v -> D.Return (W.after b (EP.kernel keys bs f clock tail ()) z f.x f.p256 v));
  introduce forall u act. inv u ==> D.supported (T.step b k u act) inv with (if inv u then step client nm b k u act);
  invariant b (EP.kernel keys bs f clock tail ()) a z f.x f.p256 f.policy inv;
  initialized keys bs f clock tail ();
  let Some cc = N.lookup nm k.credentials in
  let good = usable client nm blank k pf.cfg f.room b.actions d f.hello f.policy in
  let one (path:A.path{inv (J.state_at (snd (snd path)))}) : Lemma (good path) =
    local_coverage client nm blank k pf.cfg f.room b.actions d f.hello f.policy spec cc () (snd (snd path)) in
  FStar.Classical.forall_intro one;
  D.supported_mono (A.joint b k a z f.x f.p256 f.policy) (fun path -> inv (J.state_at (snd (snd path)))) good
