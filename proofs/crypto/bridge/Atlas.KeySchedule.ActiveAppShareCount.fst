module Atlas.KeySchedule.ActiveAppShareCount

// An explicit bound for the retroactive share-collision expense of
// `ActiveAppShareRounds` (BDEFKK's DH-share uniqueness term). A server tick
// is one native handshake-trace step whose local execution has at most one
// local step, so it reports at most one produced server Finished, hence at
// most one prior share. A fresh client share hits a prior share with
// probability at most `per_share` each, and the expense over `n` remaining
// turns is at most `n * (|past| + n) * per_share`.

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Cut = Atlas.KeySchedule.ActiveCut
module P = Atlas.KeySchedule.ActiveTraceProjection
module D = SSProve.Distribution
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module L = FStar.List.Tot
module H = TLS13.Impl.Server.HandshakeTrace
module SM = Atlas.KeySchedule.ActiveServerMilestone
module SJ = Atlas.KeySchedule.ActiveServerJournal
module Sg = Atlas.KeySchedule.Signing
module FC = Atlas.KeySchedule.ActiveFinishedCut
module O = Atlas.KeySchedule.ActiveAppShareOrigin
module Source = Atlas.KeySchedule.ActiveSigningSource
module SP = Atlas.KeySchedule.ActiveServerProvisioning
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module X = Atlas.KeySchedule.X25519
module Risk = Atlas.KeySchedule.ActiveAppShareRisk
module SR = Atlas.KeySchedule.ActiveAppShareRounds
module Pre = Atlas.KeySchedule.X25519Preimage
module Prior = Atlas.KeySchedule.ActiveSharedPreplay
module DH = Atlas.KeySchedule.DH
module E = Atlas.KeySchedule.Entropy
module TC = Atlas.KeySchedule.ActiveAppTurnCoverage

#push-options "--fuel 2 --ifuel 2"
let one_share (c:N.credential{SJ.profile c}) (f:Sg.functions{Sg.realizes c.identity c.scalar f})
  (s:H.step{H.valid c.identity c.scalar s}) : Lemma (L.length (O.shares (SM.milestones c f s)) <= 1) =
  match s.action with
  | H.Local _ steps -> (match steps with
    | [] -> ()
    | [x] -> assert (SM.local c f s.before s.after [x] == L.append (SM.produced c f x) [])
    | _ -> ())
  | _ -> ()
#pop-options

let rec bounded (ts:list FC.tick) : Lemma (requires FC.native ts)
  (ensures L.length (O.prior_shares ts) <= L.length ts) (decreases ts) =
  match ts with
  | [] -> ()
  | h::prior -> bounded prior;
    match h with
    | Cut.Quiet _ -> ()
    | Cut.Ran _ cell _ _ _ q -> match cell.side with
      | N.Client -> ()
      | N.Server ->
        if FStar.IndefiniteDescription.strong_excluded_middle (Atlas.KeySchedule.ActiveSessionFlight.idle h) then
          FStar.List.Tot.Properties.append_length (O.shares q.milestones) (O.prior_shares prior) else
        eliminate exists (src:Atlas.KeySchedule.ActiveAuthBranches.source) (s:H.step). FC.witnesses h src s
        with (one_share src.cred src.signer s;
          FStar.List.Tot.Properties.append_length (O.shares q.milestones) (O.prior_shares prior))

let at_state (v:N.kernel CS.connection_state{Source.initializes v /\ SP.initializes v})
  (inv:Guard.domain EP.local)
  (k:N.kernel EP.local{P.setup EP.project k v /\ Guard.initializes inv k /\
    Guard.implements inv k EP.project (Source.contract v)})
  (st:T.state EP.local{T.invariant k st}) :
  Lemma (L.length (O.prior_shares (P.trace EP.project st.past)) <= L.length st.past) =
  Guard.from_history inv EP.project (Source.contract v) k st;
  let ts = P.trace EP.project st.past in
  P.chain EP.project st.past; P.starts EP.project k v st.past; P.logs EP.project st.past;
  Source.valid_positive k st.past; Source.trace_positive EP.project st.past;
  Source.derive_steps v ts; SP.derive v ts; bounded ts

private let mono (#a:Type0) (d:D.dist a) (p q:a -> Tot bool) :
  Lemma (requires forall x. p x ==> q x) (ensures D.probability d p <=. D.probability d q) =
  D.supported_all d (fun x -> D.indicator p x <=. D.indicator q x);
  D.expect_mono d (D.indicator p) (D.indicator q)

private let per_share_unfold () : Lemma (TC.per_share == 64.0R *. SSProve.Word.point_mass 256) =
  assert (TC.per_share == 64.0R *. SSProve.Word.point_mass 256)

private let bridge (f:X.functions{X.realizes f}) (x:TLS13.Crypto.Spec.x25519_public) :
  Lemma (D.probability #(B.bytes_of_len 32) (E.sample 32) (Prior.point #TLS13.Crypto.Spec.x25519_private (Prior.public f) (DH.encode x)) ==
    D.probability #TLS13.Crypto.Spec.x25519_private (E.sample 32) (Prior.point #TLS13.Crypto.Spec.x25519_private (Prior.public f) (DH.encode x))) =
  assert (D.probability #(B.bytes_of_len 32) (E.sample 32) (Prior.point #TLS13.Crypto.Spec.x25519_private (Prior.public f) (DH.encode x)) ==
    D.probability #TLS13.Crypto.Spec.x25519_private (E.sample 32) (Prior.point #TLS13.Crypto.Spec.x25519_private (Prior.public f) (DH.encode x)))
    by (FStar.Tactics.V2.trefl ())

private let point (f:X.functions{X.realizes f}) (x:TLS13.Crypto.Spec.x25519_public) :
  Lemma (D.probability #(B.bytes_of_len 32) (E.sample 32) (Risk.point f x) <=. TC.per_share) =
  mono #(B.bytes_of_len 32) (E.sample 32) (Risk.point f x) (Prior.point #TLS13.Crypto.Spec.x25519_private (Prior.public f) (DH.encode x));
  Pre.point f (DH.encode x);
  bridge f x;
  per_share_unfold ()

// Stated for an abstract law so that unfolding never evaluates `E.sample 32`.
private let charge_cons (d:D.dist (B.bytes_of_len 32)) (f:X.functions) (x:TLS13.Crypto.Spec.x25519_public)
  (tl:list TLS13.Crypto.Spec.x25519_public) :
  Lemma (Risk.charge d f (x::tl) == D.probability d (Risk.point f x) +. Risk.charge d f tl) =
  assert (Risk.charge d f (x::tl) == D.probability d (Risk.point f x) +. Risk.charge d f tl)
    by (FStar.Tactics.V2.trefl ())

private let rec charge (f:X.functions{X.realizes f}) (xs:list TLS13.Crypto.Spec.x25519_public) :
  Lemma (Risk.charge (E.sample 32) f xs <=. of_int (L.length xs) *. TC.per_share) (decreases xs) =
  match xs with
  | [] -> ()
  | x::tl -> point f x; charge f tl;
    charge_cons (E.sample 32) f x tl;
    assert (of_int (L.length xs) == of_int (L.length tl) +. 1.0R);
    assert (of_int (L.length xs) *. TC.per_share == of_int (L.length tl) *. TC.per_share +. TC.per_share)

let risk (f:X.functions{X.realizes f}) (xs:list TLS13.Crypto.Spec.x25519_public) :
  Lemma (Risk.risk f xs <=. of_int (L.length xs) *. TC.per_share) =
  Risk.image_bound (E.sample 32) f xs; charge f xs

private let scaled (m n:nat) : Lemma (requires m <= n) (ensures of_int m *. TC.per_share <=. of_int n *. TC.per_share) =
  SSProve.Word.point_mass_bounds 256

let price (f:X.functions{X.realizes f}) (b:N.limits) (st:T.state EP.local) (act:N.action) :
  Lemma (requires L.length (O.prior_shares (P.trace EP.project st.past)) <= L.length st.past)
    (ensures SR.price f b st act <=. of_int (L.length st.past) *. TC.per_share) =
  let xs = O.prior_shares (P.trace EP.project st.past) in
  risk f xs; scaled 0 (L.length st.past); scaled (L.length xs) (L.length st.past)

// ceiling(n, l) = n * (l + n) * per_share.
let ceiling (n l:nat) : real = of_int (n * (l + n)) *. TC.per_share

private let ceiling_step (n:pos) (l:nat) :
  Lemma (of_int l *. TC.per_share +. ceiling (n - 1) (l + 1) <=. ceiling n l) =
  SSProve.Word.point_mass_bounds 256;
  assert ((n - 1) * (l + 1 + (n - 1)) + l <= n * (l + n));
  assert (of_int ((n - 1) * (l + 1 + (n - 1))) +. of_int l ==
    of_int ((n - 1) * (l + 1 + (n - 1)) + l))

private let ceiling_nonneg (n l:nat) : Lemma (0.0R <=. ceiling n l) = SSProve.Word.point_mass_bounds 256

private let bounded_expect (#a:Type0) (d:N.law a) (g:a -> Tot real) (c:real) :
  Lemma (requires forall x. g x <=. c) (ensures D.expect d g <=. c) =
  D.supported_all d (fun x -> g x <=. c);
  D.expect_mono d g (fun _ -> c); Atlas.KeySchedule.EntropyFactor.constant d c

private let unfold_expense (f:X.functions) (b:N.limits) (k:N.kernel EP.local) (a:N.strategy)
  (n:pos) (st:T.state EP.local{not (SR.alarm st)}) :
  Lemma (SR.expense f b k a n st == D.expect (a st.world.public_log) (SR.charge_at f b k st (SR.expense f b k a (n-1)))) =
  assert_norm (SR.expense f b k a n st == (if n = 0 || SR.alarm st then 0.0R else
    D.expect (a st.world.public_log) (SR.charge_at f b k st (SR.expense f b k a (n-1)))))

private let zero_expense (f:X.functions) (b:N.limits) (k:N.kernel EP.local) (a:N.strategy)
  (n:nat) (st:T.state EP.local) :
  Lemma (requires n = 0 \/ SR.alarm st) (ensures SR.expense f b k a n st == 0.0R) =
  assert_norm (SR.expense f b k a n st == (if n = 0 || SR.alarm st then 0.0R else
    D.expect (a st.world.public_log) (SR.charge_at f b k st (SR.expense f b k a (n-1)))))

private let add_le (a b x y z:real) :
  Lemma (requires a <=. x /\ b <=. y /\ x +. y <=. z) (ensures a +. b <=. z) = ()

private let supported_expect (#a:Type0) (d:N.law a) (g:a -> Tot real) (c:real) :
  Lemma (requires D.supported d (fun x -> g x <=. c)) (ensures D.expect d g <=. c) =
  D.expect_mono d g (fun _ -> c); Atlas.KeySchedule.EntropyFactor.constant d c

private let both (#a:Type0) (d:D.dist a) (p q r:a -> prop) :
  Lemma (requires D.supported d p /\ D.supported d q /\ (forall x. p x /\ q x ==> r x)) (ensures D.supported d r) =
  D.supported_conj d p q; D.supported_mono d (fun x -> p x /\ q x) r

let rec expense (f:X.functions{X.realizes f}) (b:N.limits) (k:N.kernel EP.local) (a:N.strategy)
  (n:nat) (st:T.state EP.local{T.invariant k st}) :
  Lemma (requires forall (u:T.state EP.local). T.invariant k u ==>
      L.length (O.prior_shares (P.trace EP.project u.past)) <= L.length u.past)
    (ensures SR.expense f b k a n st <=. ceiling n (L.length st.past)) (decreases n) =
  ceiling_nonneg n (L.length st.past);
  if n = 0 || SR.alarm st then zero_expense f b k a n st else (
    let l = L.length st.past in
    let rest = SR.expense f b k a (n-1) in
    let one (choice:option N.action) : Lemma (SR.charge_at f b k st rest choice <=. ceiling n l) =
      match choice with
      | None -> ()
      | Some act ->
        let d = T.step b k st act in
        let each (u:T.state EP.local) : Lemma ((T.invariant k st ==> T.invariant k u) /\ L.length u.past == 1 + L.length st.past ==>
          rest u <=. ceiling (n-1) (l+1)) =
          if T.invariant k u && L.length u.past = 1 + l then expense f b k a (n-1) u in
        FStar.Classical.forall_intro each;
        both d (fun u -> T.invariant k st ==> T.invariant k u) (fun u -> L.length u.past == 1 + L.length st.past)
          (fun u -> rest u <=. ceiling (n-1) (l+1));
        supported_expect d rest (ceiling (n-1) (l+1));
        assert (SR.charge_at f b k st rest (Some act) == SR.price f b st act +. D.expect d rest);
        assert (L.length (O.prior_shares (P.trace EP.project st.past)) <= L.length st.past);
        price f b st act; ceiling_step n l;
        add_le (SR.price f b st act) (D.expect d rest) (of_int l *. TC.per_share) (ceiling (n-1) (l+1)) (ceiling n l) in
    FStar.Classical.forall_intro one;
    bounded_expect (a st.world.public_log) (SR.charge_at f b k st rest) (ceiling n l);
    unfold_expense f b k a n st)

let initial (f:X.functions{X.realizes f}) (b:N.limits) (v:N.kernel CS.connection_state{Source.initializes v /\ SP.initializes v})
  (inv:Guard.domain EP.local)
  (k:N.kernel EP.local{P.setup EP.project k v /\ Guard.initializes inv k /\
    Guard.implements inv k EP.project (Source.contract v)}) (a:N.strategy) :
  Lemma (SR.expense f b k a b.actions {T.past=[];world=N.initial b} <=. ceiling b.actions 0) =
  let each (u:T.state EP.local) : Lemma (T.invariant k u ==>
      L.length (O.prior_shares (P.trace EP.project u.past)) <= L.length u.past) =
    if T.invariant k u then at_state v inv k u in
  FStar.Classical.forall_intro each;
  assert (T.invariant k {T.past=[];world=N.initial b});
  expense f b k a b.actions {T.past=[];world=N.initial b}
