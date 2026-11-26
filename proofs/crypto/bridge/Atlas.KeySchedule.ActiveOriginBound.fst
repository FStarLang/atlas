module Atlas.KeySchedule.ActiveOriginBound

open FStar.Real
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module CS = TLS13.Spec.StateMachine
module P = Atlas.KeySchedule.ActiveTraceProjection
module S = Atlas.KeySchedule.ActiveSigningSource
module K = Atlas.KeySchedule.ActiveCutGuess
module Cut = Atlas.KeySchedule.ActiveCut
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module A = Atlas.KeySchedule.ActiveReportHandle
module Rep = Atlas.KeySchedule.ActiveFirstReport
module G = Atlas.KeySchedule.ActiveGhostScore
module R = Atlas.KeySchedule.ActiveRefreshReplay
module D = SSProve.Distribution
module H = Atlas.KeySchedule.ActiveCollisionReport
module Client = Atlas.KeySchedule.ActiveClientSession
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module Pre = Atlas.KeySchedule.ActivePreplay
module Loss = Atlas.KeySchedule.ActiveSchedulerLoss
module L = FStar.List.Tot

let server_first (st:T.state E.local) : GTot bool =
  match K.first_bad st.past with | None -> false | Some (_,i) ->
    match Cut.first i st.past with | None -> false | Some raw ->
      let r = P.cut E.project raw in
      match A.report_address r with | None -> false | Some h ->
        match HR.replay r.prior h with | None -> false | Some e -> e.origin.side = N.Server

let remaining (h:H.hash) (st:T.state E.local) : GTot bool =
  Rep.Finished? (Rep.report E.project h st) && not (R.alarm st) && server_first st

unfold let client_history (v:N.kernel CS.connection_state) (st:T.state E.local) =
  let ts = P.trace E.project st.past in
  P.steps Client.contract ts /\ Chain.chain ts /\ Start.firsts v ts

let partition (v:N.kernel CS.connection_state{forall nm.
    Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client nm)}) (h:H.hash) (st:T.state E.local)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid /\ Rep.faithful E.project h st /\ client_history v st)
    (ensures Rep.Finished? (Rep.report E.project h st) ==> remaining h st || R.alarm st) =
  match Rep.report E.project h st with | Rep.Finished msg tag ->
    let Some (_,i) = K.first_bad st.past in let Some raw = Cut.first i st.past in
    let r = P.cut E.project raw in let ts = P.trace E.project st.past in
    P.first E.project i st.past;
    Client.first_steps v i ts;
    HR.terminal ts i r msg tag;
    let Some key = A.report_address r in let Some e = HR.replay r.prior key in
    (match e.origin.side with | N.Client | N.Server -> ())
  | _ -> ()

private let weighted (p:real{0.0R <=. p /\ p <=. 1.0R}) (a b c e f g:real)
  : Lemma (requires a <=. b +. c /\ e <=. f +. g)
    (ensures p *. a +. (1.0R -. p) *. e <=.
      (p *. b +. (1.0R -. p) *. f) +. (p *. c +. (1.0R -. p) *. g)) = ()

let rec account (#s:Type0) (f:s -> GTot Rep.outcome) (x y:s -> GTot bool) (d:D.dist s)
  : Lemma (requires D.supported d (fun st -> Rep.Finished? (f st) ==> x st || y st))
    (ensures D.probability (Rep.observe f d) Rep.Finished? <=.
      G.probability d x +. G.probability d y) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r -> account f x y l; account f x y r
  | D.Weighted p l r ->
    account f x y l; account f x y r;
    weighted (D.weight_value p) (D.probability (Rep.observe f l) Rep.Finished?)
      (G.probability l x) (G.probability l y) (D.probability (Rep.observe f r) Rep.Finished?)
      (G.probability r x) (G.probability r y)

let authentication (h:H.hash{H.realizes h}) (b:N.limits)
  (v:N.kernel CS.connection_state{S.initializes v /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\
    Atlas.KeySchedule.ActiveClientProvisioning.trust v /\
    (forall nm. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client nm))})
  (k:N.kernel E.local{P.setup E.project k v /\ P.implements k E.project (S.contract v) /\
    P.implements k E.project Client.contract /\ Pre.covers b k}) (a:N.strategy)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let d = T.experiment b k a in let reports = Rep.observe (Rep.report E.project h) d in
      N.auth_probability b k a <=.
        D.probability reports Rep.Signature? +. D.probability reports Rep.Collision? +.
        G.probability d (remaining h) +. of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256)) =
  let d = T.experiment b k a in
  Rep.authentication E.project h b v k a;
  P.provisioned E.project Client.contract b k v a;
  D.supported_conj d (Rep.faithful E.project h) (fun st -> client_history v st);
  let one (st:T.state E.local) : Lemma (Rep.faithful E.project h st /\ client_history v st ==>
      (Rep.Finished? (Rep.report E.project h st) ==> remaining h st || R.alarm st)) =
    if Rep.faithful E.project h st /\ client_history v st then partition v h st in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun st -> Rep.faithful E.project h st /\ client_history v st)
    (fun st -> Rep.Finished? (Rep.report E.project h st) ==> remaining h st || R.alarm st);
  account (Rep.report E.project h) (remaining h) R.alarm d;
  Pre.security b k a

unfold let branches (h:H.hash) (st:T.state E.local) : GTot real =
  let o = Rep.report E.project h st in
  D.indicator Rep.Signature? o +. D.indicator Rep.Collision? o +. G.indicator (remaining h) st

private let distribute (p a b c x y z:real) : Lemma
  (p *. (a +. b +. c) +. (1.0R -. p) *. (x +. y +. z) ==
    (p *. a +. (1.0R -. p) *. x) +. (p *. b +. (1.0R -. p) *. y) +. (p *. c +. (1.0R -. p) *. z)) = ()

private let rec combine (#s:Type0) (f:s -> GTot Rep.outcome) (g:s -> GTot bool) (d:D.dist s) : Lemma
  (let reports = Rep.observe f d in G.expect d (fun st ->
    D.indicator Rep.Signature? (f st) +. D.indicator Rep.Collision? (f st) +. G.indicator g st) ==
    D.probability reports Rep.Signature? +. D.probability reports Rep.Collision? +. G.probability d g)
  (decreases d) =
  match d with
  | D.Return _ | D.Abort -> ()
  | D.Choice l r -> combine f g l; combine f g r
  | D.Weighted p l r ->
    combine f g l; combine f g r;
    let a = Rep.observe f l in let b = Rep.observe f r in
    distribute (D.weight_value p) (D.probability a Rep.Signature?) (D.probability a Rep.Collision?)
      (G.probability l g) (D.probability b Rep.Signature?) (D.probability b Rep.Collision?) (G.probability r g)

let ready (z:N.setup E.local) =
  let (|_,k|) = z in
  exists (v:N.kernel CS.connection_state). S.initializes v /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\
    Atlas.KeySchedule.ActiveClientProvisioning.trust v /\ (forall nm. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client nm)) /\
    P.setup E.project k v /\ P.implements k E.project (S.contract v) /\ P.implements k E.project Client.contract /\ Pre.refresh_phase v k

private let prepared (z:N.setup E.local{ready z}) (b:N.limits) : Lemma (
  let (|_,k|) = z in Rep.ready E.project z /\ Pre.covers b k) =
  let (|pub,k|) = z in
  eliminate exists (v:N.kernel CS.connection_state). S.initializes v /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\
    Atlas.KeySchedule.ActiveClientProvisioning.trust v /\ (forall nm. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client nm)) /\
    P.setup E.project k v /\ P.implements k E.project (S.contract v) /\ P.implements k E.project Client.contract /\ Pre.refresh_phase v k
  with (
    Pre.coverage b v k;
    introduce exists (w:N.kernel CS.connection_state). S.initializes w /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes w /\
      Atlas.KeySchedule.ActiveClientProvisioning.trust w /\ (forall nm. Atlas.KeySchedule.ActiveNativeOffer.invariant (w.init_client nm)) /\
      P.setup E.project k w /\ P.implements k E.project (S.contract w) /\ P.implements k E.project Client.contract with v and ())

private let one_game (h:H.hash{H.realizes h}) (b:N.limits)
  (v:N.kernel CS.connection_state{S.initializes v /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\
    Atlas.KeySchedule.ActiveClientProvisioning.trust v /\
    (forall nm. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client nm))})
  (k:N.kernel E.local{P.setup E.project k v /\ P.implements k E.project (S.contract v) /\
    P.implements k E.project Client.contract /\ Pre.covers b k}) (a:N.strategy)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let d = T.experiment b k a in D.probability d T.bad <=. G.expect d (fun st -> branches h st) +.
      of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256)) =
  authentication h b v k a; T.authentication b k a;
  combine (Rep.report E.project h) (remaining h) (T.experiment b k a)

private let charge (n:nat) (p:real{0.0R <=. p}) : c:real{0.0R <=. c /\ c == of_int n *. p} = of_int n *. p

private let constant (p c:real) : Lemma (p *. c +. (1.0R -. p) *. c == c) = ()

private let rec mix (#t:Type0) (d:D.dist t) (f:t -> D.dist (T.state E.local)) (h:H.hash)
  (c:real{0.0R <=. c})
  : Lemma (requires D.supported d (fun v -> D.probability (f v) T.bad <=. G.expect (f v) (branches h) +. c))
    (ensures D.probability (D.bind d f) T.bad <=. G.expect (D.bind d f) (branches h) +. c)
    (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r -> mix l f h c; mix r f h c
  | D.Weighted p l r ->
    mix l f h c; mix r f h c;
    let a = D.bind l f in let b = D.bind r f in
    weighted (D.weight_value p) (D.probability a T.bad) (G.expect a (branches h)) c
      (D.probability b T.bad) (G.expect b (branches h)) c;
    constant (D.weight_value p) c

let sampled (#t:Type0) (h:H.hash{H.realizes h}) (b:N.limits)
  (setup:N.law (N.setup E.local){D.supported setup ready}) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let d = D.bind setup (Rep.trace_at b coins f) in
      D.probability (N.experiments b setup coins f N.Authentication) Rep.yes <=.
      G.expect d (branches h) +. of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256)) =
  SSProve.Word.point_mass_bounds 256;
  let c = charge (Loss.pairs 0 b.actions) (SSProve.Word.point_mass 256) in
  let at = Rep.trace_at b coins f in
  let one (z:N.setup E.local) : Lemma (ready z ==>
      D.probability (at z) T.bad <=. G.expect (at z) (branches h) +. c) =
    let (|pub,k|) = z in
    if ready z then (
      prepared z b;
      eliminate exists (v:N.kernel CS.connection_state). S.initializes v /\
        Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\ Atlas.KeySchedule.ActiveClientProvisioning.trust v /\
        (forall nm. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client nm)) /\
        P.setup E.project k v /\ P.implements k E.project (S.contract v) /\ P.implements k E.project Client.contract
      with (
        let law (rho:t) = T.experiment b k (f pub rho).act in
        let each (rho:t) : Lemma (D.probability (law rho) T.bad <=. G.expect (law rho) (branches h) +. c) =
          one_game h b v k (f pub rho).act in
        FStar.Classical.forall_intro each;
        D.supported_all coins (fun rho -> D.probability (law rho) T.bad <=. G.expect (law rho) (branches h) +. c);
        mix coins law h c;
        Rep.trace_at_eq b coins f pub k;
        assert (z == (|pub,k|));
        D.bind_ext coins (fun rho -> T.experiment b k (f pub rho).act) law;
        assert (at z == D.bind coins law))) in
  FStar.Classical.forall_intro one;
  D.supported_mono setup ready (fun z -> D.probability (at z) T.bad <=. G.expect (at z) (branches h) +. c);
  mix setup at h c;
  let qualifies (z:N.setup E.local) : Lemma (ready z ==> Rep.ready E.project z) =
    if ready z then prepared z b in
  FStar.Classical.forall_intro qualifies;
  D.supported_mono setup ready (Rep.ready E.project);
  Rep.sampled E.project h b setup coins f;
  let d = D.bind setup at in
  D.supported_mono d (Rep.faithful E.project h) (fun st -> T.bad st <==> not (Rep.NoReport? (Rep.report E.project h st)));
  Rep.account_reports (Rep.report E.project h) T.bad d

let finished (#t:Type0) (h:H.hash{H.realizes h}) (b:N.limits)
  (setup:N.law (N.setup E.local){D.supported setup ready}) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let d = D.bind setup (Rep.trace_at b coins f) in
      D.probability (Rep.observe (Rep.report E.project h) d) Rep.Finished? <=.
      G.probability d (remaining h) +. of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256)) =
  sampled h b setup coins f;
  let qualifies (z:N.setup E.local) : Lemma (ready z ==> Rep.ready E.project z) = if ready z then prepared z b in
  FStar.Classical.forall_intro qualifies;
  D.supported_mono setup ready (Rep.ready E.project);
  Rep.sampled E.project h b setup coins f;
  combine (Rep.report E.project h) (remaining h) (D.bind setup (Rep.trace_at b coins f))
