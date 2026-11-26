module Atlas.KeySchedule.ActivePairAuthentication

open FStar.Real
module F = Atlas.KeySchedule.ActiveBufferedAuthentication
module Pos = Atlas.KeySchedule.ActivePairPositions
module Loss = Atlas.KeySchedule.ActivePairLoss
module Count = Atlas.KeySchedule.ActiveSchedulerLoss
module Pair = Atlas.KeySchedule.ActiveOrderedPair
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Sig = Atlas.KeySchedule.ActiveSampledSignature
module Report = Atlas.KeySchedule.ActiveFirstReport
module Origin = Atlas.KeySchedule.ActiveOriginBound
module Replay = Atlas.KeySchedule.ActiveStartupReplay
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module H = Atlas.KeySchedule.ActiveCollisionReport
module Guess = Atlas.KeySchedule.ActiveCutGuess
module Cut = Atlas.KeySchedule.ActiveCut
module P = Atlas.KeySchedule.ActiveTraceProjection
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module L = FStar.List.Tot

let remaining (h:H.hash) (st:T.state E.local) = Origin.remaining h st && not (Replay.alarm st)

let position_hit (h:H.hash) (g:Loss.position) (st:T.state E.local) : GTot bool =
  remaining h st && (match Guess.first_bad st.past with | None -> false | Some (_,i) ->
    match Cut.first i st.past with | None -> false | Some raw -> Pos.guard (P.cut E.project raw) i (fst g) (snd g))

let fresh_cut (hash:H.hash) (r:Cut.cut TLS13.Spec.StateMachine.connection_state) : GTot bool =
  match Atlas.KeySchedule.ActiveReportHandle.report_address r with | None -> false | Some key ->
  match Report.at_cut hash r with | Report.Finished msg _ ->
    if TLS13.Bytes.length msg <= Atlas.KeySchedule.ActiveTranscriptBounds.limit then
      not (L.mem (hash msg) (Atlas.KeySchedule.ActiveProducerRoute.seen key r.prior)) else false
  | _ -> false

let fresh_report (hash:H.hash) (st:T.state E.local) : GTot bool =
  match Guess.first_bad st.past with | None -> false | Some (_,sid) ->
  match Cut.first sid st.past with | None -> false | Some raw -> fresh_cut hash (P.cut E.project raw)

let hit (h:H.hash) (g:Loss.position) (st:T.state E.local) : GTot bool =
  position_hit h g st && fresh_report h st

let certified (h:H.hash{H.realizes h}) (st:T.state E.local{Pair.certified h st}) :
  Lemma (remaining h st ==> fresh_report h st) =
  if remaining h st then
    match Guess.first_bad st.past with | None -> false_elim () | Some (_,sid) ->
    match Cut.first sid st.past with | None -> false_elim () | Some raw ->
    let r = P.cut E.project raw in
    match Report.at_cut h r with
    | Report.Finished msg tag ->
      Atlas.KeySchedule.ActiveProducerRoute.reported r msg tag;
      assert (h msg == TLS13.Crypto.Spec.sha256 msg);
      (match Atlas.KeySchedule.ActiveReportHandle.report_address r with | None -> false_elim () | Some key ->
        assert (not (L.mem (h msg) (Atlas.KeySchedule.ActiveProducerRoute.seen key r.prior)));
        assert (TLS13.Bytes.length msg <= Atlas.KeySchedule.ActiveTranscriptBounds.limit);
        assert (fresh_cut h r) by (FStar.Tactics.norm [delta_only [`%fresh_cut]; iota; zeta]; FStar.Tactics.smt ()))
    | _ -> false_elim ()

let cover (n:nat) (h:H.hash{H.realizes h}) (st:T.state E.local) :
  Lemma (requires L.length st.past <= n /\ Pair.certified h st)
    (ensures remaining h st ==> exists a b. a < b /\ b < n /\ hit h (a,b) st) =
  if remaining h st then (
    let Some (idx,i) = Guess.first_bad st.past in let Some raw = Cut.first i st.past in
    let r = P.cut E.project raw in
    certified h st; Guess.exact st.past; P.logs E.project raw.prior;
    assert (Pair.ordered r i);
    Pos.witness r i;
    eliminate exists a b. a < b /\ b < L.length r.prior /\ Pos.guard r i a b with (
      introduce exists a b. a < b /\ b < n /\ hit h (a,b) st with a b and ()))

private let lengths (#t:Type0) (b:N.limits) (setup:N.law (N.setup E.local)) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) :
  Lemma (D.supported (D.bind setup (Report.trace_at b coins f)) (fun st -> L.length st.T.past <= b.actions)) =
  let ok (st:T.state E.local) : prop = L.length st.past <= b.actions in let at = Report.trace_at b coins f in
  let one (z:N.setup E.local) : Lemma (D.supported (at z) ok) =
    let (|pub,k|) = z in let law (rho:t) = T.experiment b k (f pub rho).act in
    let each (rho:t) : Lemma (D.supported (law rho) ok) = T.action_bound b k (f pub rho).act in
    FStar.Classical.forall_intro each;
    D.supported_all coins (fun rho -> D.supported (law rho) ok); D.supported_bind coins law ok;
    Report.trace_at_eq b coins f pub k;
    D.bind_ext coins (fun rho -> T.experiment b k (f pub rho).act) law;
    assert (z == (|pub,k|)) in
  FStar.Classical.forall_intro one;
  D.supported_all setup (fun z -> D.supported (at z) ok);
  D.supported_bind setup at ok

let picked (n:nat) (h:H.hash) (traces:D.dist (T.state E.local)) =
  G.expect (Loss.pick (Loss.candidates 0 n)) (fun g -> G.probability traces (hit h g))

let residual (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0)
  (b:N.limits) (d:N.law (Sig.provisioned p){D.supported d F.native_initial})
  (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (h:H.hash{H.realizes h}) :
  Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let traces = D.bind (Sig.setup d) (Report.trace_at b coins f) in
      G.probability traces (remaining h) <=. of_int (Count.pairs 0 b.actions) *. picked b.actions h traces)) =
  let traces = D.bind (Sig.setup d) (Report.trace_at b coins f) in
  let short (st:T.state E.local) : prop = L.length st.past <= b.actions in
  F.sampled_pair p b d coins f h; lengths b (Sig.setup d) coins f;
  D.supported_conj traces short (Pair.certified h);
  let one (st:T.state E.local) : Lemma (short st /\ Pair.certified h st ==>
    (remaining h st ==> exists a j. a < j /\ j < b.actions /\ hit h (a,j) st)) =
    if short st /\ Pair.certified h st then cover b.actions h st in
  FStar.Classical.forall_intro one;
  D.supported_mono traces (fun st -> short st /\ Pair.certified h st)
    (fun st -> remaining h st ==> exists a j. a < j /\ j < b.actions /\ hit h (a,j) st);
  Loss.bound b.actions traces (remaining h) (hit h)

let authentication (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0)
  (b:N.limits) (d:N.law (Sig.provisioned p){D.supported d F.phases /\ D.supported d F.native_initial})
  (coins:N.law t) (f:N.public_setup -> t -> N.adversary) (h:H.hash{H.realizes h}) :
  Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let traces = D.bind (Sig.setup d) (Report.trace_at b coins f) in
      D.probability (N.experiments b (Sig.setup d) coins f N.Authentication) Report.yes <=.
      D.expect d (Sig.averaged b coins f) +.
      D.probability (Atlas.KeySchedule.ActiveCollisionGame.game E.project h traces) (Atlas.KeySchedule.ActiveCollisionGame.valid h) +.
      of_int (Count.pairs 0 b.actions) *. picked b.actions h traces +.
      of_int (2 * Count.pairs 0 b.actions) *. SSProve.Word.point_mass 256)) =
  F.ordered_authentication p b d coins f h;
  residual p b d coins f h;
  let traces = D.bind (Sig.setup d) (Report.trace_at b coins f) in
  assert (F.ordered_cost b d coins f h ==
    D.expect d (Sig.averaged b coins f) +.
    D.probability (Atlas.KeySchedule.ActiveCollisionGame.game E.project h traces) (Atlas.KeySchedule.ActiveCollisionGame.valid h) +.
    G.probability traces (remaining h) +. of_int (2 * Count.pairs 0 b.actions) *. SSProve.Word.point_mass 256)
    by (FStar.Tactics.norm [delta_only [`%F.ordered_cost; `%remaining]; iota; zeta]; FStar.Tactics.smt ())
