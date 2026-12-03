module Atlas.KeySchedule.ActiveClassicalFirstReport

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module C = Atlas.KeySchedule.ActiveClientOfferProjection
module Project = Atlas.KeySchedule.ActiveClassicalClientProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module P = Atlas.KeySchedule.ActiveTraceProjection
module U = Atlas.KeySchedule.ActiveCredentialUnion
module A = Atlas.KeySchedule.ActiveAliases
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module SZ = FStar.SizeT
module CS = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module Cut = Atlas.KeySchedule.ActiveCut
module Guess = Atlas.KeySchedule.ActiveCutGuess
module Rich = Atlas.KeySchedule.ActiveRichAuthentication
module Rep = Atlas.KeySchedule.ActiveFirstReport
module Client = Atlas.KeySchedule.ActiveClientSession
module CP = Atlas.KeySchedule.ActiveClientProvisioning
module Source = Atlas.KeySchedule.ActiveSigningSource
module Server = Atlas.KeySchedule.ActiveServerProvisioning
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Fail = Atlas.KeySchedule.ActiveAuthFailure
module CR = Atlas.KeySchedule.ActiveCollisionReport

private let rec client_steps (ts:list FC.tick) :
  Lemma (requires P.steps Check.spec ts) (ensures P.steps Client.contract ts) (decreases ts) =
  match ts with | [] -> () | Cut.Quiet _::prior | Cut.Ran _ _ _ _ _ _::prior -> client_steps prior

let histories (k:N.kernel E.local{Guard.initializes C.domain k /\ Guard.implements C.domain k E.project Check.spec})
  (v:N.kernel CS.connection_state{P.setup E.project k v}) (b:N.limits) (a:N.strategy) :
  Lemma (D.supported (T.experiment b k a) (Atlas.KeySchedule.ActiveOriginBound.client_history v)) =
  let one (st:T.state E.local) : Lemma (T.invariant k st ==> Atlas.KeySchedule.ActiveOriginBound.client_history v st) =
    if T.invariant k st then (
      Guard.from_history C.domain E.project Check.spec k st; client_steps (P.trace E.project st.past);
      P.chain E.project st.past; P.starts E.project k v st.past) in
  FStar.Classical.forall_intro one;
  D.supported_mono (T.experiment b k a) (T.invariant k) (Atlas.KeySchedule.ActiveOriginBound.client_history v)

private let classify (v:N.kernel CS.connection_state{CP.trust v /\ Source.initializes v /\ Server.initializes v /\
    (forall name. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client name))})
  (k:N.kernel E.local{P.setup E.project k v}) (st:T.state E.local{T.invariant k st})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (requires (let ts = P.trace E.project st.past in P.steps Check.spec ts /\ P.steps (Source.contract v) ts))
    (ensures Rich.first_failure E.project st) =
  let view = P.state E.project st in let ts = view.past in
  Guess.exact st.past; Cut.alarm_exact st.past;
  match Guess.first_bad st.past with | None -> () | Some (_,i) ->
  let Some raw = Cut.first i st.past in let r = P.cut E.project raw in
  P.first E.project i st.past; P.violation E.project raw;
  P.chain E.project st.past; P.starts E.project k v st.past;
  client_steps ts; CP.trace_steps v ts; Client.first_steps v i ts;
  Source.valid_positive k st.past; Source.trace_positive E.project st.past;
  Source.derive_steps v ts; Server.derive v ts; Server.prefix i ts r;
  assert (CP.receipt v ts i);
  let Some pt = r.intended in Source.sources v ts i r pt; CP.authorized v r pt;
  let cred = FStar.IndefiniteDescription.indefinite_description_ghost N.credential
    (fun c -> r.intended == Some (c.verification_point <: N.point) /\
      Atlas.KeySchedule.ActiveClient.binds_name r.after.cs_model.model_config c.identity) in
    let xs = FC.ledger r.prior in let (|t,cv,why|) = Fail.explain_cut view i r cred xs in
    introduce exists (cr:N.credential) entries msg sigval w. raw.intended == Some (cr.verification_point <: N.point) /\
      FC.exact (P.trace E.project raw.prior) entries /\ Fail.evidence r entries cr msg sigval w
    with cred xs t cv why and ()

let authentication (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s){Init.trusted time pub (A.directory bs)}) (f:EP.parameters pub time n) (fuel:SZ.t{SZ.v fuel > 0})
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256 /\ Guard.implements C.domain tail E.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (v:N.kernel CS.connection_state)
  (inv:Guard.domain E.local) (h:CR.hash{CR.realizes h}) (a:N.strategy) :
  Lemma (requires (let k = EP.kernel s bs f fuel tail () in P.setup E.project k v /\ Guard.initializes inv k /\
    Guard.implements inv k E.project (Source.contract v)))
    (ensures (let k = EP.kernel s bs f fuel tail () in let d = T.experiment b k a in
      D.supported d (Rep.faithful E.project h) /\
      N.auth_probability b k a == Rep.cost (Rep.observe (Rep.report E.project h) d))) =
  let k = EP.kernel s bs f fuel tail () in let d = T.experiment b k a in
  Startup.initial pub (A.directory bs) fuel time (EP.rest s bs f tail) f.policy f.x f.p256 ();
  Init.profile fuel time pub k v; Project.projection s bs f fuel tail ();
  let one (st:T.state E.local) : Lemma (T.invariant k st ==> Rep.faithful E.project h st) =
    if T.invariant k st then (
      Guard.from_history C.domain E.project Check.spec k st;
      Guard.from_history inv E.project (Source.contract v) k st;
      classify v k st (); Rep.first E.project h st) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (T.invariant k) (Rep.faithful E.project h);
  T.authentication b k a;
  D.supported_mono d (Rep.faithful E.project h) (fun st -> T.bad st <==> not (Rep.NoReport? (Rep.report E.project h st)));
  Rep.account_reports (Rep.report E.project h) T.bad d
