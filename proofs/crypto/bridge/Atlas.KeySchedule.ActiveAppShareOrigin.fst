module Atlas.KeySchedule.ActiveAppShareOrigin

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module C = Atlas.KeySchedule.ActiveCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module SO = Atlas.KeySchedule.ActiveStartupOrigin
module Client = Atlas.KeySchedule.ActiveClientSession
module P = Atlas.KeySchedule.ActiveTraceProjection
module J = Atlas.KeySchedule.ActiveClientJournal
module M = Atlas.KeySchedule.ActiveClientMilestone
module Obs = Atlas.KeySchedule.ActiveCutObservation
module Save = Atlas.KeySchedule.ActiveAppAcceptanceCut
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module Reach = TLS13.Spec.StateMachine.Reachability
module L = FStar.List.Tot
module Pos = Atlas.KeySchedule.ActivePairPositions

private let snapshot (st:CS.connection_state{Reach.connection_state_consistent st /\
  st.cs_model.model_config.config_role == CS.ClientEndpoint /\
  st.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedVerified /\
  Some? st.cs_model.model_handshake.hs_keys.ks_master_secret}) (w:N.agreement) :
  Lemma (requires M.milestone st.cs_model.model_handshake == N.VerifiedServerFinished w)
    (ensures (match SO.stored st with | None -> False | Some v ->
      match v.start_client_key_share_private with | None -> False | Some sk -> w.client_share == Cr.x25519_public_from_private sk)) =
  let h = st.cs_model.model_handshake in
  match h.hs_client_hello,h.hs_server_hello,h.hs_certificate_verify,h.hs_validated_peer,
    h.hs_keys.ks_handshake_secret,TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes TLS13.Spec.StateMachine.KeyIdentifiers.TH_SH h with
  | Some ch,Some sh,Some cv,Some peer,Some hs,Some hello ->
    (match Cr.certificate_raw_public_key peer.TLS13.X509.Spec.leaf_public_key,CS.client_hello_kex ch Cr.KexX25519,
       CS.server_hello_kex sh,TLS13.Wire.Semantics.serverHello_cipher_suite sh with
    | Some (TLS13.Crypto.RawKey.RawP256 _),Some _,Some (|g,y|),Some _ ->
      if g = Cr.KexX25519 then (let _ = Atlas.KeySchedule.ActiveMatchedDH.accepted_snapshot st ch sh y in ())
    | _ -> ())
  | _ -> ()

let recorded (r:C.cut CS.connection_state) (w:N.agreement{r.observed == Some w /\ Obs.recorded r.after r.keys r.observed}) :
  Lemma (match SO.stored r.after with | None -> False | Some v ->
    match v.start_client_key_share_private with | None -> False | Some sk -> w.client_share == Cr.x25519_public_from_private sk) =
  eliminate exists idx (m:CS.connection_model). J.journal r.after == Some (r.after.cs_model,Some (idx,m)) /\
    Some? m.model_handshake.hs_keys.ks_master_secret /\ Obs.view (M.milestone m.model_handshake) == (r.keys,r.observed) with (
    Atlas.KeySchedule.ActiveAcceptedStart.receipt r.after idx m;
    assert (J.witness r.after (idx,m));
    let st = FStar.IndefiniteDescription.indefinite_description_ghost CS.connection_state
      (fun st -> Reach.connection_state_consistent st /\ st.cs_model == m) in
    match M.milestone m.model_handshake with | N.VerifiedOutsideProfile _ -> false_elim ()
    | N.VerifiedServerFinished _ -> snapshot st w)

let originated (client:N.sid) (w:N.agreement) (ts:list (C.tick CS.connection_state)) =
  exists (i:nat) (v:CS.handshake_start). i < L.length ts /\ Pos.start client i ts == Some v /\ Pos.ticket i ts == Some w.client_share /\
    Some? v.CS.start_client_key_share_private /\ w.client_share == Cr.x25519_public_from_private (Some?.v v.start_client_key_share_private)

let prefix (k:N.kernel CS.connection_state{forall name. SO.stored (k.init_client name) == None})
  (client:N.sid) (r:C.cut CS.connection_state) (w:N.agreement{r.observed == Some w /\ Obs.recorded r.after r.keys r.observed})
  (tick:C.tick CS.connection_state{C.here client tick r.prior == Some r}) :
  Lemma (requires (let ts = tick::r.prior in Start.firsts k ts /\ Chain.chain ts /\ P.steps Client.contract ts))
    (ensures originated client w (tick::r.prior)) =
  let ts = tick::r.prior in recorded r w; let Some v = SO.stored r.after in
  (match tick with | C.Quiet _ -> false_elim () | C.Ran _ c _ _ _ q ->
    match c.side with | N.Server -> false_elim () | N.Client -> (match C.accepts q.milestones with | None -> false_elim () | Some _ -> ()));
  SO.locate k client ts v;
  eliminate exists later t past. ts == L.append later (t::past) /\ SO.at client v t with (
    Pos.located later t past; Pos.starts client v t; L.append_length later (t::past);
    match t with | C.Quiet _ -> false_elim () | C.Ran _ _ _ _ _ _ ->
      introduce exists (i:nat) (start:CS.handshake_start). i < L.length ts /\ Pos.start client i ts == Some start /\ Pos.ticket i ts == Some w.client_share /\
        Some? start.CS.start_client_key_share_private /\ w.client_share == Cr.x25519_public_from_private (Some?.v start.start_client_key_share_private)
        with (L.length past) v and ())

let issued (tick:C.tick CS.connection_state) =
  match tick with | C.Quiet _ -> None | C.Ran _ c _ _ _ q ->
      if c.side = N.Client && None? (SO.stored c.local) then
        (match SO.stored q.local' with | Some v -> Some v.start_client_key_share_public | None -> None)
      else None

let rec tracked (ts:list (C.tick CS.connection_state)) (w:N.agreement) : Tot bool (decreases ts) =
  match ts with | [] -> false | tick::prior -> issued tick = Some w.client_share || tracked prior w

private let rec member (ts:list (C.tick CS.connection_state)) (w:N.agreement) (i:nat{Pos.ticket i ts == Some w.client_share}) :
  Lemma (ensures tracked ts w) (decreases ts) =
  match ts with | [] -> false_elim () | t::prior ->
    if i <> L.length prior then member prior w i else
    match t with | C.Quiet _ -> false_elim () | C.Ran id c _ _ _ q ->
      match SO.stored q.local' with | None | Some _ -> ()

let rec first (k:N.kernel CS.connection_state{forall name. SO.stored (k.init_client name) == None})
  (i:N.sid) (ts:list (C.tick CS.connection_state)) (r:C.cut CS.connection_state) (w:N.agreement) :
  Lemma (requires C.first i ts == Some r /\ r.observed == Some w /\ Obs.recorded r.after r.keys r.observed /\
    Start.firsts k ts /\ Chain.chain ts /\ P.steps Client.contract ts)
    (ensures tracked ts w) (decreases ts) =
  match ts with | [] -> false_elim () | t::prior ->
    (match t with | C.Quiet _ | C.Ran _ _ _ _ _ _ -> ());
    if Some? (C.first i prior) then first k i prior r w else (
      assert (C.here i t prior == Some r);
      (match t with | C.Quiet _ -> false_elim () | C.Ran _ c _ _ _ q ->
        match c.side with | N.Server -> false_elim () | N.Client ->
          (match C.accepts q.milestones with | None -> false_elim () | Some _ -> ()));
      prefix k i r w t;
      eliminate exists (pos:nat) (v:CS.handshake_start). pos < L.length ts /\ Pos.start i pos ts == Some v /\
        Pos.ticket pos ts == Some w.client_share /\ Some? v.start_client_key_share_private /\
        w.client_share == Cr.x25519_public_from_private (Some?.v v.start_client_key_share_private) with (member ts w pos))

module D = SSProve.Distribution
module Joint = Atlas.KeySchedule.ActiveAppNominationJoint
module Offer = Atlas.KeySchedule.ActiveNativeOffer

let sampled (#s:Type0) (p:s -> CS.connection_state) (lim:N.limits)
  (k:N.kernel s{P.implements k p Client.contract}) (v:N.kernel CS.connection_state{P.setup p k v /\
    (forall name. SO.stored (v.init_client name) == None /\ Offer.invariant (v.init_client name))})
  (a:N.strategy) (cap:nat{lim.actions <= cap}) (j:nat) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (D.supported (T.experiment lim k a) (fun st -> Joint.covered (tracked (P.trace p st.T.past)) cap j st)) =
  let steps (st:T.state s) = let ts = P.trace p st.past in P.steps Client.contract ts /\ Chain.chain ts /\ Start.firsts v ts in
  let short (st:T.state s) : prop = L.length st.T.past <= lim.actions in
  let inv (st:T.state s) = steps st /\ short st in
  let one (st:T.state s) : Lemma (requires inv st) (ensures Joint.covered (tracked (P.trace p st.past)) cap j st) =
    match Save.frozen j st.past with | None -> () | Some _ ->
      let l = Joint.captures st.past in let track = tracked (P.trace p st.past) in
      let each (e:Save.candidate) : Lemma (L.mem e l ==> Joint.tracked_entry track e) =
        if L.mem e l then (
          Joint.captured_first st.past e; let Some r = C.first (fst e) st.past in
          P.first p (fst e) st.past; Client.first_steps v (fst e) (P.trace p st.past);
          first v (fst e) (P.trace p st.past) (P.cut p r) (snd e)) in
      FStar.Classical.forall_intro each; Joint.for_all_mem (Joint.tracked_entry track) l in
  FStar.Classical.forall_intro (FStar.Classical.move_requires one); P.provisioned p Client.contract lim k v a; T.action_bound lim k a;
  D.supported_conj (T.experiment lim k a) steps short;
  D.supported_mono (T.experiment lim k a) (fun st -> steps st /\ short st) (fun st -> Joint.covered (tracked (P.trace p st.T.past)) cap j st)

let rec shares (ms:list (N.milestone N.Server)) : Tot (list Cr.x25519_public) (decreases ms) =
  match ms with | [] -> [] | N.ProducedServerFinished w::tl -> w.client_share::shares tl
  | N.VerifiedClientFinished::tl -> shares tl

let rec prior_shares (ts:list (C.tick CS.connection_state)) : Tot (list Cr.x25519_public) (decreases ts) =
  match ts with | [] -> [] | C.Quiet _::tl -> prior_shares tl
  | C.Ran _ c _ _ _ q::tl -> match c.side with | N.Client -> prior_shares tl
    | N.Server -> L.append (shares q.milestones) (prior_shares tl)

private let rec emits (w:N.agreement) (ms:list (N.milestone N.Server)) :
  Lemma (ensures C.emits w ms ==> L.mem w.client_share (shares ms)) (decreases ms) =
  match ms with | [] -> () | N.ProducedServerFinished _::tl | N.VerifiedClientFinished::tl -> emits w tl

private let rec contains (w:N.agreement) (ts:list (C.tick CS.connection_state)) :
  Lemma (ensures C.produced w ts ==> L.mem w.client_share (prior_shares ts)) (decreases ts) =
  match ts with | [] -> () | C.Quiet _::tl -> contains w tl | C.Ran _ c _ _ _ q::tl ->
    contains w tl; match c.side with | N.Client -> () | N.Server -> emits w q.milestones;
      FStar.List.Tot.Properties.append_mem_forall (shares q.milestones) (prior_shares tl)

let retroactive (tick:C.tick CS.connection_state) (prior:list (C.tick CS.connection_state)) =
  match issued tick with | Some x -> L.mem x (prior_shares prior) | None -> false

let rec preplayed (ts:list (C.tick CS.connection_state)) : Tot bool (decreases ts) =
  match ts with | [] -> false | tick::prior -> retroactive tick prior || preplayed prior

// A later startup cannot create an obligation for a row in a previous
// writer turn unless its share appeared at that production.
let advance (#s:Type0) (p:s -> CS.connection_state) (ts:list (C.tick s)) (tick:C.tick s) (before after:TLS.Components.state) :
  Lemma (requires (let prior = P.trace p ts in let now = P.tick p tick::prior in
    Joint.ledger_for (tracked prior) ts before /\ TLS.StateExtension.extends before after /\
    not (retroactive (P.tick p tick) prior) /\
    (forall w. tracked now w /\ Joint.emitted w tick ==> Atlas.KeySchedule.ActiveAppCoreTest.real_rows w after)))
    (ensures Joint.ledger_for (tracked (P.trace p (tick::ts))) (tick::ts) after) =
  let prior = P.trace p ts in let now = P.tick p tick::prior in
  let old (w:N.agreement) : Lemma (tracked now w /\ C.produced w ts ==> Atlas.KeySchedule.ActiveAppCoreTest.real_rows w before) =
    if C.produced w ts then (P.produced p w ts; contains w prior;
      match issued (P.tick p tick) with | None | Some _ -> ()) in
  FStar.Classical.forall_intro old; Joint.advance_for (tracked now) ts tick before after

open FStar.Real
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module O = SSProve.Oracle
module E = SSProve.Stopped
module Plan = Atlas.KeySchedule.Plan
module DB = TLS.Components
module Core = TLS.Core
module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex

let policy (#s:Type0) (p:s -> CS.connection_state) (st:T.state s) (w:N.agreement) =
  let ts = P.trace p st.past in not (preplayed ts) && tracked ts w

let alarm (#s:Type0) (p:s -> CS.connection_state) (j:nat) (st:T.state s) =
  st.world.bad || (Some? (Save.frozen j st.past) && preplayed (P.trace p st.past))

let protection (#s:Type0) (p:s -> CS.connection_state) (lim:N.limits)
  (k:N.kernel s{P.implements k p Client.contract}) (v:N.kernel CS.connection_state{P.setup p k v /\
    (forall name. SO.stored (v.init_client name) == None /\ Offer.invariant (v.init_client name))})
  (a:N.strategy) (cap:nat{lim.actions <= cap}) (j:nat) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let play = T.experiment lim k a in D.probability play (Joint.excluded (policy p) cap j) == D.probability play (alarm p j)) =
  let play = T.experiment lim k a in let ok (st:T.state s) : prop = Joint.covered (tracked (P.trace p st.past)) cap j st in
  let left = D.indicator (Joint.excluded (policy p) cap j) in let right = D.indicator (alarm p j) in
  let one (st:T.state s) : Lemma (ok st ==> left st == right st) =
    match Save.frozen j st.past with | None -> () | Some e ->
      let l = Joint.captures st.past in let ts = P.trace p st.past in
      Joint.frozen_captured j st.past;
      Joint.for_all_mem (Joint.tracked_entry (tracked ts)) l;
      Joint.for_all_mem (Joint.tracked_entry (policy p st)) l in
  sampled p lim k v a cap j (); FStar.Classical.forall_intro one;
  D.supported_mono play ok (fun st -> left st == right st); D.expect_supported_ext play left right

let application (#s #u:Type0) (p:s -> CS.connection_state) (lim:N.limits)
  (k:N.kernel s{P.implements k p Client.contract}) (v:N.kernel CS.connection_state{P.setup p k v /\
    (forall name. SO.stored (v.init_client name) == None /\ Offer.invariant (v.init_client name))})
  (r:Test.reduction u{Test.certified r /\ lim.actions <= r.reveals}) (j:nat) (prefix:O.code Core.request Core.response Joint.view)
  (law:D.dist (Joint.boundary s)) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (requires D.supported law (Joint.monitored (policy p) j) /\
    D.equivalent (D.map fst law) (T.experiment lim k r.adversary.act) /\
    D.equivalent (D.map snd law) (E.run prefix (Plan.checked_handler r.pr r.parse r.dh) DB.initial) /\
    O.bind r.before r.after == O.bind prefix (Joint.finish r.adversary))
    (ensures (let a = r.adversary in let play = T.experiment lim k a.act in
      SSProve.Game.gap_le (Index.part play a false j) (Index.part play a true j)
        (Test.cost r +. 2.0R *. (D.probability play (alarm p j) +. D.expect law (Joint.residual (policy p) r.reveals a j))))) =
  [@@FStar.Attributes.inline_let_vc] let a = r.adversary in
  [@@FStar.Attributes.inline_let_vc] let play = T.experiment lim k a.act in
  [@@FStar.Attributes.inline_let_vc] let tr = Joint.trace (policy p) r.reveals a j law in
  Joint.charged_simulation (policy p) r j prefix play law;
  Test.on_trace play j r tr;
  calc (==) {
    Test.charge r tr;
    == {assert (Test.charge r tr == Test.cost r +. 2.0R *. D.probability tr.law tr.bad) by (FStar.Tactics.trefl ())}
       Test.cost r +. 2.0R *. D.probability tr.law tr.bad;
    == {Joint.exception_mass (policy p) r.reveals a j law play} Test.cost r +.
         2.0R *. (D.probability play (Joint.excluded (policy p) r.reveals j) +. D.expect law (Joint.residual (policy p) r.reveals a j));
    == {protection p lim k v a.act r.reveals j ()} Test.cost r +. 2.0R *. (D.probability play (alarm p j) +. D.expect law (Joint.residual (policy p) r.reveals a j));
  }
