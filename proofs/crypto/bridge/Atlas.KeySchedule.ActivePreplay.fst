module Atlas.KeySchedule.ActivePreplay

open FStar.Real
module R = Atlas.KeySchedule.ActiveRefreshReplay
module Frame = Atlas.KeySchedule.ActiveReceiptFrame
module G = Atlas.KeySchedule.ActiveGhostScore
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module M = Atlas.KeySchedule.ActiveMixedRefresh
module F = Atlas.KeySchedule.ActiveRefreshProgram
module A = Atlas.KeySchedule.ActiveAuthBranches
module H = TLS13.Impl.Server.HandshakeTrace
module B = TLS13.Bytes
module RR = Atlas.KeySchedule.RandomTrace
module D = SSProve.Distribution
module L = FStar.List.Tot
module Loss = Atlas.KeySchedule.ActiveSchedulerLoss
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module P = Atlas.KeySchedule.ActiveTraceProjection
module Cut = Atlas.KeySchedule.ActiveCut

let result (x:E.local) (#n #cap:nat) (q:N.quantum E.local N.Server n cap) =
  x.conn == q.local'.conn \/ (exists id sk (op:H.step). H.valid id sk op /\
    op.before == x.conn /\ op.after == q.local'.conn /\
    (match op.action with | H.Flight _ _ _ -> False | _ -> True))

let framed (x:E.local) (#n #cap:nat) (q:N.quantum E.local N.Server n cap)
  : Lemma (requires result x q /\ Frame.address x.conn == None)
    (ensures Frame.address q.local'.conn == None) =
  if x.conn <> q.local'.conn then
    eliminate exists id sk (op:H.step). H.valid id sk op /\
      op.before == x.conn /\ op.after == q.local'.conn /\
      (match op.action with | H.Flight _ _ _ -> False | _ -> True)
    with (Frame.nonflight id sk op)

private let silent (k:N.kernel E.local) (st:T.state E.local{not (R.alarm st)})
  (i:N.sid) (c:N.cell E.local{st.world.at i == Some c /\ c.live /\ c.side == N.Server})
  (n:nat{n <= B.length c.pending}) (cap:nat{cap <= st.world.output_left})
  (fuel:nat{fuel <= st.world.work_left}) (a:N.action)
  (d:D.dist (N.quantum E.local N.Server n cap){D.supported d (result c.local)})
  : Lemma (G.probability (D.bind d (T.drive_result k st i c n cap fuel a)) R.alarm <=. 0.0R) =
  let finish = T.drive_result k st i c n cap fuel a in
  let clean (u:T.state E.local) : prop = not (R.alarm u) in
  let one (q:N.quantum E.local N.Server n cap) : Lemma (result c.local q ==> D.supported (finish q) clean) =
    if result c.local q then (
      let u = T.driven k st i c n cap fuel a q in
      let t = P.tick E.project (Cut.Ran i c (B.take n c.pending) cap fuel q) in
      (if Frame.address c.local.conn == None then framed c.local q);
      assert (HR.emitted t == None);
      assert (not (R.alarm u))) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (result c.local) (fun q -> D.supported (finish q) clean);
  D.supported_bind d finish clean;
  let out = D.bind d finish in
  D.supported_mono out clean (fun u -> G.indicator R.alarm u <=. 0.0R);
  G.upper out (G.indicator R.alarm) 0.0R

// A correspondence condition, not a probability or freshness assumption.
let dispatch (k:N.kernel E.local) (x:E.local) (h:N.rng_history) (input:B.bytes) (cap fuel:nat) =
  let d = k.drive N.Server x h input cap fuel in let n = B.length input in
  D.supported d (result x) \/ (exists (src:A.source) (f:pos) (ep:M.endpoint src f)
    (run:F.draw -> Tot (N.quantum E.local N.Server n cap)) (rng:RR.source)
    (policy:RR.failure_policy{RR.per_call rng policy}) (hist:RR.trace).
    x == ep /\ (forall v. run v == M.issue src f ep n cap v) /\
    TLS13.Crypto.RandomTrace.public_history hist == h /\ d == F.draw_law run rng policy hist)

let sampled_refresh (src:A.source) (f:pos) (x:M.endpoint src f) (input:B.bytes) (cap:nat)
  (rng:RR.source) (policy:RR.failure_policy{RR.per_call rng policy}) (hist:RR.trace)
  : GTot (d:N.law (N.quantum E.local N.Server (B.length input) cap){
      D.supported d (Atlas.KeySchedule.ActiveBufferedRefresh.witnessed src x) /\
      (forall (k:N.kernel E.local) work.
        k.drive N.Server x (TLS13.Crypto.RandomTrace.public_history hist) input cap work == d ==>
        dispatch k x (TLS13.Crypto.RandomTrace.public_history hist) input cap work)}) =
  let n = B.length input in let run = M.replay src f x n cap in
  let d = F.draw_law run rng policy hist in
  M.sampled src f x run rng policy hist;
  let one (k:N.kernel E.local) (work:nat) : Lemma (
    k.drive N.Server x (TLS13.Crypto.RandomTrace.public_history hist) input cap work == d ==>
    dispatch k x (TLS13.Crypto.RandomTrace.public_history hist) input cap work) =
    if k.drive N.Server x (TLS13.Crypto.RandomTrace.public_history hist) input cap work == d then (
      introduce exists (s:A.source) (fuel:pos) (ep:M.endpoint s fuel)
        (r:F.draw -> Tot (N.quantum E.local N.Server n cap)) (source:RR.source)
        (failure:RR.failure_policy{RR.per_call source failure}) (h:RR.trace).
        x == ep /\ (forall v. r v == M.issue s fuel ep n cap v) /\
        TLS13.Crypto.RandomTrace.public_history h == TLS13.Crypto.RandomTrace.public_history hist /\
        k.drive N.Server x (TLS13.Crypto.RandomTrace.public_history hist) input cap work == F.draw_law r source failure h
      with src f x run rng policy hist and ()) in
  FStar.Classical.forall_intro_2 one;
  d

let covers (b:N.limits) (k:N.kernel E.local) =
  forall (st:T.state E.local) (i:N.sid) (offered cap:nat) (c:N.cell E.local).
    T.invariant k st /\ L.length st.past < b.actions /\ st.world.at i == Some c /\ c.live /\
    c.side == N.Server /\ cap <= st.world.output_left /\ st.world.work_left > 0 ==>
    dispatch k c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap
      (min b.per_drive st.world.work_left)

module CS = TLS13.Spec.StateMachine
module Source = Atlas.KeySchedule.ActiveSigningSource
module J = Atlas.KeySchedule.ActiveServerJournal
module MS = Atlas.KeySchedule.ActiveServerMilestone

private let other (src:A.source) (x:E.local) (#n #cap:nat) (q:N.quantum E.local N.Server n cap)
  : Lemma (requires x.conn.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloReceived /\
      Source.acts src x.conn (P.quantum E.project q))
    (ensures result x q) =
  let base = P.quantum E.project q in
  if FStar.IndefiniteDescription.strong_excluded_middle (Atlas.KeySchedule.ActiveSessionFlight.idle_quantum x.conn base) then () else
  eliminate exists (s:H.step). H.valid src.cred.identity src.cred.scalar s /\ s.before == x.conn /\ s.after == base.local' /\
    J.signing_attempts (J.quantum src.cred src.signer s) == base.attempts /\ MS.milestones src.cred src.signer s == base.milestones /\
    (base.outcome == N.Running ==> H.continuing s.action /\ H.write_complete s.action /\ s.after.cs_model.model_config == src.cfg)
  with (
    match s.action with | H.Flight _ _ _ -> false_elim () | _ ->
      introduce exists id sk (op:H.step). H.valid id sk op /\ op.before == x.conn /\ op.after == q.local'.conn /\
        (match op.action with | H.Flight _ _ _ -> False | _ -> True)
      with src.cred.identity src.cred.scalar s and ())

let refresh_phase (v:N.kernel CS.connection_state) (k:N.kernel E.local) =
  forall (src:A.source) (x:E.local) h input cap fuel.
    Source.installed v src /\ x.conn.cs_model.model_config == src.cfg /\
    x.conn.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived ==>
    dispatch k x h input cap fuel

let coverage (b:N.limits) (v:N.kernel CS.connection_state{Source.initializes v})
  (k:N.kernel E.local{P.setup E.project k v /\ P.implements k E.project (Source.contract v)})
  : Lemma (requires refresh_phase v k) (ensures covers b k) =
  introduce forall (st:T.state E.local) (i:N.sid) (offered cap:nat) (c:N.cell E.local).
    T.invariant k st /\ L.length st.past < b.actions /\ st.world.at i == Some c /\ c.live /\
    c.side == N.Server /\ cap <= st.world.output_left /\ st.world.work_left > 0 ==>
    dispatch k c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left)
  with introduce _ ==> _ with (
    let x = c.local in let h = st.world.rng in let input = B.take (min offered (B.length c.pending)) c.pending in
    let fuel = min b.per_drive st.world.work_left in
    Source.live_source E.project v k st i c;
    eliminate exists (src:A.source). Source.installed v src /\ c.intended == Some src.cred.verification_point /\
      (E.project c.local).cs_model.model_config == src.cfg
    with (
      if x.conn.cs_model.model_control = CS.ControlHandshaking CS.HsClientHelloReceived then
        eliminate forall (s:A.source) (y:E.local) hist bytes m n.
          Source.installed v s /\ y.conn.cs_model.model_config == s.cfg /\
          y.conn.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived ==>
          dispatch k y hist bytes m n with src x h input cap fuel
      else (
        let d = k.drive N.Server x h input cap fuel in
        let pred (q:N.quantum E.local N.Server (B.length input) cap) =
          Source.contract v N.Server (E.project x) h input cap fuel (P.quantum E.project q) in
        P.implementation_at E.project (Source.contract v) k N.Server x h input cap fuel;
        let one (q:N.quantum E.local N.Server (B.length input) cap) : Lemma (pred q ==> result x q) =
          if pred q then other src x q in
        FStar.Classical.forall_intro one;
        D.supported_mono d pred (result x))))

private let nonnegative (n:nat) (p:real{0.0R <=. p}) : Lemma (0.0R <=. of_int n *. p) = ()

let security (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  : Lemma (requires covers b k)
    (ensures G.probability (T.experiment b k a) R.alarm <=.
      of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256) =
  let p = SSProve.Word.point_mass 256 in
  introduce forall (st:T.state E.local) i offered cap (c:N.cell E.local). c.side == N.Server ==>
    Loss.at_drive b k R.alarm p st i offered cap c
  with (
    if c.side = N.Server && T.invariant k st && not (R.alarm st) && L.length st.past < b.actions &&
      st.world.at i == Some c && c.live && cap <= st.world.output_left && st.world.work_left > 0 then (
      let n = min offered (B.length c.pending) in let input = B.take n c.pending in
      let fuel = min b.per_drive st.world.work_left in let act = N.Drive i offered cap in
      let h = st.world.rng in let x = c.local in let d = k.drive N.Server x h input cap fuel in
      assert (dispatch k x h input cap fuel);
      if D.supported d (result x) then (
        silent k st i c n cap fuel act d;
        SSProve.Word.point_mass_bounds 256;
        nonnegative (L.length st.past) p)
      else eliminate exists (src:A.source) (f:pos) (ep:M.endpoint src f)
        (run:F.draw -> Tot (N.quantum E.local N.Server (B.length input) cap)) (rng:RR.source)
        (policy:RR.failure_policy{RR.per_call rng policy}) (hist:RR.trace).
        x == ep /\ (forall v. run v == M.issue src f ep (B.length input) cap v) /\
        TLS13.Crypto.RandomTrace.public_history hist == h /\ d == F.draw_law run rng policy hist
      with (R.refresh k st src f ep fuel i c n cap act rng policy hist run)));
  R.scheduler b k a
