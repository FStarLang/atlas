module Atlas.KeySchedule.ActivePairControllerHistory

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module P = Atlas.KeySchedule.ActiveTraceProjection
module Route = Atlas.KeySchedule.ActiveProducerRoute
module Addr = Atlas.KeySchedule.ActiveReportHandle
module F = Atlas.KeySchedule.ActiveBufferedAuthentication
module Report = Atlas.KeySchedule.ActiveFirstReport
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module H = Atlas.KeySchedule.ActiveFinishedInstall
module C = Atlas.KeySchedule.ActiveChronology
module SF = Atlas.KeySchedule.ActiveServerFinishedWrite
module Src = Atlas.KeySchedule.ActiveAuthBranches
module Clock = Atlas.KeySchedule.ActiveServerClock
module B = TLS13.Bytes
module L = FStar.List.Tot

#set-options "--z3rlimit 10"

// Other sessions can use the same handle. Their productions need not be
// simulated by a selected Send: inclusion, not list equality, gives freshness.
let covered (h:H.handle) (past:list (Cut.tick E.local)) (seen:list TLS13.Crypto.Spec.digest32) =
  forall d. L.mem d seen ==> L.mem d (Route.seen h (P.trace E.project past))

let unchanged (h:H.handle) (t:Cut.tick E.local) (past:list (Cut.tick E.local)) (seen:list TLS13.Crypto.Spec.digest32)
  : Lemma (requires covered h past seen) (ensures covered h (t::past) seen) =
  match Route.sent h (P.tick E.project t) with | None | Some _ -> ()

let produced (h:H.handle) (server:N.sid) (c:N.cell E.local{c.side == N.Server /\ E.synchronized c.local /\
    SF.enabled c.local.conn /\ Addr.address c.local.conn.cs_model.model_handshake == Some h})
  (ticks:pos{c.local.pc == E.Server (Clock.Tick ticks)}) (src:Src.source{c.local.conn.cs_model.model_config == src.cfg})
  (input:B.bytes) (cap work:nat) (past:list (Cut.tick E.local)) (seen:list TLS13.Crypto.Spec.digest32)
  (hash:Hash.hash{Hash.realizes hash}) (msg:Hash.input{msg == c.local.conn.cs_model.model_handshake.hs_transcript})
  : Lemma (requires covered h past seen)
    (ensures (let q = E.server_finished_write src c.local (B.length input) cap in
      covered h (Cut.Ran server c input cap work q::past) (hash msg::seen))) =
  let st = c.local.conn in let l = SF.local st cap in
  SF.generates st cap src.cred.identity src.cred.scalar;
  Route.local_produced src l;
  let q = E.server_finished_write src c.local (B.length input) cap in
  let t = Cut.Ran server c input cap work q in
  assert (Route.sent h (P.tick E.project t) == Some (hash msg));
  unchanged h t past seen

let reported (raw:Cut.cut E.local) (hash:Hash.hash) (st:C.state E.local) (msg:Hash.input)
  (tag:TLS13.Crypto.Spec.digest32) (seen:list TLS13.Crypto.Spec.digest32)
  : Lemma (requires (let r = P.cut E.project raw in F.target_check r hash st /\
    Report.report E.project hash st == Report.Finished msg tag /\
    (match Addr.report_address r with | None -> False | Some h -> covered h raw.prior seen)))
    (ensures not (L.mem (hash msg) seen)) = ()

module J = Atlas.KeySchedule.ActivePairJournalCut
module I = Atlas.KeySchedule.ActivePairInterleaving
module D = SSProve.Distribution
module Input = Atlas.KeySchedule.ActivePairReceiptInput
module Guess = Atlas.KeySchedule.ActiveCutGuess

let selected (st:C.state E.local) (raw:Cut.cut E.local) (h:H.handle) (hash:Hash.hash) (seen:list TLS13.Crypto.Spec.digest32) : GTot prop =
  let r = P.cut E.project raw in
  F.target_check r hash st /\ Addr.report_address r == Some h /\ covered h raw.prior seen /\
  (match Guess.first_bad st.past with | Some (_,i) -> Cut.first i st.past == Some raw | None -> False)

let fresh (st:C.state E.local) (raw:Cut.cut E.local) (h:H.handle) (hash:Hash.hash) (seen:list TLS13.Crypto.Spec.digest32) (msg:Hash.input)
  : Lemma (requires selected st raw h hash seen /\ Input.recorded raw.after.conn msg)
    (ensures not (L.mem (hash msg) seen)) =
  match Report.report E.project hash st with
  | Report.Finished t v ->
    Input.report (P.cut E.project raw) hash t msg v;
    reported raw hash st msg v seen
  | _ -> false_elim ()

module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Sig = Atlas.KeySchedule.ActiveSampledSignature
module X = Atlas.KeySchedule.X25519
module Pos = Atlas.KeySchedule.ActivePairPositions

let located (hash:Hash.hash) (st:C.state E.local) : GTot prop =
  forall i j. Hit.hit hash (i,j) st ==> exists client raw h.
    Cut.first client st.past == Some raw /\ Pos.guard (P.cut E.project raw) client i j /\
    (forall seen. covered h raw.Cut.prior seen ==> selected st raw h hash seen)

let sampled (#c:pos) (p:Sig.implementation E.local c{p.project == E.project}) (#t:Type0) (b:N.limits)
  (d:N.law (Sig.provisioned p){D.supported d F.native_initial}) (coins:N.law t) (strategy:N.public_setup -> t -> N.adversary)
  (hash:Hash.hash{Hash.realizes hash}) (f:X.functions{X.realizes f}) (base:TLS.Components.state) :
  Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures D.supported (D.bind (Sig.setup d) (Report.trace_at b coins strategy)) (located hash)) =
  F.sampled_boundary p b d coins strategy hash f base;
  let one (st:C.state E.local) : Lemma (F.at_boundary f base hash st ==> located hash st) =
    if F.at_boundary f base hash st then
      introduce forall i j. Hit.hit hash (i,j) st ==> exists client raw h.
        Cut.first client st.past == Some raw /\ Pos.guard (P.cut E.project raw) client i j /\
        (forall seen. covered h raw.Cut.prior seen ==> selected st raw h hash seen)
      with introduce _ ==> _ with (
        let Some (_,client) = Guess.first_bad st.past in let Some raw = Cut.first client st.past in
        let r = P.cut E.project raw in
        assert (F.target_check r hash st);
        let h = Some?.v (Addr.report_address r) in
        introduce exists c raw' h'. Cut.first c st.past == Some raw' /\ Pos.guard (P.cut E.project raw') c i j /\
          (forall seen. covered h' raw'.Cut.prior seen ==> selected st raw' h' hash seen)
        with client raw h and ()) in
  FStar.Classical.forall_intro one;
  D.supported_mono (D.bind (Sig.setup d) (Report.trace_at b coins strategy)) (F.at_boundary f base hash) (located hash)

private let step (h:H.handle) (b:N.limits) (k:N.kernel E.local) (st:C.state E.local)
  (act:N.action) (seen:list TLS13.Crypto.Spec.digest32{covered h st.past seen}) :
  Lemma (D.supported (C.step b k st act) (fun x -> covered h x.past seen)) =
  let ok (x:C.state E.local) = covered h x.past seen in
  if C.enabled b st.world act then (
    let N.Drive i offered cap = act in let Some c = st.world.at i in
    let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
    let input = B.take n c.pending in let d = k.drive c.side c.local st.world.rng input cap work in
    let cont = C.drive_result k st i c n cap work act in
    C.driven_step b k st i offered cap c;
    let one (q:N.quantum E.local c.side n cap) : Lemma (D.supported (cont q) ok) =
      unchanged h (Cut.Ran i c input cap work q) st.past seen in
    FStar.Classical.forall_intro one;
    D.supported_all d (fun q -> D.supported (cont q) ok); D.supported_bind d cont ok)
  else (
    let t = Cut.Quiet (C.disclosure k act) in
    unchanged h t st.past seen;
    D.supported_mono (C.quiet b k st act) (fun x -> x.past == t::st.past) ok;
    match act with | N.Drive i _ _ -> (match st.world.at i with | None | Some _ -> ()) | _ -> ())

let boundary (h:H.handle) (seen:list TLS13.Crypto.Spec.digest32) (z:J.boundary E.local) =
  match z with | J.Ended st | J.DriveAt st _ _ _ _ -> covered h st.past seen

let rec interleave (h:H.handle) (mask:N.sid -> bool) (b:N.limits) (k:N.kernel E.local)
  (a:N.strategy) (fuel:nat) (st:C.state E.local) (seen:list TLS13.Crypto.Spec.digest32) :
  Lemma (requires covered h st.past seen)
    (ensures D.supported (J.until mask b k a fuel st) (boundary h seen)) (decreases fuel) =
  if fuel > 0 then (
    let r = fuel-1 in let next = J.until mask b k a r in let choices = a st.world.public_log in
    let at = J.advance mask b k st r next in let ok = boundary h seen in
    J.unfold_until mask b k a fuel st;
    let one (choice:option N.action) : Lemma (D.supported (at choice) ok) =
      match choice with | None -> () | Some act ->
      if I.target mask st.world act then (match act with | N.Drive _ _ _ | _ -> ()) else (
        let d = C.step b k st act in step h b k st act seen;
        let sub (x:C.state E.local) : Lemma (covered h x.past seen ==> D.supported (next x) ok) =
          if covered h x.past seen then interleave h mask b k a r x seen in
        FStar.Classical.forall_intro sub;
        D.supported_mono d (fun x -> covered h x.past seen) (fun x -> D.supported (next x) ok);
        D.supported_bind d next ok;
        match act with | N.Drive _ _ _ | _ -> ()) in
    FStar.Classical.forall_intro one; D.supported_all choices (fun c -> D.supported (at c) ok);
    D.supported_bind choices at ok)
