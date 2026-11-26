module Atlas.KeySchedule.ActivePairEarlyPeer

module Cut = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module G = Atlas.KeySchedule.ActivePairGate
module Pos = Atlas.KeySchedule.ActivePairPositions
module P = Atlas.KeySchedule.ActiveTraceProjection
module Lock = Atlas.KeySchedule.ActivePairClientLock
module C = Atlas.KeySchedule.ActiveClientSession
module Chain = Atlas.KeySchedule.ActiveSessionChain
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Guess = Atlas.KeySchedule.ActiveCutGuess
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

private let rec split (ts:list FC.tick) (n:nat{n < L.length ts}) :
  Tot (v:(list FC.tick & FC.tick & list FC.tick){let newer,t,old = v in
    ts == L.append newer (t::old) /\ L.length old == n /\ Pos.at n ts == Some t}) (decreases ts) =
  let hd::tl = ts in if n = L.length tl then [],hd,tl else
  let pre,t,old = split tl n in hd::pre,t,old

private let rec oldest (n:nat) (ts:list FC.tick) : Tot (list FC.tick) (decreases ts) =
  match ts with | [] -> [] | _::tl -> if L.length ts <= n then ts else oldest n tl

private let rec suffix (later old:list FC.tick) :
  Lemma (oldest (L.length old) (L.append later old) == old) (decreases later) =
  match later with | [] -> (match old with | [] | _::_ -> ())
  | _::tl -> LP.append_length tl old; suffix tl old

private let rec front (ts:list FC.tick) (n:nat{n <= L.length ts}) :
  Tot (xs:list FC.tick{ts == L.append xs (oldest n ts) /\ L.length (oldest n ts) == n}) (decreases ts) =
  match ts with | [] -> [] | t::tl -> if n = L.length ts then [] else t::front tl n

private let align (head prior past:list FC.tick) :
  Pure (xs:list FC.tick{prior == L.append xs past})
    (requires L.length past <= L.length prior /\ oldest (L.length past) (L.append head prior) == past)
    (ensures fun _ -> True) =
  let n = L.length past in let xs = front prior n in let back = oldest n prior in
  LP.append_assoc head xs back; suffix (L.append head xs) back; xs

private let rec clean (later old:list FC.tick) :
  Lemma (requires not (HR.alarm (L.append later old)) /\ P.steps C.contract (L.append later old) /\
    P.steps Lock.consistent (L.append later old) /\ Chain.chain (L.append later old))
    (ensures not (HR.alarm old) /\ P.steps C.contract old /\ P.steps Lock.consistent old /\ Chain.chain old)
    (decreases later) =
  match later with | [] -> () | t::tl -> (match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ()); clean tl old

let peered (client:N.sid) (i:nat) (past:list FC.tick) =
  (match Pos.at i past with | Some (Cut.Ran j _ _ _ _ _) -> j == client | _ -> False) /\
  (match Chain.last client past with | Some (N.Client,_,x,_) ->
    Some? x.cs_model.model_handshake.hs_client_hello /\ Some? x.cs_model.model_handshake.hs_server_hello
   | _ -> False)

// Work backwards from the first bad report. The second guess is not
// assumed to have been reached, and no server receipt is supplied.
let excludes (client:N.sid) (h:Hash.hash) (i j:nat) (st out:T.state E.local)
  (past:list FC.tick{past == P.trace E.project st.past /\ i < L.length past /\ L.length past <= j /\ peered client i past}) :
  Lemma (requires G.extends st.past out /\ P.steps C.contract (P.trace E.project out.past) /\
    P.steps Lock.consistent (P.trace E.project out.past))
    (ensures not (Hit.hit h (i,j) out)) =
  if Hit.hit h (i,j) out then (
    let ts = P.trace E.project out.past in
    let Some (_,sid) = Guess.first_bad out.past in let Some raw = Cut.first sid out.past in
    let r = P.cut E.project raw in
    assert (Pos.guard r sid i j);
    assert (Some? (Pos.at j r.prior)); Pos.within j r.prior;
    P.first E.project sid out.past; Cut.original sid ts r; P.chain E.project out.past;
    eliminate exists post acc. ts == L.append post (acc::r.prior) /\ Cut.first sid r.prior == None /\
      Cut.here sid acc r.prior == Some r with (
      clean post (acc::r.prior); clean [acc] r.prior;
      let later,flight,prior = split r.prior j in
      assert (r.prior == L.append later (flight::prior) /\ L.length prior == j);
      let mid,u,old = split past i in
      eliminate exists tail. out.past == L.append tail st.past with (
        LP.map_append (P.tick E.project) tail st.past;
        suffix (P.trace E.project tail) past;
        let head = L.append post (acc::later) in LP.append_assoc post (acc::later) (flight::prior);
        assert (ts == L.append head (flight::prior));
        LP.append_assoc head [flight] prior;
        assert (oldest (L.length past) ts == past);
        let future = align (L.append head [flight]) prior past in
        G.fixed (L.append later (flight::future)) past i;
        LP.append_assoc later (flight::future) past;
        assert (Pos.at i r.prior == Some u);
        (match u with | Cut.Quiet _ -> false_elim () | Cut.Ran _ _ _ _ _ _ -> assert (client == sid));
        Lock.guarded sid r acc flight u later future mid old)))

module J = Atlas.KeySchedule.ActivePairOfferJournal
module Score = Atlas.KeySchedule.ActiveGhostScore
open FStar.Real

private let rec zero (#s:Type0) (d:D.dist s) (hit:s -> GTot bool) :
  Lemma (requires D.supported d (fun u -> not (hit u))) (ensures Score.probability d hit == 0.0R) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> zero l hit; zero r hit | _ -> ()

module Init = Atlas.KeySchedule.ActiveInitializedProjection

let client_steps (k:N.kernel E.local) =
  forall (u:T.state E.local). T.invariant k u ==>
    P.steps C.contract (P.trace E.project u.past) /\ P.steps Lock.consistent (P.trace E.project u.past)

let initialized_steps (inv:Init.domain E.local) (k:N.kernel E.local{Init.initializes inv k /\
  Init.implements inv k E.project C.contract /\ Init.implements inv k E.project Lock.consistent}) :
  Lemma (client_steps k) =
  let one (u:T.state E.local) : Lemma (T.invariant k u ==>
    P.steps C.contract (P.trace E.project u.past) /\ P.steps Lock.consistent (P.trace E.project u.past)) =
    if T.invariant k u then (
      Init.history inv E.project C.contract k u.past;
      Init.history inv E.project Lock.consistent k u.past) in
  FStar.Classical.forall_intro one

let unrestricted_steps (k:N.kernel E.local{P.implements k E.project C.contract /\ P.implements k E.project Lock.consistent}) :
  Lemma (client_steps k) =
  let one (u:T.state E.local) : Lemma (T.invariant k u ==>
    P.steps C.contract (P.trace E.project u.past) /\ P.steps Lock.consistent (P.trace E.project u.past)) =
    if T.invariant k u then (
      P.project_steps E.project C.contract k u.past; P.project_steps E.project Lock.consistent k u.past) in
  FStar.Classical.forall_intro one

let resumed (client:N.sid) (h:Hash.hash) (i j:nat) (b:N.limits)
  (k:N.kernel E.local{client_steps k})
  (a:N.strategy) (z:J.boundary E.local) :
  Lemma (requires (let st = J.state_at z in let past = P.trace E.project st.past in
    T.invariant k st /\ i < L.length past /\ L.length past <= j /\ peered client i past))
    (ensures Score.probability (J.resume client b k a z) (Hit.hit h (i,j)) == 0.0R) =
  let st = J.state_at z in let ok (u:T.state E.local) : prop = not (Hit.hit h (i,j) u) in
  let past = P.trace E.project st.past in
  let keep (u:T.state E.local) = T.invariant k u /\ G.extends st.past u in
  let reject (u:T.state E.local) : Lemma (keep u ==> ok u) =
    if keep u then (
      assert (P.steps C.contract (P.trace E.project u.past) /\ P.steps Lock.consistent (P.trace E.project u.past));
      excludes client h i j st u past) in
  FStar.Classical.forall_intro reject;
  introduce exists xs. st.past == L.append xs st.past with [] and ();
  let follow act r : Lemma (D.supported (T.follow b k st (T.run b k a r) (Some act)) ok) =
    let d = T.step b k st act in let next = T.run b k a r in G.suffix_step b k st act;
    D.supported_mono d (fun u -> T.invariant k st ==> T.invariant k u) (T.invariant k);
    D.supported_conj d (T.invariant k) (G.extends st.past);
    let after (u:T.state E.local) : Lemma (keep u ==> D.supported (next u) ok) =
      if keep u then (
        T.sound b k a r u; G.suffix b k a r u;
        let sub (v:T.state E.local) : Lemma (G.extends u.past v ==> G.extends st.past v) =
          if G.extends u.past v then G.link st.past u v in
        FStar.Classical.forall_intro sub; D.supported_mono (next u) (G.extends u.past) (G.extends st.past);
        D.supported_conj (next u) (T.invariant k) (G.extends st.past);
        D.supported_mono (next u) keep ok) in
    FStar.Classical.forall_intro after; D.supported_mono d keep (fun u -> D.supported (next u) ok);
    D.supported_bind d next ok in
  (match z with | J.Ended _ | J.Guess _ None _ -> reject st
   | J.Guess _ (Some act) r -> follow act r | J.Drive _ o cap _ r -> follow (N.Drive client o cap) r);
  zero (J.resume client b k a z) (Hit.hit h (i,j))

module U = Atlas.KeySchedule.ActivePairOfferCoupling
module W = Atlas.KeySchedule.ActivePairOfferWait
module Resume = Atlas.KeySchedule.ActivePairOfferResume
module CS = TLS13.Spec.StateMachine

let received (client:N.sid) (h:Hash.hash) (i j:nat) (b:N.limits)
  (k:N.kernel E.local{client_steps k})
  (a:N.strategy) (p:U.profile) (x:W.local{W.Received? x.progress}) (z:J.boundary E.local) :
  Lemma (requires (let st = J.state_at z in let past = P.trace E.project st.past in
    T.invariant k st /\ U.tracked client p x st /\ i < L.length past /\ L.length past <= j /\
    (match Pos.at i past with | Some (Cut.Ran sid _ _ _ _ _) -> sid == client | _ -> False)))
    (ensures Resume.resume client b k a (Score.indicator (Hit.hit h (i,j))) x z == 0.0R) =
  let st = J.state_at z in let past = P.trace E.project st.past in
  let Some (N.Client,_,ep,_) = Chain.last client st.past in
  let W.Received sh raw ticks offer = x.progress in
  assert (U.aligned p x ep);
  assert ((W.prior p.cfg x).projection == Some (Atlas.KeySchedule.ActivePairReceiveState.view ep.conn));
  assert (ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloReceived);
  Lock.journal ep.conn; P.last E.project client st.past;
  assert (peered client i past); resumed client h i j b k a z
