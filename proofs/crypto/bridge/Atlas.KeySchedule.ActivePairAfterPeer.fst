module Atlas.KeySchedule.ActivePairAfterPeer

#set-options "--z3rlimit_factor 4"

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module H = Atlas.KeySchedule.ActiveCollisionReport
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Guess = Atlas.KeySchedule.ActiveCutGuess
module Cut = Atlas.KeySchedule.ActiveCut
module Gate = Atlas.KeySchedule.ActivePairGate
module Pos = Atlas.KeySchedule.ActivePairPositions
module P = Atlas.KeySchedule.ActiveTraceProjection
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Lock = Atlas.KeySchedule.ActivePairClientLock
module Client = Atlas.KeySchedule.ActiveClientSession
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module I = Atlas.KeySchedule.ActiveFinishedInstall
module Enc = Atlas.KeySchedule.Encoding
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Chain = Atlas.KeySchedule.ActiveSessionChain
module D = SSProve.Distribution
module Score = Atlas.KeySchedule.ActiveGhostScore
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

let owner (client:N.sid) (i:nat) (ts:list FC.tick) =
  match Pos.at i ts with | Some (Cut.Ran sid _ _ _ _ _) -> sid == client | _ -> False

let issued (server:N.sid) (j:nat) (h:I.handle) (ts:list FC.tick) =
  match Pos.at j ts with | Some t -> HR.emitted t == Some {HR.handle=h;side=N.Server;sid=server} | None -> False

// Identify the accepting client from the immutable first guess, rather
// than treating the report SID as an input to the reduction.
let report_client (client:N.sid) (i j:nat) (ts:list FC.tick{i < L.length ts /\ i < j /\ owner client i ts})
  (tail:list FC.tick) (r:Cut.cut CS.connection_state) (sid:N.sid) :
  Lemma (requires Cut.first sid (L.append tail ts) == Some r /\ Pos.guard r sid i j)
    (ensures sid == client) =
  assert (Some? (Pos.at j r.prior)); Pos.within j r.prior;
  Cut.original sid (L.append tail ts) r;
  eliminate exists post acc. L.append tail ts == L.append post (acc::r.prior) /\
    Cut.first sid r.prior == None /\ Cut.here sid acc r.prior == Some r with (
      Gate.fixed tail ts i; Gate.fixed post (acc::r.prior) i; Gate.fixed [acc] r.prior i;
      assert (Pos.at i ts == Pos.at i r.prior);
      match Pos.at i ts with | Some (Cut.Ran _ _ _ _ _ _) -> () | _ -> false_elim ())

let excludes (client server:N.sid) (i j:nat{i < j}) (u v:nat) (target:B.bytes)
  (x:CS.connection_state) (hash:H.hash) (st out:T.state E.local) :
  Lemma (requires (let ts = P.trace E.project st.past in
    j < L.length ts /\ owner client i ts /\ issued server j (I.address u v (Enc.from_bytes target)) ts /\
    Lock.peer client x ts /\
    (Corr.transcript_checkpoint_bytes Id.TH_SH x.cs_model.model_handshake <> Some target \/
      Atlas.KeySchedule.ActiveReceiptFrame.address x <> Some (I.address u v (Enc.from_bytes target))) /\
    Gate.extends st.past out /\ P.steps Client.contract (P.trace E.project out.past) /\
    P.steps Lock.consistent (P.trace E.project out.past)))
    (ensures not (Hit.hit hash (i,j) out)) =
  if Hit.hit hash (i,j) out then (
    let Some (_,sid) = Guess.first_bad out.past in let Some raw = Cut.first sid out.past in
    let r = P.cut E.project raw in let ts = P.trace E.project st.past in let all = P.trace E.project out.past in
    assert (Pos.guard r sid i j); P.first E.project sid out.past; P.chain E.project out.past;
    eliminate exists later. out.past == L.append later st.past with (
      LP.map_append (P.tick E.project) later st.past; let tail = P.trace E.project later in
      report_client client i j ts tail r sid;
      Lock.peer_persists client x tail ts;
        Cut.original sid all r;
        eliminate exists post acc. all == L.append post (acc::r.prior) /\ Cut.first sid r.prior == None /\
          Cut.here sid acc r.prior == Some r with (
            assert (Some? (Pos.at j r.prior)); Pos.within j r.prior;
            Gate.fixed post (acc::r.prior) j; Gate.fixed [acc] r.prior j; Gate.fixed tail ts j;
            let handle = I.address u v (Enc.from_bytes target) in
            assert (Atlas.KeySchedule.ActiveReportHandle.report_address r == Some handle);
            let rec clean (pre base:list FC.tick) : Lemma
              (requires Chain.chain (L.append pre base) /\ P.steps Client.contract (L.append pre base) /\
                P.steps Lock.consistent (L.append pre base))
              (ensures Chain.chain base /\ P.steps Client.contract base /\ P.steps Lock.consistent base) (decreases pre) =
              match pre with | [] -> () | t::rest ->
                (match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ()); clean rest base in
            clean post (acc::r.prior); Lock.final_address sid r acc handle;
            Lock.persists sid handle post (acc::r.prior); Lock.common_address sid x handle all;
            Lock.checkpoint x u v target)))

open FStar.Real

module Cont = Atlas.KeySchedule.ActiveProjectedContinuation

let checked (st:T.state E.local) =
  Cont.holds E.project Client.contract st /\ Cont.holds E.project Lock.consistent st

private let rec zero (#s:Type0) (d:D.dist s) (hit:s -> GTot bool) :
  Lemma (requires D.supported d (fun u -> not (hit u))) (ensures Score.probability d hit == 0.0R) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> zero l hit; zero r hit | _ -> ()

let extends_checked (st out:T.state E.local) = checked out /\ Gate.extends st.past out

let future (b:N.limits) (k:N.kernel E.local{P.implements k E.project Client.contract /\ P.implements k E.project Lock.consistent})
  (a:N.strategy) (fuel:nat) (st:T.state E.local{checked st}) :
  Lemma (D.supported (T.run b k a fuel st) (extends_checked st)) =
  let d = T.run b k a fuel st in
  Cont.run E.project Client.contract b k a fuel st; Cont.run E.project Lock.consistent b k a fuel st;
  D.supported_conj d (Cont.holds E.project Client.contract) (Cont.holds E.project Lock.consistent);
  D.supported_mono d (fun out -> Cont.holds E.project Client.contract out /\ Cont.holds E.project Lock.consistent out) checked;
  Gate.suffix b k a fuel st;
  D.supported_conj d checked (Gate.extends st.past);
  D.supported_mono d (fun x -> checked x /\ Gate.extends st.past x) (extends_checked st)

let forced_future (b:N.limits) (k:N.kernel E.local{P.implements k E.project Client.contract /\ P.implements k E.project Lock.consistent})
  (a:N.strategy) (fuel:nat) (st:T.state E.local{checked st}) (act:N.action) :
  Lemma (D.supported (T.follow b k st (T.run b k a fuel) (Some act)) (extends_checked st)) =
  let d = T.step b k st act in let next = T.run b k a fuel in
  Cont.step E.project Client.contract b k st act; Cont.step E.project Lock.consistent b k st act;
  D.supported_conj d (Cont.holds E.project Client.contract) (Cont.holds E.project Lock.consistent);
  D.supported_mono d (fun out -> Cont.holds E.project Client.contract out /\ Cont.holds E.project Lock.consistent out) checked;
  Gate.suffix_step b k st act; D.supported_conj d checked (Gate.extends st.past);
  D.supported_mono d (fun x -> checked x /\ Gate.extends st.past x) (extends_checked st);
  let sub mid : Lemma (extends_checked st mid ==> D.supported (next mid) (extends_checked st)) =
    if extends_checked st mid then (
      future b k a fuel mid;
      let one out : Lemma (extends_checked mid out ==> extends_checked st out) =
        if extends_checked mid out then Gate.link st.past mid out in
      FStar.Classical.forall_intro one;
      D.supported_mono (next mid) (extends_checked mid) (extends_checked st)) in
  FStar.Classical.forall_intro sub;
  D.supported_mono d (extends_checked st) (fun mid -> D.supported (next mid) (extends_checked st));
  D.supported_bind d next (extends_checked st)

let missed_on (client server:N.sid) (i j:nat{i < j}) (u v:nat) (target:B.bytes)
  (x:CS.connection_state) (hash:H.hash) (st:T.state E.local) (d:D.dist (T.state E.local)) :
  Lemma (requires D.supported d (extends_checked st) /\ (let ts = P.trace E.project st.past in
    j < L.length ts /\ owner client i ts /\ issued server j (I.address u v (Enc.from_bytes target)) ts /\
    Lock.peer client x ts /\ (Corr.transcript_checkpoint_bytes Id.TH_SH x.cs_model.model_handshake <> Some target \/
      Atlas.KeySchedule.ActiveReceiptFrame.address x <> Some (I.address u v (Enc.from_bytes target)))))
    (ensures Score.probability d (Hit.hit hash (i,j)) == 0.0R) =
  let one out : Lemma (extends_checked st out ==> not (Hit.hit hash (i,j) out)) =
    if extends_checked st out then excludes client server i j u v target x hash st out in
  FStar.Classical.forall_intro one;
  D.supported_mono d (extends_checked st) (fun out -> not (Hit.hit hash (i,j) out));
  zero d (Hit.hit hash (i,j))

let missed (client server:N.sid) (i j:nat{i < j}) (u v:nat) (target:B.bytes)
  (x:CS.connection_state) (hash:H.hash) (b:N.limits)
  (k:N.kernel E.local{P.implements k E.project Client.contract /\ P.implements k E.project Lock.consistent})
  (a:N.strategy) (fuel:nat) (st:T.state E.local{checked st}) :
  Lemma (requires (let ts = P.trace E.project st.past in
    j < L.length ts /\ owner client i ts /\ issued server j (I.address u v (Enc.from_bytes target)) ts /\
    Lock.peer client x ts /\ (Corr.transcript_checkpoint_bytes Id.TH_SH x.cs_model.model_handshake <> Some target \/
      Atlas.KeySchedule.ActiveReceiptFrame.address x <> Some (I.address u v (Enc.from_bytes target)))))
    (ensures Score.probability (T.run b k a fuel st) (Hit.hit hash (i,j)) == 0.0R) =
  future b k a fuel st;
  missed_on client server i j u v target x hash st (T.run b k a fuel st)

module Setup = Atlas.KeySchedule.ActivePairClientSetup
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module W = Atlas.KeySchedule.ActivePairOfferWait

let rejected_on (client server:N.sid) (i j:nat{i < j}) (u v:nat) (target:B.bytes)
  (p:U.profile) (x:W.local) (hash:H.hash) (st:T.state E.local{checked st /\ U.tracked client p x st})
  (d:D.dist (T.state E.local){D.supported d (extends_checked st)}) :
  Lemma (requires (let ts = P.trace E.project st.past in
    j < L.length ts /\ owner client i ts /\ issued server j (I.address u v (Enc.from_bytes target)) ts /\
    None? (Setup.resume target x)))
    (ensures Score.probability d (Hit.hit hash (i,j)) == 0.0R) =
  match x.progress with | W.Prefix s -> (match s with | Atlas.KeySchedule.ActivePairOfferCursor.Live _ _ _
    | Atlas.KeySchedule.ActivePairOfferCursor.Closed -> false_elim ())
  | W.Received sh raw ticks offer ->
    let Some (N.Client,_,ep,_) = Chain.last client st.past in
    assert (U.aligned p x ep);
    assert ((W.prior p.cfg x).projection == Some (Atlas.KeySchedule.ActivePairReceiveState.view ep.conn));
    assert (ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloReceived);
    Lock.journal ep.conn; P.last E.project client st.past;
    missed_on client server i j u v target ep.conn hash st d

let rejected (client server:N.sid) (i j:nat{i < j}) (u v:nat) (target:B.bytes)
  (p:U.profile) (x:W.local) (hash:H.hash) (b:N.limits)
  (k:N.kernel E.local{P.implements k E.project Client.contract /\ P.implements k E.project Lock.consistent})
  (a:N.strategy) (fuel:nat) (st:T.state E.local{checked st /\ U.tracked client p x st}) :
  Lemma (requires (let ts = P.trace E.project st.past in
    j < L.length ts /\ owner client i ts /\ issued server j (I.address u v (Enc.from_bytes target)) ts /\
    None? (Setup.resume target x)))
    (ensures Score.probability (T.run b k a fuel st) (Hit.hit hash (i,j)) == 0.0R) =
  future b k a fuel st;
  rejected_on client server i j u v target p x hash st (T.run b k a fuel st)

module Refresh = Atlas.KeySchedule.ActivePairRefresh
module Game = Atlas.KeySchedule.ActivePairHelloGame
module M = Atlas.KeySchedule.ActiveMixedRefresh
module Src = Atlas.KeySchedule.ActiveAuthBranches
module Hello = Atlas.KeySchedule.ActivePairHello
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Cr = TLS13.Crypto.Spec
module BH = TLS13.Impl.Server.Driver.BufferedHandshake

private let receipt (server:N.sid) (c:N.cell E.local{c.side == N.Server}) (input:B.bytes) (cap work:nat)
  (q:N.quantum E.local N.Server (B.length input) cap) (h:I.handle) :
  Lemma (requires None? c.local.conn.cs_model.model_handshake.hs_server_hello /\
    Atlas.KeySchedule.ActiveReportHandle.address q.local'.conn.cs_model.model_handshake == Some h)
    (ensures HR.emitted (P.tick E.project (Cut.Ran server c input cap work q)) ==
      Some {HR.handle=h;side=N.Server;sid=server}) = ()

private let cons (t:Cut.tick E.local) (ts:list (Cut.tick E.local)) :
  Lemma (P.trace E.project (t::ts) == P.tick E.project t :: P.trace E.project ts) = ()

let after_issue (client server:N.sid{client <> server}) (i j:nat{i < j}) (p:U.profile) (x:W.local)
  (hash:H.hash) (b:N.limits) (k:N.kernel E.local)
  (a:N.strategy) (fuel offered cap:nat)
  (st:T.state E.local{checked st /\ U.tracked client p x st /\ L.length st.past == j /\ cap <= st.world.output_left})
  (c:Refresh.cell st server) (src:Src.source) (ticks:pos) (ep:M.endpoint src ticks{ep == c.local})
  (f:X.functions{X.realizes f}) (sk:Cr.x25519_private) (material:B.bytes_of_len 128) :
  Lemma (requires owner client i (P.trace E.project st.past) /\ Hello.classical ep.conn sk /\ not (BH.uses_hybrid_flight ep.conn) /\
    (let n = min offered (B.length c.pending) in let q = M.issue src ticks ep n cap (Some material) in
     let post = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
     D.supported (T.run b k a fuel post) (extends_checked post)))
    (ensures (let n = min offered (B.length c.pending) in let d = Some material in
      let out = Game.native src ticks ep n cap d in
      match out.issued with | None -> True | Some (_,target) -> None? (Setup.resume target x) ==>
        Refresh.after b k a fuel hash i j server offered cap st c (M.issue src ticks ep n cap d) == 0.0R)) =
  let n = min offered (B.length c.pending) in let input = B.take n c.pending in let work = min b.per_drive st.world.work_left in
  let d = Some material in let q = M.issue src ticks ep n cap d in let out = Game.native src ticks ep n cap d in
  match out.issued with | None -> () | Some (v,target) -> if None? (Setup.resume target x) then (
    let post = T.driven k st server c n cap work (N.Drive server offered cap) q in
    let tick = Cut.Ran server c input cap work q in let t = P.tick E.project tick in let prior = P.trace E.project st.past in
    let u = DH.encode (f.public sk) in
    Game.agrees src ticks ep n cap f sk (Hello.builder (Hello.header_of ep.conn)) d;
    TLS13.ConnectionState.ServerHelloSelectionLink.lemma_consistent_server_hello_none_pre_send ep.conn;
    receipt server c input cap work q (I.address u v (Enc.from_bytes target));
    assert (post.past == tick::st.past); cons tick st.past;
    P.logs E.project st.past; Gate.fixed [t] prior i;
    assert (checked post /\ U.tracked client p x post);
    rejected_on client server i j u v target p x hash post (T.run b k a fuel post))

let stopped (sid:N.sid) (ts:list FC.tick) : prop =
  match Chain.last sid ts with | Some (_,_,_,live) -> not live | _ -> False

private let rec final_report (sid:N.sid) (later past:list FC.tick) :
  Lemma (requires stopped sid past /\ Chain.chain (L.append later past))
    (ensures stopped sid (L.append later past) /\ Cut.first sid (L.append later past) == Cut.first sid past)
    (decreases later) =
  match later with | [] -> () | t::rest ->
    (match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ());
    final_report sid rest past;
    match t with | Cut.Quiet _ -> () | Cut.Ran id _ _ _ _ _ ->
      if id = sid then (match Chain.last sid (L.append rest past) with | None | Some (_,_,_,_) -> false_elim ())

let closed_on (client:N.sid) (i j:nat{i < j}) (hash:H.hash) (st:T.state E.local)
  (d:D.dist (T.state E.local){D.supported d (Gate.extends st.past)}) :
  Lemma (requires (let ts = P.trace E.project st.past in owner client i ts /\ j < L.length ts /\ stopped client ts /\
    (match Cut.first client ts with | None -> True | Some r -> L.length r.prior <= j)))
    (ensures Score.probability d (Hit.hit hash (i,j)) == 0.0R) =
  let ts = P.trace E.project st.past in
  let one (out:T.state E.local) : Lemma (Gate.extends st.past out ==> not (Hit.hit hash (i,j) out)) =
    if Gate.extends st.past out /\ Hit.hit hash (i,j) out then (
      let Some (_,sid) = Guess.first_bad out.past in let Some raw = Cut.first sid out.past in
      let r = P.cut E.project raw in assert (Pos.guard r sid i j);
      P.chain E.project out.past; P.first E.project sid out.past;
      eliminate exists later. out.past == L.append later st.past with (
        LP.map_append (P.tick E.project) later st.past; let tail = P.trace E.project later in
        report_client client i j ts tail r sid; final_report sid tail ts;
        assert (Some? (Pos.at j r.prior)); Pos.within j r.prior)) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (Gate.extends st.past) (fun out -> not (Hit.hit hash (i,j) out)); zero d (Hit.hit hash (i,j))

let closed (client:N.sid) (i j:nat{i < j}) (hash:H.hash) (b:N.limits) (k:N.kernel E.local)
  (a:N.strategy) (fuel:nat) (st:T.state E.local) :
  Lemma (requires (let ts = P.trace E.project st.past in owner client i ts /\ j < L.length ts /\ stopped client ts /\
    (match Cut.first client ts with | None -> True | Some r -> L.length r.prior <= j)))
    (ensures Score.probability (T.run b k a fuel st) (Hit.hit hash (i,j)) == 0.0R) =
  Gate.suffix b k a fuel st; closed_on client i j hash st (T.run b k a fuel st)

private let before (sid:N.sid) (ts:list FC.tick) (j:nat{L.length ts <= j}) :
  Lemma (match Cut.first sid ts with | None -> True | Some r -> L.length r.prior <= j) =
  match Cut.first sid ts with | None -> () | Some r -> Cut.original sid ts r;
    eliminate exists newer acc. ts == L.append newer (acc::r.prior) /\ Cut.first sid r.prior == None /\
      Cut.here sid acc r.prior == Some r with (LP.append_length newer (acc::r.prior))

let closed_at_refresh (client server:N.sid{client <> server}) (i j:nat{i < j}) (hash:H.hash) (b:N.limits) (k:N.kernel E.local)
  (a:N.strategy) (fuel offered cap:nat) (st:T.state E.local{L.length st.past == j /\ cap <= st.world.output_left})
  (c:Refresh.cell st server) (q:N.quantum E.local N.Server (min offered (B.length c.pending)) cap) :
  Lemma (requires (let ts = P.trace E.project st.past in owner client i ts /\ stopped client ts))
    (ensures Refresh.after b k a fuel hash i j server offered cap st c q == 0.0R) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let tick = Cut.Ran server c (B.take n c.pending) cap work q in let t = P.tick E.project tick in
  let ts = P.trace E.project st.past in let post = T.driven k st server c n cap work (N.Drive server offered cap) q in
  P.logs E.project st.past; cons tick st.past; Gate.fixed [t] ts i;
  assert (P.trace E.project post.past == t::ts);
  assert (Cut.first client (t::ts) == Cut.first client ts);
  before client ts j;
  closed client i j hash b k a fuel post

module Key = Atlas.KeySchedule.ActivePairHandshakeKeys
module Uniform = Atlas.KeySchedule.ActivePairUniformRefresh
module Bound = TLS13.Impl.ConnectionState.Bounds
module Prim = Atlas.KeySchedule.Primitives
module Tr = Atlas.KeySchedule.Transcript
module RNG = Atlas.KeySchedule.RandomTrace
module Ex = Atlas.KeySchedule.DHExecution
module F = Atlas.KeySchedule.ActiveFocusedDH
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module Sel = Atlas.KeySchedule.ActivePairRefreshSelect
module S = SSProve.Stopped
module O = Atlas.KeySchedule.ActivePairOfferCursor

let compare (client server:N.sid{client <> server}) (i j:nat{i < j}) (profile:U.profile) (x:W.local)
  (hash:H.hash) (b:N.limits) (kernel:N.kernel E.local)
  (a:N.strategy) (fuel offered cap:nat)
  (st:T.state E.local{checked st /\ U.tracked client profile x st /\ L.length st.past == j /\ cap <= st.world.output_left})
  (c:Refresh.cell st server) (src:Src.source) (ticks:pos) (ep:M.endpoint src ticks{ep == c.local})
  (p:TLS.Crypto.primitives{Prim.agrees Bound.max_transcript_len p}) (f:X.functions{X.realizes f})
  (parse:TLS.Check.transcript{Tr.agrees Bound.max_transcript_len parse}) (sk:Cr.x25519_private)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:TLS13.Crypto.RandomTrace.trace)
  (run:Atlas.KeySchedule.ActiveRefreshProgram.draw -> Tot (N.quantum E.local N.Server (min offered (B.length c.pending)) cap))
  (k:Key.resume) (miss:Atlas.KeySchedule.Adaptive.code) (test:S.result (bool & TLS.Components.state) -> Tot real) :
  Lemma (requires (let n = min offered (B.length c.pending) in owner client i (P.trace E.project st.past) /\
    (x.progress == W.Prefix O.Closed ==> stopped client (P.trace E.project st.past)) /\
    Hello.classical ep.conn sk /\ not (BH.uses_hybrid_flight ep.conn) /\ (forall z. 0.0R <=. test z) /\
    (forall d. run d == M.issue src ticks ep n cap d) /\
    (forall material. let q = M.issue src ticks ep n cap (Some material) in
      let post = T.driven kernel st server c n cap (min b.per_drive st.world.work_left) (N.Drive server offered cap) q in
      D.supported (T.run b kernel a fuel post) (extends_checked post)) /\
    (forall material. let out = Game.native src ticks ep n cap (Some material) in
      not (Setup.Closed? (Setup.initial out x)) ==> Refresh.after b kernel a fuel hash i j server offered cap st c (run (Some material)) <=.
        Key.leaf p f parse src ticks ep n cap sk k miss test (Some material))))
    (ensures (let prog = Key.turn (Sel.fresh [] 128) (Hello.builder (Hello.header_of ep.conn))
      (SH.ready ep.conn) (SH.send_room ep.conn) cap ticks (DH.encode (f.public sk)) k miss in
      Refresh.draw_score run rng hist (Refresh.after b kernel a fuel hash i j server offered cap st c) <=.
      D.expect (S.run prog (F.step p f parse) (Ex.written f sk TLS.Components.initial)) test)) =
  let n = min offered (B.length c.pending) in
  let one (m:B.bytes_of_len 128) : Lemma (Some? (Game.native src ticks ep n cap (Some m)).issued ==>
    Refresh.after b kernel a fuel hash i j server offered cap st c (run (Some m)) <=.
      Key.leaf p f parse src ticks ep n cap sk k miss test (Some m)) =
    let out = Game.native src ticks ep n cap (Some m) in Setup.initial_closed out x;
    match out.issued with | None -> () | Some (_,raw) ->
    if Setup.Closed? (Setup.initial out x) then (
      (if None? (Setup.resume raw x) then
        after_issue client server i j profile x hash b kernel a fuel offered cap st c src ticks ep f sk m
       else closed_at_refresh client server i j hash b kernel a fuel offered cap st c (run (Some m)));
      Uniform.leaf_nonnegative p f parse src ticks ep n cap sk k miss test (Some m)) in
  FStar.Classical.forall_intro one; Uniform.compare b kernel a fuel hash i j server offered cap st c src ticks ep
    p f parse sk rng policy hist run k miss test
