module Atlas.KeySchedule.ActivePairReceiptCharge

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module First = Atlas.KeySchedule.ActiveFirstReport
module Guess = Atlas.KeySchedule.ActiveCutGuess
module C = Atlas.KeySchedule.ActiveCut
module P = Atlas.KeySchedule.ActiveTraceProjection
module Addr = Atlas.KeySchedule.ActiveReportHandle
module Route = Atlas.KeySchedule.ActiveProducerRoute
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Gate = Atlas.KeySchedule.ActivePairGate
module Pos = Atlas.KeySchedule.ActivePairPositions
module Input = Atlas.KeySchedule.ActivePairReceiptInput
module Mac = Atlas.KeySchedule.ActiveFinished
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

private let rec first_stays (client:N.sid) (older later:list (C.tick E.local)) (raw:C.cut E.local{C.first client older == Some raw}) :
  Lemma (C.first client (L.append later older) == Some raw) (decreases later) =
  match later with | [] -> () | _::rest -> first_stays client older rest raw

let receipt (client:N.sid) (i j:nat{i < j}) (hash:Hash.hash) (st out:T.state E.local)
  (raw:C.cut E.local{C.first client st.past == Some raw})
  :
  Lemma (requires (let ts = P.trace E.project st.past in i < L.length ts /\ Peer.owner client i ts) /\
    Gate.extends st.past out /\ Hit.hit hash (i,j) out)
    (ensures (let r = P.cut E.project raw in Pos.guard r client i j /\ Hit.fresh_cut hash r)) =
  let Some (_,sid) = Guess.first_bad out.past in let Some r = C.first sid out.past in
  P.first E.project sid out.past;
  assert (Pos.guard (P.cut E.project r) sid i j);
  eliminate exists later. out.past == L.append later st.past with (
    LP.map_append (P.tick E.project) later st.past;
    Peer.report_client client i j (P.trace E.project st.past) (P.trace E.project later) (P.cut E.project r) sid;
    first_stays client st.past later raw)

private let unseen (client:N.sid) (i j:nat) (hash:Hash.hash) (raw:C.cut E.local)
  (h:H.handle) (seen:list Mac.word) (msg:Hash.input) :
  Lemma (requires (let r = P.cut E.project raw in Hit.fresh_cut hash r /\ Pos.guard r client i j /\
    Addr.report_address r == Some h /\ Hist.covered h raw.prior seen /\ Input.recorded raw.after.conn msg))
    (ensures not (L.mem (hash msg) seen)) =
  let First.Finished t tag = First.at_cut hash (P.cut E.project raw) in
  Input.report (P.cut E.project raw) hash t msg tag

private let rec charge (#s:Type0) (d:D.dist s) (hit:s -> GTot bool) (seen:bool) :
  Lemma (requires D.supported d (fun out -> seen ==> not (hit out)))
    (ensures G.probability d hit <=. (if seen then 0.0R else 1.0R)) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> charge l hit seen; charge r hit seen
  | D.Abort | D.Return _ -> ()

let future (client:N.sid) (i j:nat{i < j}) (hash:Hash.hash) (st:T.state E.local)
  (raw:C.cut E.local{C.first client st.past == Some raw})
  (h:H.handle) (seen:list Mac.word) (msg:Hash.input) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) :
  Lemma (requires (let ts = P.trace E.project st.past in i < L.length ts /\ Peer.owner client i ts) /\
    (let r = P.cut E.project raw in Pos.guard r client i j ==> Addr.report_address r == Some h /\
      Hist.covered h raw.prior seen /\ Input.recorded raw.after.conn msg))
    (ensures G.probability (T.run b k a remaining st) (Hit.hit hash (i,j)) <=.
      (if L.mem (hash msg) seen then 0.0R else 1.0R)) =
  let law = T.run b k a remaining st in
  Gate.suffix b k a remaining st;
  let one (out:T.state E.local) : Lemma (Gate.extends st.past out ==> (L.mem (hash msg) seen ==> not (Hit.hit hash (i,j) out))) =
    if Gate.extends st.past out /\ Hit.hit hash (i,j) out then (
      receipt client i j hash st out raw; unseen client i j hash raw h seen msg) in
  FStar.Classical.forall_intro one;
  D.supported_mono law (Gate.extends st.past) (fun out -> L.mem (hash msg) seen ==> not (Hit.hit hash (i,j) out));
  charge law (Hit.hit hash (i,j)) (L.mem (hash msg) seen)

module Wait = Atlas.KeySchedule.ActivePairAwaitReport
module B = TLS13.Bytes

let driven (client server:N.sid) (i j:nat{i < j}) (hash:Hash.hash) (h:H.handle)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat) (st:T.state E.local{Wait.waiting client i j st})
  (cell:N.cell E.local{st.world.at client == Some cell /\ cell.live /\ cell.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Client (min offered (B.length cell.pending)) cap{q.milestones <> []})
  (seen:list Mac.word{Hist.covered h st.past seen}) (msg:Hash.input{Input.recorded q.local'.conn msg}) :
  Lemma (requires Peer.issued server j h (P.trace E.project st.past))
    (ensures (let n = min offered (B.length cell.pending) in
      let post = T.driven k st client cell n cap (min b.per_drive st.world.work_left) (N.Drive client offered cap) q in
      G.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) <=.
        (if L.mem (hash msg) seen then 0.0R else 1.0R))) =
  let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
  let post = T.driven k st client cell n cap work (N.Drive client offered cap) q in
  let tick = C.Ran client cell (B.take n cell.pending) cap work q in
  Gate.fixed [P.tick E.project tick] (P.trace E.project st.past) i;
  P.first E.project client st.past;
  match C.first client st.past with
  | Some old ->
    Pos.within j (P.cut E.project old).prior;
    future client i j hash post old h seen msg b k a remaining
  | None ->
    (match q.milestones with | N.VerifiedOutsideProfile _::_ | N.VerifiedServerFinished _::_ -> ());
    assert (Some? (C.accepts q.milestones));
    let keys,obs = Some?.v (C.accepts q.milestones) in
    let raw:C.cut E.local = {prior=st.past;intended=cell.intended;after=q.local';keys;observed=obs} in
    assert (C.here client tick st.past == Some raw);
    assert (post.past == tick::st.past);
    assert (C.first client post.past == Some raw);
    future client i j hash post raw h seen msg b k a remaining

module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module Clock = Atlas.KeySchedule.ActiveClientClock
module Router = Atlas.KeySchedule.ActiveFinishedRouter
module Turn = Atlas.KeySchedule.ActiveTargetInteraction
module CI = Atlas.KeySchedule.ClientInput
module Frag = Atlas.KeySchedule.ActiveFragment
module Drain = Atlas.KeySchedule.ActivePairControllerDrain
module Traffic = Atlas.KeySchedule.ActiveTrafficFinished
module Read = Atlas.KeySchedule.ActivePairControllerRead
module W = Atlas.KeySchedule.ActiveWaitingFinished
module I = Atlas.KeySchedule.ActiveClientIngress
module FIFO = Atlas.KeySchedule.ActiveReadSchedule
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Enc = Atlas.KeySchedule.Encoding
module SZ = FStar.SizeT

let read (#h:H.handle) (#s:Type0) (client server:N.sid) (i j:nat{i < j})
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat)
  (st:T.state E.local{Wait.waiting client i j st /\ Peer.issued server j h (P.trace E.project st.past)})
  (c:N.cell E.local{st.world.at client == Some c /\ c.side == N.Client /\ c.live /\ E.reads c.local /\
    c.local.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    c.local.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (ticks:pos{c.local.pc == E.Client (Clock.Read ticks)}) (offer:nat) (cap:nat{cap <= st.world.output_left})
  (history:TLS13.Crypto.RandomTrace.trace) (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes)
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (msg:Hash.input{msg == c.local.conn.cs_model.model_handshake.hs_transcript})
  (p:Frag.parser{Frag.parses 16640 p}) (go:W.reply -> Router.program h) (handler:Router.handler h s)
  (store:s) (seen:list Mac.word{Hist.covered h st.past seen}) :
  Lemma (requires (let input = B.take (min offer (B.length c.pending)) c.pending in
    (E.read c.local history input cap width fuel net app).milestones <> []))
    (ensures (let x = c.local in let n = min offer (B.length c.pending) in let input = B.take n c.pending in
      let q = E.read x history input cap width fuel net app in
      let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offer cap) q in
      let cs = x.conn in let rd = cs.cs_model.model_record.record_read in let hs = cs.cs_model.model_handshake in
      cs.cs_model.model_control == W.waiting /\ Some? hs.hs_keys.ks_server_handshake_traffic /\
      (let keys = Traffic.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
       let r = FIFO.receive input x.physical x.ahead I.capacity ticks width in
       let op = Read.scheduled #h (CI.structural cs) msg rd.seq (Frag.project cs.cs_model) p (S.open_record rd.alg rd.seq I.capacity)
         r.left (Enc.from_bytes r.buffered) in
       G.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) <=.
         Router.run (Turn.advance hash (keys Traffic.RecordKey) (keys Traffic.RecordIV) op go) handler store (mac (keys Traffic.Finished)) seen))) =
  let x = c.local in let n = min offer (B.length c.pending) in let input = B.take n c.pending in
  let q = E.read x history input cap width fuel net app in
  Atlas.KeySchedule.ActivePairNativeReadScore.receipt x ticks history input cap width fuel net app hash mac msg p go handler store seen;
  driven client server i j hash h b k a remaining st c offer cap q seen msg;
  if L.mem (hash msg) seen then (
    let cs = x.conn in let rd = cs.cs_model.model_record.record_read in
    let keys = Traffic.native rd.alg (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
    let r = FIFO.receive input x.physical x.ahead I.capacity ticks width in
    let op = Read.scheduled #h (CI.structural cs) msg rd.seq (Frag.project cs.cs_model) p (S.open_record rd.alg rd.seq I.capacity)
      r.left (Enc.from_bytes r.buffered) in
    Router.range (Turn.advance hash (keys Traffic.RecordKey) (keys Traffic.RecordIV) op go) handler store (mac (keys Traffic.Finished)) seen)

let drain (#h:H.handle) (#alg:Cr.aead_alg) (#s:Type0) (client server:N.sid) (i j:nat{i < j})
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat)
  (st:T.state E.local{Wait.waiting client i j st /\ Peer.issued server j h (P.trace E.project st.past)})
  (c:N.cell E.local{st.world.at client == Some c /\ c.side == N.Client /\ c.live /\ E.synchronized c.local /\
    TLS13.Spec.StateMachine.Reachability.connection_state_consistent c.local.conn /\
    Some? c.local.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic})
  (ticks:pos{c.local.pc == E.Client (Clock.Drain ticks)}) (offer:nat) (cap:nat{cap <= st.world.output_left})
  (history:TLS13.Crypto.RandomTrace.trace)
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (msg:Hash.input{msg == c.local.conn.cs_model.model_handshake.hs_transcript})
  (p:Frag.parser{Frag.parses 16640 p}) (go:Frag.attempt -> Router.program h) (handler:Router.handler h s)
  (store:s) (seen:list Mac.word{Hist.covered h st.past seen}) (key:Cr.aead_key alg) (iv:Cr.aead_nonce) :
  Lemma (requires (E.client_drain c.local history (min offer (B.length c.pending)) cap).milestones <> [])
    (ensures (let x = c.local in let cs = x.conn in let n = min offer (B.length c.pending) in
      let q = E.client_drain x history n cap in
      let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offer cap) q in
      let fin = TLS13.Keys.finished_key (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
      let op = Drain.turn #h #alg msg (CI.structural cs) cs.cs_model.model_record.record_read.seq (Frag.project cs.cs_model) p in
      G.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) <=.
        Router.run (Turn.advance hash key iv op go) handler store (mac fin) seen)) =
  let x = c.local in let cs = x.conn in let n = min offer (B.length c.pending) in
  let q = E.client_drain x history n cap in
  Atlas.KeySchedule.ActiveClientSession.first_journal cs (P.quantum E.project q);
  Input.drain cs;
  driven client server i j hash h b k a remaining st c offer cap q seen msg;
  if L.mem (hash msg) seen then (
    let fin = TLS13.Keys.finished_key (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
    let op = Drain.turn #h #alg msg (CI.structural cs) cs.cs_model.model_record.record_read.seq (Frag.project cs.cs_model) p in
    Router.range (Turn.advance hash key iv op go) handler store (mac fin) seen)
  else Drain.accepted x ticks history n cap hash mac p msg go handler store seen key iv

module DR = Atlas.KeySchedule.ActivePairDrainResume
module A = Atlas.KeySchedule.ActiveReceiveCheck
module DS = Atlas.KeySchedule.ActivePairDrainState
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Inter = Atlas.KeySchedule.ActivePairInterleaving
module J = Atlas.KeySchedule.ActivePairJournalCut
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Schedule = Atlas.KeySchedule.ActivePairControllerInterleave
module Later = Atlas.KeySchedule.ActivePairLaterDrive

let drain_round (#h:H.handle) (#alg:Cr.aead_alg) (#state #db:Type0)
  (client server:N.sid{client <> server}) (blank:E.local) (i j:nat{i < j})
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat)
  (st:T.state E.local{Wait.waiting client i j st /\ Peer.issued server j h (P.trace E.project st.past)})
  (u:N.world E.local{Inter.agrees (Pair.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at client == Some c /\ c.side == N.Client /\ c.live /\ E.synchronized c.local /\
    TLS13.Spec.StateMachine.Reachability.connection_state_consistent c.local.conn /\
    Some? c.local.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic})
  (ticks:pos{c.local.pc == E.Client (Clock.Drain ticks)}) (offer:nat) (cap:nat{cap <= st.world.output_left})
  (history:TLS13.Crypto.RandomTrace.trace)
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (msg:Hash.input{msg == c.local.conn.cs_model.model_handshake.hs_transcript})
  (p:Frag.parser{Frag.parses 16640 p}) (resume:Frag.attempt -> Inter.boundary E.local -> state)
  (go:state -> Router.program h) (handler:Router.handler h db)
  (store:db) (seen:list Mac.word{Hist.covered h st.past seen}) (key:Cr.aead_key alg) (iv:Cr.aead_nonce) :
  Lemma (requires (let x = c.local in let cs = x.conn in let n = min offer (B.length c.pending) in
    let q = E.client_drain x history n cap in let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offer cap) q in
    let fin = TLS13.Keys.finished_key (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
    let v = A.eval (A.pending p cs) (A.verified mac fin (hash msg)) in
    q.milestones == [] /\ q.outcome == N.Running ==>
      Later.smaller_drives client server i j h seen b k a hash remaining post
        (Schedule.score client server blank (Schedule.clean (resume v)) go handler store (mac fin) seen)))
    (ensures (Some? (u.at client) /\ (let x = c.local in let cs = x.conn in let n = min offer (B.length c.pending) in
      let q = E.client_drain x history n cap in let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offer cap) q in
      let fin = TLS13.Keys.finished_key (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
      let m = CI.structural cs in let buf = Frag.project cs.cs_model in
      let wait = DR.next #state #h #alg client server blank b k a remaining u (Some?.v (u.at client)) offer cap (ticks-1) m buf resume in
      let op = Drain.turn #h #alg msg m cs.cs_model.model_record.record_read.seq buf p in
      G.probability (T.run b k a remaining post) (Hit.hit hash (i,j)) <=.
        Router.run (Turn.advance hash key iv op (DR.follow hash key iv wait go)) handler store (mac fin) seen))) =
  let x = c.local in let cs = x.conn in let n = min offer (B.length c.pending) in let q = E.client_drain x history n cap in
  let post = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offer cap) q in
  DR.exact client server blank b k a remaining st u c ticks offer cap history p hash mac msg key iv resume go handler store seen;
  let fin = TLS13.Keys.finished_key (Some?.v cs.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let m = CI.structural cs in let buf = Frag.project cs.cs_model in
  let wait = DR.next #state #h #alg client server blank b k a remaining u (Some?.v (u.at client)) offer cap (ticks-1) m buf resume in
  let follow = DR.follow hash key iv wait go in
  if q.milestones <> [] then drain client server i j b k a remaining st c ticks offer cap history hash mac msg p follow handler store seen key iv
  else (
    P.logs E.project st.past; Pos.within j (P.trace E.project st.past);
    Wait.silent_client client i j b k a hash remaining st c offer cap q;
    let d = A.pending p cs in let test = A.verified mac fin (hash msg) in let v = A.eval d test in
    if DS.wins d test (hash msg) seen then (
      D.supported_all (T.run b k a remaining post) (fun out -> false ==> not (Hit.hit hash (i,j) out));
      charge (T.run b k a remaining post) (Hit.hit hash (i,j)) false)
    else if q.outcome <> N.Running then (
      let op = Drain.turn #h #alg msg m cs.cs_model.model_record.record_read.seq buf p in
      Router.range (Turn.advance hash key iv op follow) handler store (mac fin) seen)
    else (
      let cont = Schedule.clean (resume v) in let value = Schedule.score client server blank cont go handler store (mac fin) seen in
      let nonneg (w:N.world E.local) : Lemma (0.0R <=. value (Inter.Ended w)) =
        Router.range (go (Schedule.red client server blank cont (Inter.Ended w))) handler store (mac fin) seen in
      FStar.Classical.forall_intro nonneg;
      Later.carry server j h seen st.past (C.Ran client c (B.take n c.pending) cap (min b.per_drive st.world.work_left) q);
      Later.recursive client server i j h seen b k a hash remaining post value;
      Wait.drives client (Pair.pair client server) i j hash b k a remaining post value))
