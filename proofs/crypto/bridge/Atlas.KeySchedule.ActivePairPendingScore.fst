module Atlas.KeySchedule.ActivePairPendingScore

#set-options "--z3rlimit_factor 4"

module Online = Atlas.KeySchedule.ActivePairOnlineFlight
module Checked = Atlas.KeySchedule.ActivePairCheckedMachine
module Core = Atlas.KeySchedule.ActivePairControllerFinished
module Prefix = Atlas.KeySchedule.ActivePairOfferWait
module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Turns = Atlas.KeySchedule.ActivePairSetupTurns
module H = Atlas.KeySchedule.ActiveCollisionReport
module R = Atlas.KeySchedule.ActiveFinishedRouter
module T = Atlas.KeySchedule.ActiveTargetInteraction
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Ser = Atlas.KeySchedule.HelloSerializer
module Rd = Atlas.KeySchedule.ActiveClientRecord
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module Nodes = Atlas.KeySchedule.NoPSKExecution
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module Ans = Atlas.KeySchedule.ActivePairIdealReads
module Tools = Atlas.KeySchedule.ActivePairFlightTools
module D = SSProve.Distribution
module Mac = Atlas.KeySchedule.ActiveFinished
module Score = Atlas.KeySchedule.ActivePairTurnScore
module Mid = Atlas.KeySchedule.ActivePairOnlineEntryScore
module Draw = Atlas.KeySchedule.ActivePairControllerInterleave
open FStar.Real

type pending = pc:Setup.cursor{Setup.Offer? pc \/ Setup.Keys? pc}

let server_turn (#alg:C.aead_alg) (client server:N.sid{client <> server}) (blank:E.local)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (prior:Prefix.local) (tools:Tools.handlers alg)
  (other:(r:Nodes.nodes -> Ans.answer -> J.boundary E.local -> T.turn (Sc.server r) alg (M.state E.local client)))
  (v:Core.flight (Checked.state E.local client) alg{v.choose ==
    Checked.checked client server blank b k a width tools.parser tools.checks tools.opener tools.writer other})
  (pre:pending) (out:Hello.receipt) (r:Nodes.nodes) (kc:Ans.answer)
  (z:J.boundary E.local{not (Setup.selected client z.cut)})
  (hash:H.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (go:Online.state client -> R.program (Sc.server r)) :
  Lemma (let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
    let plain = M.choose client server blank b k a width tools.parser tools.checks tools.opener tools.writer (other r kc) in
    T.advance hash key iv (w.choose out r (Online.pending pre (Checked.retain kc (M.Boundary z)))) go ==
    T.advance hash key iv (plain (M.Boundary z)) (fun m -> go (Online.pending pre (Checked.retain kc m)))) =
  let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
  let plain = M.choose client server blank b k a width tools.parser tools.checks tools.opener tools.writer (other r kc) in
  [@@FStar.Attributes.inline_let_vc] let keep = Checked.retain #E.local #client kc in
  [@@FStar.Attributes.inline_let_vc] let lift = Online.pending #client pre in
  let m = M.Boundary #E.local #client z in let op = plain m in
  let forward (pc:pending) : Lemma ((Online.wrap client server blank b k a network ser clear cfg width prior v).choose out r
    (Some pc,(kc,M.Boundary z)) == Map.map_turn (Online.pending pc) (v.choose out r (kc,M.Boundary z))) =
    match pc,out.issued with | Setup.Offer _,_ | Setup.Keys _ _ _ _,_ -> () in
  forward pre;
  assert (Checked.checked client server blank b k a width tools.parser tools.checks tools.opener tools.writer other out r (kc,M.Boundary z) ==
    Map.map_turn (Checked.retain kc) (M.choose client server blank b k a width tools.parser tools.checks tools.opener tools.writer (other r kc)
      (M.Boundary z))) by (FStar.Tactics.trefl ());
  let inner = Map.map_turn keep op in
  assert (w.choose out r (lift (keep m)) == Map.map_turn lift inner);
  Map.mapped hash key iv lift inner go;
  Map.mapped hash key iv keep op (fun s -> go (lift s))

let writer (#db:Type0) (#alg:C.aead_alg) (client server:N.sid{client <> server}) (blank:E.local)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (prior:Prefix.local) (tools:Tools.handlers alg)
  (other:(r:Nodes.nodes -> Ans.answer -> J.boundary E.local -> T.turn (Sc.server r) alg (M.state E.local client)))
  (v:Core.flight (Checked.state E.local client) alg{v.choose ==
    Checked.checked client server blank b k a width tools.parser tools.checks tools.opener tools.writer other})
  (pre:pending) (out:Hello.receipt) (r:Nodes.nodes) (kc:Ans.answer)
  (z:J.boundary E.local{not (Setup.selected client z.cut)})
  (turn:T.turn (Sc.server r) alg (D.dist (J.boundary E.local)))
  (hash:H.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (pad:nat) (turns:nat{pad+2 <= turns})
  (step:R.handler (Sc.server r) db) (mac:Mac.mac) (fin:Mac.word) (st:db) (seen:list Mac.word) :
  Lemma (requires M.choose client server blank b k a width tools.parser tools.checks tools.opener tools.writer (other r kc)
    (M.Boundary z) == Map.map_turn M.writing (Map.map_turn Map.Between turn))
    (ensures (let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
      let go = T.run (w.choose out r) hash key iv pad in
      let next d = Draw.bind_draw (D.map (M.Boundary #E.local #client) d) (fun m -> go (Online.pending pre (Checked.retain kc m))) in
      R.run (T.advance hash key iv turn next) step st (mac fin) seen <=.
      R.run (T.run (w.choose out r) hash key iv turns (Online.pending pre (Checked.retain kc (M.Boundary z)))) step st (mac fin) seen)) =
  [@@FStar.Attributes.inline_let_vc] let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
  [@@FStar.Attributes.inline_let_vc] let choose = w.choose out r in
  [@@FStar.Attributes.inline_let_vc] let go = T.run choose hash key iv pad in
  [@@FStar.Attributes.inline_let_vc] let large = T.run choose hash key iv (pad+1) in
  [@@FStar.Attributes.inline_let_vc] let lift m = Online.pending pre (Checked.retain kc m) in
  [@@FStar.Attributes.inline_let_vc] let next d = Draw.bind_draw (D.map (M.Boundary #E.local #client) d) (fun m -> go (lift m)) in
  let one (d:D.dist (J.boundary E.local)) (st':db) hist :
    Lemma (R.run (next d) step st' (mac fin) hist <=. R.run (large (lift (M.writing (Map.Between d)))) step st' (mac fin) hist) =
    Mid.between client server blank b k a network ser clear cfg width prior tools other v pre out r kc d hash key iv go step st' (mac fin) hist;
    Draw.sampled (D.map (M.Boundary #E.local #client) d) (fun m -> go (lift m)) step st' (mac fin) hist;
    D.expect_map_as d (M.Boundary #E.local #client) (fun m -> R.run (go (lift m)) step st' (mac fin) hist)
      (Mid.value #client #db #r pre kc go step st' (mac fin) hist);
    assert (T.run choose hash key iv (pad+1) (lift (M.Between d)) ==
      T.advance hash key iv (choose (lift (M.Between d))) go) by (
        FStar.Tactics.norm [delta_once [`%T.run]; iota; zeta]; FStar.Tactics.smt ()) in
  FStar.Classical.forall_intro_3 one;
  Score.advance hash key iv turn next (fun d -> large (lift (M.writing (Map.Between d)))) step mac fin st seen;
  Map.mapped hash key iv Map.Between turn (fun m -> large (lift (M.writing m)));
  Map.mapped hash key iv M.writing (Map.map_turn Map.Between turn) (fun m -> large (lift m));
  server_turn client server blank b k a network ser clear cfg width prior tools other v pre out r kc z hash key iv large;
  assert (R.run (T.advance hash key iv turn next) step st (mac fin) seen <=.
    R.run (T.advance hash key iv (choose (lift (M.Boundary z))) large) step st (mac fin) seen);
  assert (T.run choose hash key iv (pad+2) (lift (M.Boundary z)) ==
    T.advance hash key iv (choose (lift (M.Boundary z))) large) by (
      FStar.Tactics.norm [delta_once [`%T.run]; iota; zeta]; FStar.Tactics.smt ());
  Score.monotone choose hash key iv (pad+2) turns step mac fin (lift (M.Boundary z)) st seen

module U = Atlas.KeySchedule.ActivePairOfferCoupling
module WT = Atlas.KeySchedule.ActivePairWriterTurns

let execution (#db:Type0) (#alg:C.aead_alg) (client server:N.sid{client <> server}) (blank:E.local)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (prior:Prefix.local) (tools:Tools.handlers alg)
  (other:(r:Nodes.nodes -> Ans.answer -> J.boundary E.local -> T.turn (Sc.server r) alg (M.state E.local client)))
  (v:Core.flight (Checked.state E.local client) alg{v.choose ==
    Checked.checked client server blank b k a width tools.parser tools.checks tools.opener tools.writer other})
  (pre:pending) (out:Hello.receipt) (r:Nodes.nodes) (kc:Ans.answer)
  (z:J.boundary E.local{not (Setup.selected client z.cut)})
  (hash:H.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (pad:nat) (turns:nat{pad+2 <= turns})
  (step:R.handler (Sc.server r) db) (mac:Mac.mac) (fin:Mac.word) (st:db) (seen:list Mac.word) :
  e:WT.execution E.local db client (Sc.server r) alg
    (M.choose client server blank b k a width tools.parser tools.checks tools.opener tools.writer (other r kc))
    z hash key iv step mac fin st seen{
      let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
      e.go == (fun m -> T.run (w.choose out r) hash key iv pad (Online.pending pre (Checked.retain kc m))) /\
      e.root == T.run (w.choose out r) hash key iv turns (Online.pending pre (Checked.retain kc (M.Boundary z)))} =
  [@@FStar.Attributes.inline_let_vc] let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
  {WT.go=(fun m -> T.run (w.choose out r) hash key iv pad (Online.pending pre (Checked.retain kc m)));
   root=T.run (w.choose out r) hash key iv turns (Online.pending pre (Checked.retain kc (M.Boundary z)));
   writer=(fun turn () -> writer client server blank b k a network ser clear cfg width prior tools other v pre out r kc z
     turn hash key iv pad turns step mac fin st seen)}

let single (#db:Type0) (#alg:C.aead_alg) (client server:N.sid{client <> server}) (blank:E.local)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (prior:Prefix.local) (tools:Tools.handlers alg)
  (other:(r:Nodes.nodes -> Ans.answer -> J.boundary E.local -> T.turn (Sc.server r) alg (M.state E.local client)))
  (v:Core.flight (Checked.state E.local client) alg{v.choose ==
    Checked.checked client server blank b k a width tools.parser tools.checks tools.opener tools.writer other})
  (pre:pending) (out:Hello.receipt) (r:Nodes.nodes) (kc:Ans.answer)
  (z:J.boundary E.local{not (Setup.selected client z.cut)})
  (hash:H.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (pad:nat) (turns:nat{pad+1 <= turns})
  (step:R.handler (Sc.server r) db) (mac:Mac.mac) (fin:Mac.word) (st:db) (seen:list Mac.word) :
  e:WT.single E.local db client (Sc.server r) alg
    (M.choose client server blank b k a width tools.parser tools.checks tools.opener tools.writer (other r kc))
    z hash key iv step mac fin st seen{
      let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
      e.next == (fun m -> T.run (w.choose out r) hash key iv pad (Online.pending pre (Checked.retain kc m))) /\
      e.start == T.run (w.choose out r) hash key iv turns (Online.pending pre (Checked.retain kc (M.Boundary z)))} =
  [@@FStar.Attributes.inline_let_vc] let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
  [@@FStar.Attributes.inline_let_vc] let choose = w.choose out r in
  [@@FStar.Attributes.inline_let_vc] let go = T.run choose hash key iv pad in
  [@@FStar.Attributes.inline_let_vc] let here = Online.pending pre (Checked.retain kc (M.Boundary z)) in
  {WT.next=(fun m -> go (Online.pending pre (Checked.retain kc m))); start=T.run choose hash key iv turns here;
   advance=(fun () ->
     server_turn client server blank b k a network ser clear cfg width prior tools other v pre out r kc z hash key iv go;
     assert (T.run choose hash key iv (pad+1) here == T.advance hash key iv (choose here) go) by (
       FStar.Tactics.norm [delta_once [`%T.run]; iota; zeta]; FStar.Tactics.smt ());
     Score.monotone choose hash key iv (pad+1) turns step mac fin here st seen)}

module K = Atlas.KeySchedule.ActivePairSetupInstall
module Round = Atlas.KeySchedule.ActivePairSetupRound
module Chron = Atlas.KeySchedule.ActiveChronology
module Await = Atlas.KeySchedule.ActivePairAwaitReport
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Hist = Atlas.KeySchedule.ActivePairControllerHistory
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Wait = Atlas.KeySchedule.ActivePairServerTailSchedule
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module I = Atlas.KeySchedule.ActivePairInterleaving
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module G = Atlas.KeySchedule.ActiveGhostScore
module B = TLS13.Bytes
module SZ = FStar.SizeT
module Journal = Atlas.KeySchedule.ActivePairJournalCut
module JS = Atlas.KeySchedule.ActivePairJournalScore

let deterministic (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (win:Chron.state s -> GTot bool)
  (st:Chron.state s{st.world.work_left > 0}) (id:N.sid) (o:nat) (cap:nat{cap <= st.world.output_left}) (rem:nat)
  (c:N.cell s{st.world.at id == Some c /\ c.live})
  (q:N.quantum s c.side (min o (B.length c.pending)) cap) :
  Lemma (requires k.drive c.side c.local st.world.rng (B.take (min o (B.length c.pending)) c.pending) cap
      (min b.per_drive st.world.work_left) == D.Return q)
    (ensures (let n = min o (B.length c.pending) in let work = min b.per_drive st.world.work_left in
      let post = Chron.driven k st id c n cap work (N.Drive id o cap) q in
      JS.continued b k a win (Journal.DriveAt st id o cap rem) == G.probability (Chron.run b k a rem post) win)) =
  let n = min o (B.length c.pending) in let work = min b.per_drive st.world.work_left in let act = N.Drive id o cap in
  let post = Chron.driven k st id c n cap work act q in
  Chron.driven_step b k st id o cap c;
  assert (Chron.step b k st act == D.Return post);
  assert (Journal.resume b k a (Journal.DriveAt st id o cap rem) == Chron.run b k a rem post)

let keys (#db:Type0) (#alg:C.aead_alg) (client server:N.sid) (blank:E.local)
  (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (p:U.profile) (prior:Prefix.local)
  (v:Core.flight (Checked.state E.local client) alg) (out:Hello.receipt{Some? out.issued})
  (r:Nodes.nodes) (kc:Ans.answer) (raw:B.bytes{raw == snd (Some?.v out.issued)})
  (phase:Setup.phase) (ticks:pos) (physical:B.bytes) (ahead:Atlas.KeySchedule.ActivePairReaderState.pending)
  (i j:nat{i < j}) (st:Chron.state E.local{st.world.work_left > 0 /\ Await.waiting client i j st /\ j < FStar.List.Tot.length st.past /\
    Peer.issued server j (Sc.server r) (Proj.trace E.project st.past)})
  (u:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase st.world) u /\ u.work_left > 0})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (o:nat) (cap:nat{cap <= st.world.output_left}) (rem:nat) (z:J.boundary E.local{z.cut == I.DriveAt u client o cap rem})
  (q:N.quantum E.local N.Client (min o (B.length c.pending)) cap{q.draws == [] /\ q.milestones == [] /\
    q.emitted == B.empty /\ q.consumed == 0 /\ q.outcome == snd (Setup.key_next p.cfg raw phase ticks physical ahead) /\
    k.drive N.Client c.local st.world.rng (B.take (min o (B.length c.pending)) c.pending) cap
      (min b.per_drive st.world.work_left) == D.Return q})
  (hash:H.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (step:R.handler (Sc.server r) db) (mac:Mac.mac) (fin:Mac.word) (store:db)
  (seen:list Mac.word{Hist.covered (Sc.server r) st.past seen}) (pad:nat) (turns:nat{pad+1 <= turns}) :
  Lemma (requires (let n = min o (B.length c.pending) in let work = min b.per_drive st.world.work_left in
    let post = Chron.driven k st client c n cap work (N.Drive client o cap) q in
    let next = fst (Setup.key_next p.cfg raw phase ticks physical ahead) in
    let w = Online.wrap client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior v in
    let go = T.run (w.choose out r) hash key iv pad in
    q.outcome == N.Running ==> Later.smaller_drives client server i j (Sc.server r) seen b k a hash rem post
      (Wait.score client server blank (Round.value z kc go step store (mac fin) seen next))))
    (ensures (let w = Online.wrap client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior v in
      JS.continued b k a (Hit.hit hash (i,j)) (Journal.DriveAt st client o cap rem) <=.
        R.run (T.run (w.choose out r) hash key iv turns (Online.pending (Setup.Keys phase ticks physical ahead)
          (Checked.retain kc (M.Boundary z)))) step store (mac fin) seen)) =
  [@@FStar.Attributes.inline_let_vc] let w = Online.wrap client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior v in
  [@@FStar.Attributes.inline_let_vc] let go = T.run (w.choose out r) hash key iv pad in
  [@@FStar.Attributes.inline_let_vc] let pc = Setup.Keys phase ticks physical ahead in
  let n = min o (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let post = Chron.driven k st client c n cap work (N.Drive client o cap) q in
  deterministic b k a (Hit.hit hash (i,j)) st client o cap rem c q;
  let next = fst (Setup.key_next p.cfg raw phase ticks physical ahead) in
  (if q.outcome = N.Running then (
    Later.carry server j (Sc.server r) seen st.past (Atlas.KeySchedule.ActiveCut.Ran client c (B.take n c.pending) cap work q);
    Later.recursive client server i j (Sc.server r) seen b k a hash rem post
      (Wait.score client server blank (Round.value z kc go step store (mac fin) seen next))));
  Round.silent client server blank i j b k a p raw phase ticks physical ahead st u c o cap rem z kc q
    hash key iv go step store (mac fin) seen;
  [@@FStar.Attributes.inline_let_vc] let here = Online.pending pc (Checked.retain kc (M.Boundary z)) in
  [@@FStar.Attributes.inline_let_vc] let schedule = Setup.schedule client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width in
  assert (Setup.selected client z.cut);
  let Some pair = out.issued in
  assert (w.choose out r here == Turns.scheduled z kc (schedule raw pc z.cut)) by (
    FStar.Tactics.norm [delta_only [`%Online.wrap;`%Online.online_choose;`%Online.pending;`%Checked.retain;`%Turns.choose]; iota; zeta];
    FStar.Tactics.grewrite (quote out.issued) (quote (Some pair));
    FStar.Tactics.grewrite (quote (Setup.selected client z.cut)) (`true);
    FStar.Tactics.smt ());
  assert (T.run (w.choose out r) hash key iv (pad+1) here == T.advance hash key iv (w.choose out r here) go) by
    (FStar.Tactics.norm [delta_once [`%T.run]; iota; zeta]; FStar.Tactics.smt ());
  Score.monotone (w.choose out r) hash key iv (pad+1) turns step mac fin here store seen

module Offer = Atlas.KeySchedule.ActivePairSetupOffer
module OS = Atlas.KeySchedule.ActivePairOfferSteps
module Cursor = Atlas.KeySchedule.ActivePairOfferCursor
module Client = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock

module Domain = Atlas.KeySchedule.ActivePairContinuationDomain

let offer (#db:Type0) (#alg:C.aead_alg) (client server:N.sid) (blank:E.local)
  (b:N.limits) (p:U.profile) (k:N.kernel E.local{U.dispatch p k /\ Domain.admissible k}) (a:N.strategy) (prior:Prefix.local)
  (v:Core.flight (Checked.state E.local client) alg) (out:Hello.receipt{Some? out.issued})
  (r:Nodes.nodes) (kc:Ans.answer) (raw:B.bytes{raw == snd (Some?.v out.issued)})
  (i j:nat{i < j}) (ci sj:nat{Sc.server r == Atlas.KeySchedule.ActiveFinishedInstall.address ci sj
    (Atlas.KeySchedule.Encoding.from_bytes raw)})
  (st:Chron.state E.local{Await.waiting client i j st /\ j < FStar.List.Tot.length st.past /\
    Offer.located client server i j ci sj raw st /\ Domain.ready k st /\ st.world.work_left > 0})
  (u:N.world E.local{I.agrees (Mask.pair client server) (Mon.erase st.world) u})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (phase:Cursor.phase) (ticks:pos) (start:CS.handshake_start{U.aligned p (OS.live phase ticks start c.local) c.local})
  (o:nat) (cap:nat{cap <= st.world.output_left}) (rem:nat) (z:J.boundary E.local{z.cut == I.DriveAt u client o cap rem})
  (hash:H.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (step:R.handler (Sc.server r) db)
  (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word{Hist.covered (Sc.server r) st.past seen})
  (pad:nat) (turns:nat{pad+1 <= turns}) :
  Lemma (requires (let n = min o (B.length c.pending) in
    let q = OS.native p.cfg p.ser p.network phase ticks start c.local p.parser p.clear [] (B.take n c.pending) cap p.width p.other p.net p.app in
    let post = Chron.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client o cap) q in
    let w = Online.wrap client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior v in
    let test = Round.value z kc (T.run (w.choose out r) hash key iv pad) step store (mac fin) seen in
    match Setup.schedule client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width raw
      (Setup.Offer (OS.live phase ticks start c.local)) z.cut with
    | None -> True | Some (pc,_) -> q.outcome == N.Running ==>
      Later.smaller_drives client server i j (Sc.server r) seen b k a hash rem post (Wait.score client server blank (test pc))))
    (ensures (let w = Online.wrap client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior v in
      let pc = Setup.Offer (OS.live phase ticks start c.local) in
      JS.continued b k a (Hit.hit hash (i,j)) (Journal.DriveAt st client o cap rem) <=.
        R.run (T.run (w.choose out r) hash key iv turns (Online.pending pc (Checked.retain kc (M.Boundary z))))
          step store (mac fin) seen)) =
  [@@FStar.Attributes.inline_let_vc] let w = Online.wrap client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior v in
  [@@FStar.Attributes.inline_let_vc] let go = T.run (w.choose out r) hash key iv pad in
  [@@FStar.Attributes.inline_let_vc] let pc = Setup.Offer (OS.live phase ticks start c.local) in
  [@@FStar.Attributes.inline_let_vc] let here = Online.pending pc (Checked.retain kc (M.Boundary z)) in
  [@@FStar.Attributes.inline_let_vc] let schedule = Setup.schedule client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width in
  let test = Round.value z kc go step store (mac fin) seen in
  let n = min o (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let q = OS.native p.cfg p.ser p.network phase ticks start c.local p.parser p.clear [] (B.take n c.pending) cap p.width p.other p.net p.app in
  let post = Chron.driven k st client c n cap work (N.Drive client o cap) q in
  Offer.round client server blank i j ci sj raw p b k a hash st u c phase ticks start o cap rem test;
  deterministic b k a (Hit.hit hash (i,j)) st client o cap rem c q;
  Await.silent_client client i j b k a hash rem st c o cap q;
  assert (Setup.selected client z.cut);
  let Some pair = out.issued in
  assert (w.choose out r here == Turns.scheduled z kc (schedule raw pc z.cut)) by (
    FStar.Tactics.norm [delta_only [`%Online.wrap;`%Online.online_choose;`%Online.pending;`%Checked.retain;`%Turns.choose]; iota; zeta];
    FStar.Tactics.grewrite (quote out.issued) (quote (Some pair));
    FStar.Tactics.grewrite (quote (Setup.selected client z.cut)) (`true);
    FStar.Tactics.smt ());
  assert (T.run (w.choose out r) hash key iv (pad+1) here == T.advance hash key iv (w.choose out r here) go) by
    (FStar.Tactics.norm [delta_once [`%T.run]; iota; zeta]; FStar.Tactics.smt ());
  R.range (T.advance hash key iv (w.choose out r here) go) step store (mac fin) seen;
  let charge = G.probability (Chron.run b k a rem post) (Hit.hit hash (i,j)) in
  let target = R.run (T.advance hash key iv (w.choose out r here) go) step store (mac fin) seen in
  let bounded () : Lemma (charge <=. target) = match schedule raw pc z.cut with
   | Some (next,cuts) -> if q.outcome = N.Running then (
     Round.draw z kc next cuts hash key iv go step store (mac fin) seen;
     Later.carry server j (Sc.server r) seen st.past (Atlas.KeySchedule.ActiveCut.Ran client c (B.take n c.pending) cap work q);
     Later.recursive client server i j (Sc.server r) seen b k a hash rem post (Wait.score client server blank (test next));
     introduce forall world. 0.0R <=. Wait.score client server blank (test next) (I.Ended world) with (
       R.range (go (Turns.resume z kc next (Wait.visible client server blank (I.Ended world)))) step store (mac fin) seen);
     Await.drives client (Mask.pair client server) i j hash b k a rem post (Wait.score client server blank (test next));
     assert (target == D.expect cuts (test next));
     assert (D.expect cuts (test next) == G.expect (I.until (Mask.pair client server) b k a rem post.world)
       (Wait.score client server blank (test next)));
     assert (charge <=. target))
     else assert (charge <=. target)
   | None -> assert (charge <=. target) in
  bounded ();
  Score.monotone (w.choose out r) hash key iv (pad+1) turns step mac fin here store seen
