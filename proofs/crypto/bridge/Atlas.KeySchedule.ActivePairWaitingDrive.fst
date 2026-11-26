module Atlas.KeySchedule.ActivePairWaitingDrive

open FStar.Real
module V = Atlas.KeySchedule.ActivePairReaderState
module Reader = Atlas.KeySchedule.ActivePairClientReader
module Turns = Atlas.KeySchedule.ActivePairReaderTurns
module Frame = Atlas.KeySchedule.ActivePairReaderFrame
module RR = Atlas.KeySchedule.ActivePairReadResume
module WT = Atlas.KeySchedule.ActivePairWaitingTurn
module W = Atlas.KeySchedule.ActiveWaitingFinished
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module Local = Atlas.KeySchedule.ActivePairClientChecks
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module Enc = Atlas.KeySchedule.Encoding
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Score = Atlas.KeySchedule.ActivePairTurnScore

noeq type network (s:Type0) (h:H.handle) (alg:C.aead_alg) = {
  client:N.sid; server:N.sid; blank:E.local; b:N.limits; k:N.kernel E.local; a:N.strategy;
  width:nat -> nat; p:G.parser; checks:Local.checks; op:nat -> S.operation alg (option Rd.opened);
  resume:V.result -> I.boundary E.local -> s; f:Frame.frame E.local client;
  r:v:V.reader{v.operation == V.NetworkRead};
  hash:Hash.hash; key:C.aead_key alg; iv:C.aead_nonce; out:s -> R.program h
}

type drive (s:Type0) (h:H.handle) (alg:C.aead_alg) = x:network s h alg{x.r.pre.meta.control == W.waiting}

let fifo (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:network s h alg) = V.fifo x.f.cell x.f.offered x.r x.width
let post (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:drive s h alg) = V.read_result x.f.cell x.f.offered x.r x.width
let wait (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:drive s h alg) =
  RR.next #s #h #alg x.client x.server x.blank x.b x.k x.a x.f.remaining x.f.world x.f.cell x.f.offered x.f.cap
    (fifo x).used x.r.ticks (fun v -> x.resume (post x v))
let run (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:network s h alg) (pc:V.cursor s{not (V.Resume? pc)}) =
  Turns.drive x.client x.server x.blank x.b x.k x.a x.width x.p x.checks x.op x.resume x.f x.r x.hash x.key x.iv x.out pc
let turn (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:network s h alg) (pc:V.cursor s) =
  Reader.bounded #E.local #s #h #alg x.client x.server x.blank x.b x.k x.a x.f.remaining x.f.world x.f.cell
    x.f.offered x.f.cap x.r x.width x.p x.checks (x.op x.r.pre.seq) x.resume (fun _ -> T.Stop) pc
let next (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:network s h alg) (pc:V.cursor s{not (V.Resume? pc)})
  (v:V.bounded_successor x.r pc) = match v with | V.Resume st -> x.out st | _ -> run x v

let unroll (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:network s h alg) (pc:V.cursor s{not (V.Resume? pc)}) :
  Lemma (run x pc == T.advance x.hash x.key x.iv (turn x pc) (next x pc)) =
  assert (run x pc == T.advance x.hash x.key x.iv (turn x pc) (next x pc)) by
    (FStar.Tactics.norm [delta_only [`%run;`%Turns.drive;`%turn;`%next]; iota; zeta]; FStar.Tactics.trefl ())

let commit (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:drive s h alg) (v:RR.result) :
  Lemma (run x (V.CommitRead (post x v)) == T.advance x.hash x.key x.iv (wait x v) (fun st -> x.out st)) =
  Turns.commit x.client x.server x.blank x.b x.k x.a x.width x.p x.checks x.op x.resume x.f x.r (post x v)
    x.hash x.key x.iv x.out;
  assert (V.used x.f.cell x.f.offered x.r x.width == (fifo x).used);
  assert ((post x v).pc == Atlas.KeySchedule.ActivePairReadCommit.clock x.r.ticks v)

let exhausted (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:drive s h alg{(fifo x).left == 0}) :
  Lemma (run x Frame.initial == T.advance x.hash x.key x.iv (wait x None) (fun st -> x.out st)) =
  commit x None; unroll x Frame.initial;
  assert (V.local_post x.r x.checks == None);
  assert (turn x Frame.initial == Reader.move #s #h #alg x.r (post x None));
  assert (T.advance x.hash x.key x.iv (Reader.move #s #h #alg x.r (post x None)) (next x Frame.initial) ==
    run x (V.CommitRead (post x None))) by (FStar.Tactics.norm
      [delta_only [`%T.advance;`%Reader.move;`%next;`%V.completed_at;`%V.completed]; iota; zeta]; FStar.Tactics.trefl ())

let checked (#s #db:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:drive s h alg) (how:Rd.decision)
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) :
  Lemma (let t = V.transcript x.r in let m = x.r.pre.meta in
    let small = RR.follow x.hash x.key x.iv (wait x) (fun st -> x.out st) in
    R.run (WT.follow x.hash x.key x.iv t m x.r.pre.seq x.r.pre.buf x.p small how) step store (mac fin) seen <=.
      R.run (run x (V.CheckTag how)) step store (mac fin) seen) =
  [@@FStar.Attributes.inline_let_vc] let t = V.transcript x.r in
  [@@FStar.Attributes.inline_let_vc] let r = x.r in let m = r.pre.meta in
  let d = W.decide x.p m r.pre.seq (B.length t) r.pre.buf how in
  [@@FStar.Attributes.inline_let_vc] let action = WT.check #h #alg t how d in
  let cursor = V.CheckTag #s how in
  [@@FStar.Attributes.inline_let_vc] let finish (v:Atlas.KeySchedule.ActivePairReadCommit.opened_reply) = V.checked_at #s r how (post x (Some v)) in
  let small = RR.follow x.hash x.key x.iv (wait x) (fun st -> x.out st) in
  let large v = next x cursor (finish v) in
  unroll x cursor;
  assert (turn x cursor == Reader.tag #E.local #s #h #alg x.f.cell x.f.offered r x.width x.p how ());
  assert (V.tag_decision r x.p how == Some d);
  assert (Reader.tag_turn #E.local #s #h #alg x.f.cell x.f.offered x.r x.width how (Some d) ==
    Map.map_turn finish action) by (FStar.Tactics.norm [delta_only [`%Reader.tag_turn;`%post]; iota; zeta]; FStar.Tactics.trefl ());
  assert (turn x cursor == Map.map_turn finish action);
  Map.mapped x.hash x.key x.iv finish action (next x cursor);
  let one v (st:db) (hist:list Mac.word) : Lemma (R.run (small v) step st (mac fin) hist <=.
    R.run (large v) step st (mac fin) hist) =
    commit x (Some v);
    assert (next x (V.CheckTag how) (V.checked_at #s r how (post x (Some v))) == run x (V.CommitRead (post x (Some v)))) by
      (FStar.Tactics.norm [delta_only [`%next;`%V.checked_at;`%V.checked]; iota; zeta]; FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro_3 one;
  Score.advance x.hash x.key x.iv action small large step mac fin store seen

let route (#s #db:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:drive s h alg)
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) :
  Lemma (let r = x.r in let f = fifo x in let t = V.transcript r in
    let code = RR.route x.hash x.key x.iv t r.pre.meta r.pre.seq r.pre.buf x.p f.left (Enc.from_bytes f.buffered)
      (x.op r.pre.seq) (wait x) (fun st -> x.out st) in
    R.run code step store (mac fin) seen <=. R.run (run x Frame.initial) step store (mac fin) seen) =
  if (fifo x).left = 0 then exhausted x else (
    let r = x.r in let t = V.transcript r in let m = r.pre.meta in let seq = r.pre.seq in let buf = r.pre.buf in
    let wire = Enc.from_bytes (fifo x).buffered in let op = x.op seq in
    let action = WT.opened #h #alg m seq (B.length t) buf wire op in
    let small = WT.follow x.hash x.key x.iv t m seq buf x.p (RR.follow x.hash x.key x.iv (wait x) (fun st -> x.out st)) in
    let large (how:Rd.decision) = next x Frame.initial (V.opened_at #s r how) in
    unroll x Frame.initial;
    assert (V.local_post r x.checks == None);
    assert (turn x Frame.initial == Reader.opened #s #h #alg r op wire);
    assert (turn x Frame.initial == Map.map_turn (V.opened_at #s r) action);
    Map.mapped x.hash x.key x.iv (V.opened_at #s r) action (next x Frame.initial);
    let one how (st:db) (hist:list Mac.word) : Lemma (R.run (small how) step st (mac fin) hist <=.
      R.run (large how) step st (mac fin) hist) =
      checked x how step mac fin st hist;
      assert (next x Frame.initial (V.opened_at #s r how) == run x (V.CheckTag how)) by
        (FStar.Tactics.norm [delta_only [`%next;`%V.opened_at;`%V.opened]; iota; zeta]; FStar.Tactics.trefl ()) in
    FStar.Classical.forall_intro_3 one;
    Score.advance x.hash x.key x.iv action small large step mac fin store seen)

module J = Atlas.KeySchedule.ActivePairFlightBoundary
module M = Atlas.KeySchedule.ActivePairFlightMachine
module Writer = Atlas.KeySchedule.ActivePairWriterState
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix

let selected (#db:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:network (J.boundary E.local) h alg)
  (z:J.boundary E.local{x.resume == J.client_next z.server_state}) (tools:Writer.tools alg)
  (other:J.boundary E.local -> T.turn h alg (M.state E.local x.client)) (pad:nat) (turns:nat{pad+3 <= turns})
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) :
  Lemma (requires (let cut = Mon.boundary (Pair.redact x.client x.server x.blank z.cut) in
    (match cut with | I.DriveAt _ sid _ _ _ -> sid == x.client | _ -> False) /\
    (match z.client_state.projection with | None -> False | Some pre ->
      V.prepare z.client_state.pc pre z.client_state.physical' z.client_state.ahead' == Some x.r) /\
    Frame.select x.client x.server x.blank cut == Some x.f /\
    (let choose = M.choose x.client x.server x.blank x.b x.k x.a x.width x.p x.checks x.op tools other in
     forall st. x.out st == T.run choose x.hash x.key x.iv pad (M.Boundary st))))
    (ensures (let choose = M.choose x.client x.server x.blank x.b x.k x.a x.width x.p x.checks x.op tools other in
      R.run (run x Frame.initial) step store (mac fin) seen <=.
        R.run (T.run choose x.hash x.key x.iv turns (M.Boundary z)) step store (mac fin) seen)) =
  let choose = M.choose x.client x.server x.blank x.b x.k x.a x.width x.p x.checks x.op tools other in
  let one st (n:nat{pad <= n}) (db':db) hist : Lemma (R.run (x.out st) step db' (mac fin) hist <=.
    R.run (T.run choose x.hash x.key x.iv n (M.Boundary st)) step db' (mac fin) hist) =
    Score.monotone choose x.hash x.key x.iv pad n step mac fin (M.Boundary st) db' hist in
  FStar.Classical.forall_intro_4 one;
  Turns.selected x.client x.server x.blank x.b x.k x.a x.width x.p x.checks x.op tools other z x.f x.r
    x.hash x.key x.iv x.out pad turns step mac fin store seen
