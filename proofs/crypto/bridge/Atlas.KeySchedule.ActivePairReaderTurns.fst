module Atlas.KeySchedule.ActivePairReaderTurns

open FStar.Real
module V = Atlas.KeySchedule.ActivePairReaderState
module Reader = Atlas.KeySchedule.ActivePairClientReader
module Frame = Atlas.KeySchedule.ActivePairReaderFrame
module T = Atlas.KeySchedule.ActiveTargetInteraction
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Tr = Atlas.KeySchedule.ActivePairTurnScore
module H = Atlas.KeySchedule.ActiveFinishedInstall
module R = Atlas.KeySchedule.ActiveFinishedRouter
module C = TLS13.Crypto.Spec
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module G = Atlas.KeySchedule.ActiveFragment
module Local = Atlas.KeySchedule.ActivePairClientChecks
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Rd = Atlas.KeySchedule.ActiveClientRecord

// Interpret just this drive. An outside continuation is called only after
// a Resume; Finished verification may win before that continuation runs.
let rec drive (#s #l:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (resume:V.result -> I.boundary l -> s) (f:Frame.frame l client) (r:V.reader)
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (out:s -> R.program h) (pc:V.cursor s{not (V.Resume? pc)}) :
  Tot (R.program h) (decreases (V.rank pc)) =
  let turn = Reader.bounded #l #s #h #alg client server blank b k a f.remaining f.world f.cell f.offered f.cap
    r width p checks (op r.pre.seq) resume (fun _ -> T.Stop) pc in
  let next (v:V.bounded_successor r pc) = match v with | V.Resume st -> out st | _ ->
    drive client server blank b k a width p checks op resume f r hash key iv out v in
  T.advance hash key iv turn next

module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Commit = Atlas.KeySchedule.ActivePairClientCommit
module Clock = Atlas.KeySchedule.ActiveClientClock

let commit (#s #l:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (resume:V.result -> I.boundary l -> s) (f:Frame.frame l client) (r:V.reader)
  (post:V.result)
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (out:s -> R.program h) :
  Lemma (let shadow = Commit.commit b client blank f.world f.cell f.offered f.cap (V.used f.cell f.offered r width) (Clock.public_status post.pc) in
    drive client server blank b k a width p checks op resume f r hash key iv out (V.CommitRead post) ==
      T.advance hash key iv (Wait.turn #l #s #h #alg client server blank b k a f.remaining shadow (Wait.clean (resume post))) (fun st -> out st)) =
  [@@FStar.Attributes.inline_let_vc] let cursor = V.CommitRead #s post in
  [@@FStar.Attributes.inline_let_vc] let choose (pc:V.cursor s) = Reader.bounded #l #s #h #alg client server blank b k a f.remaining f.world f.cell f.offered f.cap
    r width p checks (op r.pre.seq) resume (fun _ -> T.Stop) pc in
  [@@FStar.Attributes.inline_let_vc] let next (pc:V.cursor s{not (V.Resume? pc)}) (v:V.bounded_successor r pc) = match v with
    | V.Resume st -> out st | _ -> drive client server blank b k a width p checks op resume f r hash key iv out v in
  let unfold_at (pc:V.cursor s{not (V.Resume? pc)}) : Lemma (
    drive client server blank b k a width p checks op resume f r hash key iv out pc ==
      T.advance hash key iv (choose pc) (next pc)) =
    assert (drive client server blank b k a width p checks op resume f r hash key iv out pc ==
      T.advance hash key iv (choose pc) (next pc)) by
      (FStar.Tactics.norm [delta_only [`%drive]; iota; zeta]; FStar.Tactics.smt ()) in
  let shadow = Commit.commit b client blank f.world f.cell f.offered f.cap (V.used f.cell f.offered r width) (Clock.public_status post.pc) in
  let wait = Wait.turn #l #s #h #alg client server blank b k a f.remaining shadow (Wait.clean (resume post)) in
  assert (choose cursor == Reader.schedule #l #s #h #alg client server blank b k a f.remaining r resume post shadow);
  unfold_at cursor;
  assert (Reader.schedule #l #s #h #alg client server blank b k a f.remaining r resume post shadow ==
    Map.map_turn (V.resumed_at r post) (Wait.turn #l #s #h #alg client server blank b k a f.remaining shadow (Wait.clean (resume post))))
    by (FStar.Tactics.trefl ());
  Map.mapped hash key iv (V.resumed_at r post) wait (next cursor);
  assert (T.advance hash key iv wait (fun v -> next cursor (V.resumed_at r post v)) ==
    T.advance hash key iv wait (fun v -> out v)) by
    (FStar.Tactics.norm [delta_only [`%V.resumed_at;`%V.resumed]; iota; zeta]; FStar.Tactics.trefl ())

let local (#s #l:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (resume:V.result -> I.boundary l -> s) (f:Frame.frame l client) (r:V.reader{r.operation <> V.NetworkRead})
  (post:V.bounded_result r{V.local_post r checks == Some post})
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (out:s -> R.program h) :
  Lemma (let shadow = Commit.commit b client blank f.world f.cell f.offered f.cap 0 (Clock.public_status post.pc) in
    drive client server blank b k a width p checks op resume f r hash key iv out Frame.initial ==
      T.advance hash key iv (Wait.turn #l #s #h #alg client server blank b k a f.remaining shadow (Wait.clean (resume post))) (fun st -> out st)) =
  commit client server blank b k a width p checks op resume f r post hash key iv out;
  [@@FStar.Attributes.inline_let_vc] let turn = Reader.bounded #l #s #h #alg client server blank b k a f.remaining
    f.world f.cell f.offered f.cap r width p checks (op r.pre.seq) resume (fun _ -> T.Stop) Frame.initial in
  assert (turn == Reader.move #s #h #alg r post);
  [@@FStar.Attributes.inline_let_vc] let follow (v:V.bounded_successor r (V.Open #s)) = match v with
    | V.Resume st -> out st | _ -> drive client server blank b k a width p checks op resume f r hash key iv out v in
  assert (drive client server blank b k a width p checks op resume f r hash key iv out Frame.initial ==
    T.advance hash key iv turn follow) by (FStar.Tactics.norm [delta_only [`%drive]; iota; zeta]; FStar.Tactics.smt ());
  assert (T.advance hash key iv (Reader.move #s #h #alg r post) follow ==
    drive client server blank b k a width p checks op resume f r hash key iv out (V.CommitRead post)) by
    (FStar.Tactics.norm [delta_only [`%T.advance;`%Reader.move;`%V.completed_at;`%V.completed]; iota; zeta]; FStar.Tactics.trefl ())

module Drain = Atlas.KeySchedule.ActivePairControllerDrain
module DR = Atlas.KeySchedule.ActivePairDrainResume
module DS = Atlas.KeySchedule.ActivePairDrainState
module Check = Atlas.KeySchedule.ActiveReceiveCheck

let drain (#s #l #db:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (resume:V.result -> I.boundary l -> s) (f:Frame.frame l client) (r:V.reader{r.operation == V.LocalDrain})
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (out:s -> R.program h)
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) :
  Lemma (let t = V.transcript r in let d = Check.drain p r.pre.meta r.pre.seq (TLS13.Bytes.length t) r.pre.buf in
    let test = Check.verified mac fin (hash t) in let post = V.drain_result r (Check.eval d test) in
    let shadow = Commit.drained b client blank f.world f.cell f.offered f.cap post.pc in
    R.run (drive client server blank b k a width p checks op resume f r hash key iv out Frame.initial) step store (mac fin) seen ==
      (if DS.wins d test (hash t) seen then 1.0R else
        R.run (T.advance hash key iv (Wait.turn #l #s #h #alg client server blank b k a f.remaining shadow
          (Wait.clean (resume post))) (fun st -> out st)) step store (mac fin) seen)) =
  [@@FStar.Attributes.inline_let_vc] let t = V.transcript r in
  let d = Check.drain p r.pre.meta r.pre.seq (TLS13.Bytes.length t) r.pre.buf in
  let v = Check.eval d (Check.verified mac fin (hash t)) in
  [@@FStar.Attributes.inline_let_vc] let action = Drain.turn #h #alg t r.pre.meta r.pre.seq r.pre.buf p in
  [@@FStar.Attributes.inline_let_vc] let turn = Reader.bounded #l #s #h #alg client server blank b k a f.remaining
    f.world f.cell f.offered f.cap r width p checks (op r.pre.seq) resume (fun _ -> T.Stop) Frame.initial in
  [@@FStar.Attributes.inline_let_vc] let follow (v:V.bounded_successor r (V.Open #s)) = match v with
    | V.Resume st -> out st | _ -> drive client server blank b k a width p checks op resume f r hash key iv out v in
  [@@FStar.Attributes.inline_let_vc] let finish (v:G.attempt) = V.completed_at #s r (V.drain_result r v) in
  assert (V.local_post r checks == None);
  assert (turn == Reader.drain #s #h #alg r p ());
  assert (Reader.drain #s #h #alg r p () == Map.map_turn finish action) by (FStar.Tactics.trefl ());
  assert (drive client server blank b k a width p checks op resume f r hash key iv out Frame.initial ==
    T.advance hash key iv turn follow) by (FStar.Tactics.norm [delta_only [`%drive;`%Frame.initial]; iota; zeta]; FStar.Tactics.trefl ());
  Map.mapped hash key iv finish action follow;
  DR.score hash key iv t r.pre.meta r.pre.seq r.pre.buf p (fun a -> follow (finish a)) step store mac fin seen;
  commit client server blank b k a width p checks op resume f r (V.drain_result r v) hash key iv out

let rec sufficient (#s #l #db #w:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (resume:V.result -> I.boundary l -> s) (f:Frame.frame l client) (r:V.reader)
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (out:s -> R.program h)
  (lift:Frame.machine l s client -> w) (choose:w -> T.turn h alg w)
  (pad:nat) (pc:V.cursor s{not (V.Resume? pc)}) (turns:nat{pad + V.rank pc <= turns})
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) :
  Lemma (requires
    (forall (q:V.cursor s{not (V.Resume? q)}). choose (lift (Frame.Inside f r q)) ==
      Map.map_turn lift (Reader.step client server blank b k a width p checks op resume f r q)) /\
    (forall st (n:nat{pad <= n}) db' hist. R.run (out st) step db' (mac fin) hist <=.
      R.run (T.run choose hash key iv n (lift (Frame.Outside st))) step db' (mac fin) hist))
    (ensures R.run (drive client server blank b k a width p checks op resume f r hash key iv out pc) step store (mac fin) seen <=.
      R.run (T.run choose hash key iv turns (lift (Frame.Inside f r pc))) step store (mac fin) seen)
    (decreases (V.rank pc)) =
  let turn = Reader.bounded #l #s #h #alg client server blank b k a f.remaining f.world f.cell f.offered f.cap
    r width p checks (op r.pre.seq) resume (fun _ -> T.Stop) pc in
  let small (v:V.bounded_successor r pc) = match v with | V.Resume st -> out st | _ ->
    drive client server blank b k a width p checks op resume f r hash key iv out v in
  let frame (v:V.bounded_successor r pc) : Frame.machine l s client = Frame.advance f r pc v in
  let large = T.run choose hash key iv (turns-1) in
  let one (v:V.bounded_successor r pc) db' hist :
    Lemma (R.run (small v) step db' (mac fin) hist <=. R.run (large (lift (frame v))) step db' (mac fin) hist) =
    match v with | V.Resume _ -> () | _ ->
      sufficient client server blank b k a width p checks op resume f r hash key iv out lift choose pad v
        (turns-1) step mac fin db' hist in
  FStar.Classical.forall_intro_3 one;
  Tr.advance hash key iv turn small (fun v -> large (lift (frame v))) step mac fin store seen;
  Map.mapped hash key iv frame turn (fun v -> large (lift v));
  let action = Reader.step #l #s #h #alg client server blank b k a width p checks op resume f r pc in
  Map.mapped hash key iv lift action large;
  let cur = lift (Frame.Inside f r pc) in
  assert (T.run choose hash key iv turns cur == T.advance hash key iv (choose cur) large) by
    (FStar.Tactics.norm [delta_only [`%T.run]; iota; zeta]; FStar.Tactics.smt ());
  assert (drive client server blank b k a width p checks op resume f r hash key iv out pc ==
    T.advance hash key iv turn small) by (FStar.Tactics.norm [delta_only [`%drive]; iota; zeta]; FStar.Tactics.smt ())

module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module W = Atlas.KeySchedule.ActivePairWriterState

let joined (#l #db:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (tools:W.tools alg) (other:J.boundary l -> T.turn h alg (M.state l client)) (w:W.progress)
  (f:Frame.frame l client) (r:V.reader) (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (out:J.boundary l -> R.program h) (pad:nat) (pc:V.cursor (J.boundary l){not (V.Resume? pc)})
  (turns:nat{pad + V.rank pc <= turns}) (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) :
  Lemma (requires (let choose = M.choose client server blank b k a width p checks op tools other in
    forall st (n:nat{pad <= n}) db' hist. R.run (out st) step db' (mac fin) hist <=.
      R.run (T.run choose hash key iv n (M.Boundary st)) step db' (mac fin) hist))
    (ensures (let choose = M.choose client server blank b k a width p checks op tools other in
      R.run (drive client server blank b k a width p checks op (J.client_next w) f r hash key iv out pc) step store (mac fin) seen <=.
      R.run (T.run choose hash key iv turns (M.ClientStep w f r pc)) step store (mac fin) seen)) =
  let choose = M.choose client server blank b k a width p checks op tools other in
  let law (q:V.cursor (J.boundary l){not (V.Resume? q)}) :
    Lemma (choose (M.reading w (Frame.Inside f r q)) ==
      Map.map_turn (M.reading w) (Reader.step client server blank b k a width p checks op (J.client_next w) f r q)) =
    assert (M.choose client server blank b k a width p checks op tools other (M.ClientStep w f r q) ==
      Map.map_turn (M.reading w) (Reader.step client server blank b k a width p checks op (J.client_next w) f r q)) by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro law;
  sufficient client server blank b k a width p checks op (J.client_next w) f r hash key iv out
    (M.reading w) choose pad pc turns step mac fin store seen

module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix

let selected (#l #db:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (tools:W.tools alg) (other:J.boundary l -> T.turn h alg (M.state l client)) (z:J.boundary l)
  (f:Frame.frame l client) (r:V.reader) (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (out:J.boundary l -> R.program h) (pad:nat) (turns:nat{pad+3 <= turns})
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) :
  Lemma (requires (let cut = Mon.boundary (Mask.redact client server blank z.cut) in
    (match cut with | I.DriveAt _ sid _ _ _ -> sid == client | _ -> False) /\
    (match z.client_state.projection with | None -> False | Some pre ->
      V.prepare z.client_state.pc pre z.client_state.physical' z.client_state.ahead' == Some r) /\
    Frame.select client server blank cut == Some f /\
    (let choose = M.choose client server blank b k a width p checks op tools other in
     forall st (n:nat{pad <= n}) db' hist. R.run (out st) step db' (mac fin) hist <=.
       R.run (T.run choose hash key iv n (M.Boundary st)) step db' (mac fin) hist)))
    (ensures (let choose = M.choose client server blank b k a width p checks op tools other in
      R.run (drive client server blank b k a width p checks op (J.client_next z.server_state) f r hash key iv out Frame.initial)
        step store (mac fin) seen <=. R.run (T.run choose hash key iv turns (M.Boundary z)) step store (mac fin) seen)) =
  let cut = Mon.boundary (Mask.redact client server blank z.cut) in
  let w = z.server_state in let choose = M.choose client server blank b k a width p checks op tools other in
  let pc = Frame.initial #(J.boundary l) in
  let action = Reader.step #l #(J.boundary l) #h #alg client server blank b k a width p checks op (J.client_next w) f r pc in
  assert (Reader.enter client server blank b k a width p checks op (J.client_next w) r cut == Some action);
  let I.DriveAt _ _ _ _ _ = cut in let Some pre = z.client_state.projection in
  assert (choose (M.Boundary z) == Map.map_turn (M.reading w) action);
  joined client server blank b k a width p checks op tools other w f r hash key iv out pad pc turns step mac fin store seen;
  let unroll (v:M.state l client) : Lemma (T.run choose hash key iv turns v ==
    (if turns = 0 then SSProve.Oracle.Ret () else T.advance hash key iv (choose v) (T.run choose hash key iv (turns-1)))) =
    assert (T.run choose hash key iv turns v ==
      (if turns = 0 then SSProve.Oracle.Ret () else T.advance hash key iv (choose v) (T.run choose hash key iv (turns-1))))
      by (FStar.Tactics.trefl ()) in
  unroll (M.Boundary z); unroll (M.ClientStep w f r pc);
  assert (M.choose client server blank b k a width p checks op tools other (M.ClientStep w f r pc) ==
    Map.map_turn (M.reading w) (Reader.step client server blank b k a width p checks op (J.client_next w) f r pc))
    by (FStar.Tactics.trefl ());
  assert (not (turns = 0));
  assert (T.run choose hash key iv turns (M.Boundary z) == T.run choose hash key iv turns (M.ClientStep w f r pc))
