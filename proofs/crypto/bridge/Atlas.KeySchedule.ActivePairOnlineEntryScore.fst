module Atlas.KeySchedule.ActivePairOnlineEntryScore

#set-options "--z3rlimit_factor 4"

open FStar.Real
module Online = Atlas.KeySchedule.ActivePairOnlineFlight
module Checked = Atlas.KeySchedule.ActivePairCheckedMachine
module Core = Atlas.KeySchedule.ActivePairControllerFinished
module Prefix = Atlas.KeySchedule.ActivePairOfferWait
module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Between = Atlas.KeySchedule.ActivePairWriterBetween
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module H = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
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
module Plan = Atlas.KeySchedule.ActivePairRefreshSelect
module Read = Atlas.KeySchedule.RecordRead
module Fin = Atlas.KeySchedule.Finished
module I = Atlas.KeySchedule.ActivePairInterleaving
module Entry = Atlas.KeySchedule.ActivePairRefreshEntry

let value (#client:N.sid) (#db:Type0) (#r:Nodes.nodes) (pre:Setup.cursor) (kc:Ans.answer)
  (go:Online.state client -> R.program (Sc.server r)) (step:R.handler (Sc.server r) db)
  (st:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) (z:J.boundary E.local) =
  R.run (go (Online.pending pre (Checked.retain kc (M.Boundary z)))) step st tag seen

let between (#db:Type0) (#alg:C.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (prior:Prefix.local) (tools:Tools.handlers alg)
  (other:(r:Nodes.nodes -> Ans.answer -> J.boundary E.local -> T.turn (Sc.server r) alg (M.state E.local client)))
  (v:Core.flight (Checked.state E.local client) alg{v.choose ==
    Checked.checked client server blank b k a width tools.parser tools.checks tools.opener tools.writer other})
  (pre:Setup.cursor{not (Setup.Closed? pre)}) (out:Hello.receipt) (r:Nodes.nodes) (kc:Ans.answer)
  (d:D.dist (J.boundary E.local)) (hash:H.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (go:Online.state client -> R.program (Sc.server r)) (step:R.handler (Sc.server r) db)
  (st:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
    R.run (T.advance hash key iv (w.choose out r (Online.pending pre (Checked.retain kc (M.Between d)))) go) step st tag seen ==
      D.expect d (value #client #db #r pre kc go step st tag seen)) =
  let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
  let op = M.sample #E.local #alg #(Sc.server r) #client d in
  let keep = Checked.retain #E.local #client kc in let lift = Online.pending #client pre in let inner = Map.map_turn keep op in
  assert (Checked.checked client server blank b k a width tools.parser tools.checks tools.opener tools.writer other out r (kc,M.Between d) ==
    Map.map_turn (Checked.retain kc) (M.sample d)) by (FStar.Tactics.trefl ());
  let forward (pc:Setup.cursor{not (Setup.Closed? pc)}) :
    Lemma ((Online.wrap client server blank b k a network ser clear cfg width prior v).choose out r (Some pc,(kc,M.Between d)) ==
      Map.map_turn (Online.pending pc) (v.choose out r (kc,M.Between d))) =
    match pc with | Setup.Offer _ | Setup.Keys _ _ _ _ | Setup.Installed _ -> () in
  forward pre;
  assert (w.choose out r (lift (keep (M.Between d))) == Map.map_turn lift inner);
  Map.mapped hash key iv lift inner go;
  Map.mapped hash key iv keep op (fun y -> go (lift y));
  Between.sample d hash key iv (fun x -> go (lift (keep x))) step st tag seen;
  D.expect_ext d (fun z -> R.run (go (lift (keep (M.Boundary z)))) step st tag seen)
    (value #client #db #r pre kc go step st tag seen)

module Await = Atlas.KeySchedule.ActivePairAwaitReport

module Src = Atlas.KeySchedule.ActiveAuthBranches
module Mix = Atlas.KeySchedule.ActiveMixedRefresh
module Refresh = Atlas.KeySchedule.ActivePairRefresh
module Draw = Atlas.KeySchedule.ActiveRefreshProgram
module Chron = Atlas.KeySchedule.ActiveChronology
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Start = Atlas.KeySchedule.ActivePairStartScore
module Cut = Atlas.KeySchedule.ActivePairJournalCut
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module B = TLS13.Bytes
module L = FStar.List.Tot

let entry (#db:Type0) (client server:N.sid{client <> server}) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (prior:Prefix.local) (i j:nat{i < j})
  (world:Chron.state E.local{world.world.work_left > 0 /\ L.length world.past == j /\ Peer.owner client i (Proj.trace E.project world.past)})
  (c:Refresh.cell world server) (offer:nat) (cap:nat{cap <= world.world.output_left}) (remaining:nat)
  (src:Src.source) (plan:Plan.plan{plan.server == server /\ plan.cut == I.DriveAt (Entry.shadow client server blank world.world) server offer cap remaining})
  (x:Mix.endpoint src plan.ticks{x == c.local /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight x.conn)})
  (draw:Draw.draw) (fuel:pos) (decoder:Read.message_decoder) (builder:Fin.builder) (tools:Tools.handlers (CS.aead_alg_of_cipher_suite plan.header.suite))
  (out:Hello.receipt{out == Hello.native src plan.ticks x (min offer (B.length c.pending)) cap draw /\ Some? out.issued /\
    not (Setup.Closed? (Setup.initial out prior))})
  (r:Nodes.nodes) (kc:Ans.answer) (hash:H.hash) (key:C.aead_key (CS.aead_alg_of_cipher_suite plan.header.suite))
  (iv:C.aead_nonce) (turns:pos) (step:R.handler (Sc.server r) db) (st:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (requires (let arg = Online.finish client blank b k a network ser clear cfg width prior plan fuel decoder builder tools in
    match arg with | None -> True | Some w ->
      let test = value #client #db #r (Setup.initial out prior) kc (T.run (w.choose out r) hash key iv (turns-1)) step st tag seen in
      let n = min offer (B.length c.pending) in let q = Mix.issue src plan.ticks x n cap draw in
      let post = Chron.driven k world server c n cap (min b.per_drive world.world.work_left) (N.Drive server offer cap) q in
      D.supported (Cut.until (Mask.pair client server) b k a remaining post)
        (Await.drive client i j b k a hash (Start.score client server blank (Prefix.prior cfg prior) plan.ticks out test))))
    (ensures (match Online.finish client blank b k a network ser clear cfg width prior plan fuel decoder builder tools with
      | None -> False | Some w ->
        let n = min offer (B.length c.pending) in let q = Mix.issue src plan.ticks x n cap draw in
        Refresh.after b k a remaining hash i j server offer cap world c q <=.
          R.run (T.run (w.choose out r) hash key iv turns (w.start out r kc)) step st tag seen)) =
  let other = Online.tail client blank b k a width plan fuel decoder builder in
  let build = Checked.at_issue client server blank b k a (Prefix.prior cfg prior) plan.ticks plan.weight plan.build
    plan.ready plan.room width tools.parser tools.checks tools.opener tools.writer other in
  Entry.issue client server blank world.world offer cap remaining c build;
  let u = Entry.shadow client server blank world.world in let sc = Some?.v (u.at server) in
  let v = build u sc offer cap remaining in
  let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
  assert (Online.finish client blank b k a network ser clear cfg width prior plan fuel decoder builder tools == Some w);
  let d = J.start client server blank b k a (Prefix.prior cfg prior) plan.ticks remaining u sc offer cap out in
  let pre = Setup.initial out prior in let go = T.run (w.choose out r) hash key iv (turns-1) in
  let test = value #client #db #r pre kc go step st tag seen in
  let pos (z:J.boundary E.local) : Lemma (0.0R <=. test z) =
    R.range (go (Online.pending pre (Checked.retain kc (M.Boundary z)))) step st tag seen in
  FStar.Classical.forall_intro pos;
  Await.compare client server blank i j hash b k a remaining offer cap world c src plan.ticks x draw (Prefix.prior cfg prior) test;
  between client server blank b k a network ser clear cfg width prior tools other v pre out r kc d hash key iv go step st tag seen;
  assert (w.start out r kc == Online.pending pre (Checked.retain kc (M.Between d)));
  assert (T.run (w.choose out r) hash key iv turns (w.start out r kc) ==
    T.advance hash key iv (w.choose out r (w.start out r kc)) go) by
    (FStar.Tactics.norm [delta_only [`%T.run]; iota; zeta]; FStar.Tactics.smt ())

module Game = Atlas.KeySchedule.ActivePairControllerGame
module Rep = Atlas.KeySchedule.ActivePairControllerReplay
module Key = Atlas.KeySchedule.ActivePairHandshakeKeys
module Sel = Atlas.KeySchedule.ActivePairAdaptiveSelection
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module Enc = Atlas.KeySchedule.Encoding
module Mat = Atlas.KeySchedule.Derivations
module Receiving = Atlas.KeySchedule.ClientStartupReceiving
module F = TLS.OutputFunctionality

let real_entry (client server:N.sid{client <> server}) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (prior:Prefix.local) (i j:nat{i < j})
  (world:Chron.state E.local{world.world.work_left > 0 /\ L.length world.past == j /\ Peer.owner client i (Proj.trace E.project world.past)})
  (c:Refresh.cell world server) (offer:nat) (cap:nat{cap <= world.world.output_left}) (remaining:nat)
  (src:Src.source) (plan:Plan.plan{plan.server == server /\ plan.cut == I.DriveAt (Entry.shadow client server blank world.world) server offer cap remaining})
  (ep:Mix.endpoint src plan.ticks{ep == c.local /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (draw:B.bytes_of_len 128) (fuel:pos) (decoder:Read.message_decoder) (builder:Fin.builder) (tools:Tools.handlers (CS.aead_alg_of_cipher_suite plan.header.suite))
  (out:Hello.receipt{out == Hello.native src plan.ticks ep (min offer (B.length c.pending)) cap (Some draw) /\ Some? out.issued /\
    not (Setup.Closed? (Setup.initial out prior))})
  (pr:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript) (sk:C.x25519_private)
  (hash:H.hash) (turns:pos) (expand:Tr.expand (CS.aead_alg_of_cipher_suite plan.header.suite)) (mac:Mac.mac) :
  Lemma (requires (match Online.finish client blank b k a network ser clear cfg width prior plan fuel decoder builder tools,
      f.shared sk (f.public (Hello.exponent draw)),out.issued with
    | Some w,Some shared,Some (y,raw) ->
      let u = DH.encode (f.public sk) in let args = Enc.from_bytes raw in let r = Nodes.make_nodes u y args [] in
      let m = Mat.atlas shared raw raw in let kc,ks = Key.answers (Nodes.make_nodes u y args args) m in
      let keys = expand (Receiving.secret m.server_handshake) in
      let go = T.run (w.Core.choose out r) hash (keys Tr.RecordKey) (keys Tr.RecordIV) (turns-1) in
      let test = value #client #F.state #r (Setup.initial out prior) kc go F.step (Rep.recorded r kc ks) (mac (keys Tr.Finished)) [] in
      let n = min offer (B.length c.pending) in let q = Mix.issue src plan.ticks ep n cap (Some draw) in
      let post = Chron.driven k world server c n cap (min b.per_drive world.world.work_left) (N.Drive server offer cap) q in
      D.supported (Cut.until (Mask.pair client server) b k a remaining post)
        (Await.drive client i j b k a hash (Start.score client server blank (Prefix.prior cfg prior) plan.ticks out test))
    | _ -> True))
    (ensures (match Online.finish client blank b k a network ser clear cfg width prior plan fuel decoder builder tools with
      | None -> False | Some w ->
        let n = min offer (B.length c.pending) in let u = DH.encode (f.public sk) in
        Refresh.after b k a remaining hash i j server offer cap world c (Mix.issue src plan.ticks ep n cap (Some draw)) <=.
          Key.leaf pr f parse src plan.ticks ep n cap sk (Game.resume u (Core.program w hash turns expand mac))
            Sel.miss (D.indicator Rep.real_bit) (Some draw))) =
  let y = Hello.exponent draw in DH.honest_shared f sk y;
  let Some (pk,raw) = out.issued in let args = Enc.from_bytes raw in let u = DH.encode (f.public sk) in
  let r = Nodes.make_nodes u pk args [] in let m = Mat.atlas (Some?.v (f.shared sk (f.public y))) raw raw in
  let kc,ks = Key.answers (Nodes.make_nodes u pk args args) m in let keys = expand (Receiving.secret m.server_handshake) in
  entry client server blank b k a network ser clear cfg width prior i j world c offer cap remaining src plan ep
    (Some draw) fuel decoder builder tools out r kc hash (keys Tr.RecordKey) (keys Tr.RecordIV) turns F.step
    (Rep.recorded r kc ks) (mac (keys Tr.Finished)) [];
  let Some w = Online.finish client blank b k a network ser clear cfg width prior plan fuel decoder builder tools in
  Core.issued_leaf w hash turns expand mac pr f parse src plan.ticks ep (min offer (B.length c.pending)) cap sk draw out
