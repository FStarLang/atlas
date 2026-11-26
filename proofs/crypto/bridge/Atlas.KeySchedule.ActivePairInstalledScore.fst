module Atlas.KeySchedule.ActivePairInstalledScore

open FStar.Real
module Online = Atlas.KeySchedule.ActivePairOnlineFlight
module Checked = Atlas.KeySchedule.ActivePairCheckedMachine
module Core = Atlas.KeySchedule.ActivePairControllerFinished
module Prefix = Atlas.KeySchedule.ActivePairOfferWait
module M = Atlas.KeySchedule.ActivePairFlightMachine
module Joint = Atlas.KeySchedule.ActivePairFlightBoundary
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Tr = Atlas.KeySchedule.ActivePairTurnScore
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

let wrapped (#db:Type0) (#alg:C.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (prior:Prefix.local)
  (v:Core.flight (Checked.state E.local client) alg) (out:Hello.receipt) (r:Nodes.nodes) (x:Checked.state E.local client)
  (hash:H.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (n m:nat{n <= m})
  (step:R.handler (Sc.server r) db) (mac:Mac.mac) (fin:Mac.word) (st:db) (seen:list Mac.word) :
  Lemma (let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
    R.run (T.run (v.choose out r) hash key iv n x) step st (mac fin) seen <=.
    R.run (T.run (w.choose out r) hash key iv m (Online.installed x)) step st (mac fin) seen) =
  let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
  let lift = Online.installed #client in
  let one (y:Checked.state E.local client) : Lemma (w.choose out r (lift y) == Map.map_turn lift (v.choose out r y)) =
    let kc,pc = y in
    assert ((Online.wrap client server blank b k a network ser clear cfg width prior v).choose out r (Online.installed (kc,pc)) ==
      Map.map_turn (Online.installed #client) (v.choose out r (kc,pc))) by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro one;
  Tr.simulation lift (v.choose out r) (w.choose out r) hash key iv n m step mac fin x st seen

let joined (#db:Type0) (#alg:C.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (prior:Prefix.local) (tools:Tools.handlers alg)
  (other:(r:Nodes.nodes -> Ans.answer -> Joint.boundary E.local -> T.turn (Sc.server r) alg (M.state E.local client)))
  (v:Core.flight (Checked.state E.local client) alg{v.choose ==
    Checked.checked client server blank b k a width tools.parser tools.checks tools.opener tools.writer other})
  (out:Hello.receipt) (r:Nodes.nodes) (kc:Ans.answer) (pc:M.state E.local client)
  (hash:H.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (n m:nat{n <= m})
  (step:R.handler (Sc.server r) db) (mac:Mac.mac) (fin:Mac.word) (st:db) (seen:list Mac.word) :
  Lemma (let plain = M.choose client server blank b k a width tools.parser tools.checks tools.opener tools.writer (other r kc) in
    let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
    R.run (T.run plain hash key iv n pc) step st (mac fin) seen <=.
    R.run (T.run (w.choose out r) hash key iv m (Online.installed (kc,pc))) step st (mac fin) seen) =
  let plain = M.choose client server blank b k a width tools.parser tools.checks tools.opener tools.writer (other r kc) in
  let lift = Checked.retain #E.local #client kc in
  let one (z:M.state E.local client) : Lemma (v.choose out r (lift z) == Map.map_turn lift (plain z)) =
    assert (Checked.checked client server blank b k a width tools.parser tools.checks tools.opener tools.writer other out r (kc,z) ==
      Map.map_turn (Checked.retain kc) (M.choose client server blank b k a width tools.parser tools.checks tools.opener tools.writer (other r kc) z))
      by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro one;
  Tr.simulation lift plain (v.choose out r) hash key iv n n step mac fin pc st seen;
  wrapped client server blank b k a network ser clear cfg width prior v out r (kc,pc) hash key iv n m step mac fin st seen

module Setup = Atlas.KeySchedule.ActivePairClientSetup
module V = Atlas.KeySchedule.ActivePairReaderState
module Plan = Atlas.KeySchedule.ActivePairRefreshSelect
module Read = Atlas.KeySchedule.RecordRead
module Fin = Atlas.KeySchedule.Finished

private let handoff (#alg:C.aead_alg) (client server:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (prior:Prefix.local) (v:Core.flight (Checked.state E.local client) alg)
  (out:Hello.receipt) (r:Nodes.nodes) (kc:Ans.answer) (rd:V.result) (z:Joint.boundary E.local)
  (hash:H.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (m:nat) :
  Lemma (let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
    T.run (w.choose out r) hash key iv m (Some (Setup.Installed rd),(kc,M.Boundary z)) ==
    T.run (w.choose out r) hash key iv m (Online.installed (kc,M.Boundary {z with client_state=rd}))) =
  let w = Online.wrap client server blank b k a network ser clear cfg width prior v in
  let left:Online.state client = Some (Setup.Installed rd),(kc,M.Boundary z) in
  let right:Online.state client = Online.installed (kc,M.Boundary {z with client_state=rd}) in
  if m > 0 then (
    assert ((Online.wrap client server blank b k a network ser clear cfg width prior v).choose out r
      (Some (Setup.Installed rd),(kc,M.Boundary z)) ==
      (Online.wrap client server blank b k a network ser clear cfg width prior v).choose out r
        (Online.installed (kc,M.Boundary {z with client_state=rd}))) by (FStar.Tactics.trefl ());
    let choose = w.choose out r in let go = T.run choose hash key iv (m-1) in
    assert (T.run choose hash key iv m left == T.advance hash key iv (choose left) go) by
      (FStar.Tactics.norm [delta_only [`%T.run]; iota; zeta]; FStar.Tactics.smt ());
    assert (T.run choose hash key iv m right == T.advance hash key iv (choose right) go) by
      (FStar.Tactics.norm [delta_only [`%T.run]; iota; zeta]; FStar.Tactics.smt ()))

let selected (#db:Type0) (client:N.sid) (blank:E.local) (b:N.limits)
  (k:N.kernel E.local) (a:N.strategy) (network:nat) (ser:Ser.client_serializer) (clear:Rd.opener)
  (cfg:CS.connection_config) (width:nat -> nat) (prior:Prefix.local) (plan:Plan.plan)
  (fuel:pos) (decoder:Read.message_decoder) (builder:Fin.builder) (tools:Tools.handlers (CS.aead_alg_of_cipher_suite plan.header.suite))
  (out:Hello.receipt) (r:Nodes.nodes) (kc:Ans.answer) (rd:V.result) (z:Joint.boundary E.local)
  (hash:H.hash) (key:C.aead_key (CS.aead_alg_of_cipher_suite plan.header.suite)) (iv:C.aead_nonce) (n m:nat{n <= m})
  (step:R.handler (Sc.server r) db) (mac:Mac.mac) (fin:Mac.word) (st:db) (seen:list Mac.word) :
  Lemma (let other = Online.tail client blank b k a width plan fuel decoder builder in
    let plain = M.choose client plan.server blank b k a width tools.parser tools.checks tools.opener tools.writer (other r kc) in
    match Online.finish client blank b k a network ser clear cfg width prior plan fuel decoder builder tools with
    | None -> True | Some w ->
      R.run (T.run plain hash key iv n (M.Boundary {z with client_state=rd})) step st (mac fin) seen <=.
      R.run (T.run (w.choose out r) hash key iv m (Some (Setup.Installed rd),(kc,M.Boundary z))) step st (mac fin) seen) =
  let server = plan.server in let other = Online.tail client blank b k a width plan fuel decoder builder in
  match Checked.flight client server blank b k a (Prefix.prior cfg prior) plan.ticks plan.weight plan.build
    plan.ready plan.room width tools.parser tools.checks tools.opener tools.writer other plan.cut with
  | None -> ()
  | Some v ->
    joined client server blank b k a network ser clear cfg width prior tools other v out r kc
      (M.Boundary {z with client_state=rd}) hash key iv n m step mac fin st seen;
    handoff client server blank b k a network ser clear cfg width prior v out r kc rd z hash key iv m
