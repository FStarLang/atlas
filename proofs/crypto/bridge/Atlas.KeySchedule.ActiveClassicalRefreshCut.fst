module Atlas.KeySchedule.ActiveClassicalRefreshCut

open FStar.Real
module J = Atlas.KeySchedule.ActiveSharedRefresh
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Pre = Atlas.KeySchedule.ActiveClassicalPreplay
module N = Atlas.KeySchedule.ActiveHandshake
module Local = Atlas.KeySchedule.ActiveBufferedEndpoint
module F = Atlas.KeySchedule.ActiveClassicalFlight
module A = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module M = Atlas.KeySchedule.ActiveMixedRefresh
module R = Atlas.KeySchedule.ActiveRefreshProgram
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module RNG = Atlas.KeySchedule.RandomTrace
module B = TLS13.Bytes
module SZ = FStar.SizeT
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module D = SSProve.Distribution
module T = Atlas.KeySchedule.ActiveChronology
module Pair = Atlas.KeySchedule.ActivePairRefresh
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module Hello = Atlas.KeySchedule.ActivePairHello
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module Stop = SSProve.Stopped
module Step = Atlas.KeySchedule.ActiveFocusedDH
module Start = Atlas.KeySchedule.ActiveClientStart

private let prefix_size (b:B.bytes) (n:nat{n <= B.length b}) :
  Lemma (B.length (B.take n b) == n) = ()

let draw_map (#a:Type0) (r:R.draw -> Tot a) (rng:RNG.source)
  (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RNG.trace) :
  Lemma (R.draw_law r rng policy hist == D.map #J.draw #a r (rng hist 128)) =
  assert (R.draw_law r rng policy hist == D.map #J.draw #a r (rng hist 128)) by (FStar.Tactics.trefl ())

private let dispatch (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Local.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (src:Auth.source) (ticks:pos) (ep:M.endpoint src ticks{F.selected (A.directory bs) ep})
  (h:N.rng_history) (input:B.bytes) (av:nat{av == B.length input}) (cap:nat) (work:pos) :
  Lemma (let hist = Start.representative h in
    let run = F.emit (A.directory bs) f.hello f.x f.p256 ep av cap in
    D.map #J.draw #(N.quantum Local.local N.Server av cap) run (RNG.ideal_source f.policy hist 128) ==
      (EP.kernel keys bs f clock tail ()).drive N.Server ep h input cap work) =
  Pre.selected_law keys bs f clock tail () src ticks ep h input cap work;
  draw_map #(N.quantum Local.local N.Server (B.length input) cap)
    (F.emit (A.directory bs) f.hello f.x f.p256 ep (B.length input) cap)
    (RNG.ideal_source f.policy) f.policy (Start.representative h);
  assert (D.map #J.draw #(N.quantum Local.local N.Server av cap)
    (F.emit (A.directory bs) f.hello f.x f.p256 ep av cap) (RNG.ideal_source f.policy (Start.representative h) 128) ==
    (EP.kernel keys bs f clock tail ()).drive N.Server ep h input cap work)
    by (FStar.Tactics.grewrite (quote av) (quote (B.length input)); FStar.Tactics.smt ())

// This cut uses the actual dispatch table, not an assumed simulator
// satisfying the server-drive marginal.
let cut (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Local.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (b:N.limits) (sid offered cap:nat) (st:T.state Local.local{cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:Pair.cell st sid) (src:Auth.source) (ticks:pos) (ep:M.endpoint src ticks{ep == c.local /\ F.selected (A.directory bs) ep})
  (client:TLS13.Crypto.Spec.x25519_private{Hello.classical ep.conn client /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:TLS.Components.state) :
  Lemma (let k = EP.kernel keys bs f clock tail () in let h = st.world.rng in
    let d = RNG.ideal_source f.policy (Start.representative h) 128 in let av = min offered (B.length c.pending) in
    let run = F.emit (A.directory bs) f.hello f.x f.p256 ep av cap in
    let build = Hello.builder (Hello.header_of ep.conn) in
    let e = J.endpoint f.x db build (SH.ready ep.conn) (SH.send_room ep.conn) cap ticks in
    D.map #J.draw #(T.state Local.local) (fun v -> J.advance b k sid offered cap st c (run v)) d == T.step b k st (N.Drive sid offered cap) /\
    D.equivalent #J.end_of_turn (D.map #J.draw #J.end_of_turn e d)
      (Stop.run (Flight.turn (f.policy h 128) build (SH.ready ep.conn) (SH.send_room ep.conn) cap ticks) (Step.step p f.x parse) db) /\
    (forall v. match e v with | Stop.Win -> False | Stop.Normal (receipt,_) ->
      receipt == Flight.native src ticks ep av cap v /\ receipt.reply == N.Output (run v).emitted (run v).outcome) /\
    D.probability #J.draw d (J.hit f.x db) <=. J.risk f.x db) =
  let h = st.world.rng in let av = min offered (B.length c.pending) in
  let input = B.take av c.pending in let work = min b.per_drive st.world.work_left in
  prefix_size c.pending av;
  Pre.selected_law keys bs f clock tail () src ticks ep h input cap work;
  match c.side with | N.Client -> false_elim () | N.Server ->
  assert (D.map #J.draw #(N.quantum Local.local c.side (min offered (B.length c.pending)) cap)
    (F.emit (A.directory bs) f.hello f.x f.p256 ep (min offered (B.length c.pending)) cap)
    (RNG.ideal_source f.policy (Start.representative st.world.rng) 128) ==
    (EP.kernel keys bs f clock tail ()).drive c.side c.local st.world.rng
      (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left))
    by (FStar.Tactics.grewrite (quote c.side) (quote N.Server);
        FStar.Tactics.grewrite (quote c.local) (quote ep);
        FStar.Tactics.exact (quote (dispatch keys bs f clock tail () src ticks ep st.world.rng
          (B.take (min offered (B.length c.pending)) c.pending) (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left))));
  J.coupled b (EP.kernel keys bs f clock tail ()) sid offered cap st c src ticks ep client p parse f.x db
    (RNG.ideal_source f.policy) f.policy (Start.representative st.world.rng)
    (F.emit (A.directory bs) f.hello f.x f.p256 ep (min offered (B.length c.pending)) cap) (Hello.builder (Hello.header_of ep.conn))

module Schedule = Atlas.KeySchedule.ActiveSharedFlight
module Root = Atlas.KeySchedule.ActiveSharedDH
module Shared = Atlas.KeySchedule.ActiveSharedSchedule
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module Prior = Atlas.KeySchedule.ActiveSharedPreplay
module DH = Atlas.KeySchedule.DH
module Ex = Atlas.KeySchedule.DHExecution
module Ag = Atlas.KeySchedule.ActiveAgreement
module Fin = TLS13.Wire.Generated.Finished
module Ho = SSProve.Hoare
module O = SSProve.Oracle

[@@"opaque_to_smt"]
let same_turn (left right:D.dist J.end_of_turn) = D.equivalent #J.end_of_turn left right

private let core_law (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions) (db:TLS.Components.state)
  (policy:RNG.failure_policy) (h:N.rng_history) (build:Flight.builder) (ready room:bool) (cap:nat) (ticks:pos) :
  Lemma (same_turn (D.map #J.draw #J.end_of_turn (J.endpoint f db build ready room cap ticks)
      (RNG.ideal_source policy (Start.representative h) 128))
    (Stop.run (Flight.turn (policy h 128) build ready room cap ticks) (Step.step p f parse) db)) =
  reveal_opaque (`%same_turn) same_turn;
  J.marginal p parse f db (RNG.ideal_source policy) policy (Start.representative h) build ready room cap ticks

let arbitrary_peer_cut (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Local.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (b:N.limits) (sid offered cap:nat) (st:T.state Local.local{cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:Pair.cell st sid) (src:Auth.source) (ticks:pos) (ep:M.endpoint src ticks{ep == c.local /\ F.selected (A.directory bs) ep})
  (peer:TLS13.Crypto.Spec.x25519_public{Hello.peer_selected ep.conn peer /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:TLS.Components.state) :
  Lemma (let k = EP.kernel keys bs f clock tail () in let h = st.world.rng in
    let d = RNG.ideal_source f.policy (Start.representative h) 128 in let av = min offered (B.length c.pending) in
    let run = F.emit (A.directory bs) f.hello f.x f.p256 ep av cap in let build = Hello.builder (Hello.header_of ep.conn) in
    let ready = SH.ready ep.conn && Flight.probe f.x peer in let room = SH.send_room ep.conn in
    let e = J.endpoint f.x db build ready room cap ticks in
    D.map #J.draw #(T.state Local.local) (fun v -> J.advance b k sid offered cap st c (run v)) d == T.step b k st (N.Drive sid offered cap) /\
    same_turn (D.map #J.draw #J.end_of_turn e d)
      (Stop.run (Flight.turn (f.policy h 128) build ready room cap ticks) (Step.step p f.x parse) db) /\
    (forall v. not (Flight.probe_mismatch f.x peer v) ==> (match e v with | Stop.Win -> False | Stop.Normal (receipt,_) ->
      receipt == Flight.native src ticks ep av cap v /\ receipt.reply == N.Output (run v).emitted (run v).outcome)) /\
    D.probability #J.draw d (J.hit f.x db) <=. J.risk f.x db) =
  let h = st.world.rng in let hist = Start.representative h in let av = min offered (B.length c.pending) in
  let input = B.take av c.pending in let work = min b.per_drive st.world.work_left in
  prefix_size c.pending av;
  Pre.selected_law keys bs f clock tail () src ticks ep h input cap work;
  match c.side with | N.Client -> false_elim () | N.Server ->
  assert (D.map #J.draw #(N.quantum Local.local c.side (min offered (B.length c.pending)) cap)
    (F.emit (A.directory bs) f.hello f.x f.p256 ep (min offered (B.length c.pending)) cap)
    (RNG.ideal_source f.policy (Start.representative st.world.rng) 128) ==
    (EP.kernel keys bs f clock tail ()).drive c.side c.local st.world.rng
      (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left))
    by (FStar.Tactics.grewrite (quote c.side) (quote N.Server);
        FStar.Tactics.grewrite (quote c.local) (quote ep);
        FStar.Tactics.exact (quote (dispatch keys bs f clock tail () src ticks ep st.world.rng
          (B.take (min offered (B.length c.pending)) c.pending) (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left))));
  J.native_marginal #J.draw b (EP.kernel keys bs f clock tail ()) sid offered cap st c
    (F.emit (A.directory bs) f.hello f.x f.p256 ep (min offered (B.length c.pending)) cap)
    (RNG.ideal_source f.policy (Start.representative st.world.rng) 128);
  let build = Hello.builder (Hello.header_of ep.conn) in let room = SH.send_room ep.conn in
  let ready = SH.ready ep.conn && Flight.probe f.x peer in
  core_law p parse f.x db f.policy st.world.rng (Hello.builder (Hello.header_of ep.conn))
    (SH.ready ep.conn && Flight.probe f.x peer) (SH.send_room ep.conn) cap ticks;
  J.attempted p parse f.x db (RNG.ideal_source f.policy) f.policy hist;
  introduce forall (v:J.draw). not (Flight.probe_mismatch f.x peer v) ==>
    (match J.endpoint f.x db build ready room cap ticks v with | Stop.Win -> False | Stop.Normal (receipt,_) ->
      receipt == Flight.native src ticks ep av cap v /\ receipt.reply ==
        N.Output (F.emit (A.directory bs) f.hello f.x f.p256 ep av cap v).emitted (F.emit (A.directory bs) f.hello f.x f.p256 ep av cap v).outcome)
    with (Flight.probe_reply src ticks ep av cap f.x peer build v; match v with | None | Some _ -> ())

let issued_schedule (point:N.point) (client:Ag.local{Ag.client client})
  (server:Ag.local{Ag.server server /\ Ag.same_hellos client.messages server.messages}) (tag:Fin.finished)
  (limit:nat{B.length (Ag.hellos server.messages) <= limit /\ B.length (Ag.finished server.messages tag) <= limit})
  (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees limit parse}) (f:X.functions{X.realizes f})
  (db:TLS.Components.state{Shared.valid p db /\ Root.roots db /\ Slot.slot f db (DH.encode server.messages.client_public)})
  (build:Flight.builder) (ready room:bool) (cap:nat) (ticks:pos) (v:J.draw)
  (between:O.code TLS.Core.request TLS.Core.response (option Schedule.checkpoints)) :
  Lemma (let e = J.endpoint f db build ready room cap ticks v in
    match e with | Stop.Win -> True | Stop.Normal (receipt,s) ->
    match receipt.issued with | None -> True | Some (y,_) ->
    y == DH.encode server.messages.server_public /\ not (J.hit f db v) ==>
      D.supported (Stop.run (Schedule.delayed (DH.encode server.messages.client_public) y between)
        (Step.step p f parse) s) (Ho.outcome (Schedule.matches_rows point server tag))) =
  match v with | None -> () | Some material ->
    let seed = Flight.exponent material in let s = Ex.written f seed db in
    let x = DH.encode server.messages.client_public in let y = DH.encode (f.public seed) in
    if y = DH.encode server.messages.server_public && not (J.hit f db v) then (
      TLS.CoreProvenance.same_stores p 0 db s;
      assert (Shared.valid p s /\ Root.roots s);
      if x = y then
        introduce exists (w:TLS13.Crypto.Spec.x25519_private). s.exponents x == Some (DH.encode w) /\ Slot.key f w == x
          with seed and ();
      Prior.fresh (Stop.Normal (y,s)) x;
      Schedule.delayed_install point client server tag limit p parse f s between)
