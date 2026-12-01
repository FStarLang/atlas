module Atlas.KeySchedule.ActiveAppRefreshLedger

open FStar.Real
module Start = Atlas.KeySchedule.ActiveAppStartupLedger
module Cut = Atlas.KeySchedule.ActiveClassicalRefreshCut
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Tick = Atlas.KeySchedule.ActiveCut
module Mon = Atlas.KeySchedule.ActiveAppNominationJoint
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Mixed = Atlas.KeySchedule.ActiveMixedRefresh
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module F = Atlas.KeySchedule.ActiveClassicalFlight
module Hello = Atlas.KeySchedule.ActivePairHello
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module J = Atlas.KeySchedule.ActiveSharedRefresh
module Pair = Atlas.KeySchedule.ActivePairRefresh
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module B = TLS13.Bytes
module S = Atlas.KeySchedule.ActiveSharedSchedule
module DB = TLS.Components
module Ex = Atlas.KeySchedule.DHExecution
module Ext = TLS.StateExtension
module E = SSProve.Stopped
module D = SSProve.Distribution
module A = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module RNG = Atlas.KeySchedule.RandomTrace
module St = Atlas.KeySchedule.ActiveClientStart
module Focus = Atlas.KeySchedule.ActiveFocusedDH
module Peer = Atlas.KeySchedule.ActiveAppPeerFlight
module Quiet = Atlas.KeySchedule.ActiveAppQuiet
module Projection = Atlas.KeySchedule.ActiveTraceProjection
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Arrival = Atlas.KeySchedule.ActiveAppFlightPlan

noeq type sample = {
  native:T.state Ep.local;
  core:J.end_of_turn;
  prior_hit:bool;
  mismatch:bool;
  draw:J.draw
}

// Client shares issued so far; a refresh draw landing on one of them is charged.
let shares (st:T.state Ep.local) = Atlas.KeySchedule.ActiveSeedTable.shares (Projection.trace Ep.project st.past)

let mark (f:X.functions) (peer:TLS13.Crypto.Spec.x25519_public) (db:DB.state) (xs:list nat)
  (left:J.draw -> T.state Ep.local) (right:J.draw -> J.end_of_turn) (v:J.draw) : sample =
  {native=left v;core=right v;prior_hit=J.guarded_hit f db xs v;mismatch=Flight.probe_mismatch f peer v;draw=v}

let native (z:sample) = z.native
let core (z:sample) = z.core
let hit (z:sample) = z.prior_hit
let mismatch (z:sample) = z.mismatch

private let rec marginals (f:X.functions) (peer:TLS13.Crypto.Spec.x25519_public) (db:DB.state) (xs:list nat)
  (left:J.draw -> T.state Ep.local) (right:J.draw -> J.end_of_turn) (d:D.dist J.draw) :
  Lemma (ensures (let law = D.map (mark f peer db xs left right) d in
    D.map native law == D.map left d /\ D.map core law == D.map right d /\
    D.probability law hit == D.probability d (J.guarded_hit f db xs) /\
    D.probability law mismatch == D.probability d (Flight.probe_mismatch f peer))) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> marginals f peer db xs left right l; marginals f peer db xs left right r | _ -> ()

private let history (j limit:nat) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (st:T.state Ep.local) (act:N.action) (db:DB.state) (peer:TLS13.Crypto.Spec.x25519_public) (z:sample) =
  match z.core with | E.Win -> False | E.Normal (receipt,s) ->
    Ext.extends db s /\ S.valid p s /\ Start.ledger z.native s /\
    z.native.world.rng == FStar.List.Tot.append st.world.rng [(128,Some? z.draw)] /\
    Mon.monitor_at j z.native.past == Mon.advance_ticket j (Mon.monitor_at j st.past) Mon.Idle /\
    (not z.mismatch ==> z.native.world.public_log == (act,receipt.reply)::st.world.public_log) /\
    (not z.mismatch /\ not z.prior_hit ==> (match receipt.issued with | None -> True | Some (y,raw) ->
      let x = Atlas.KeySchedule.DH.encode peer in let bytes = Atlas.KeySchedule.Encoding.from_bytes raw in
      B.length raw <= limit /\ Atlas.KeySchedule.NoPSKExecution.compatible parse x y bytes bytes ==>
      (exists (v:B.bytes_of_len 128) (key:TLS13.Crypto.Spec.x25519_shared_secret) (u:DB.state).
        z.draw == Some v /\ f.shared (Flight.exponent v) peer == Some key /\ Peer.readback p parse f s u x y key raw)))

// The issued share is the public value of the drawn exponent.
[@@"opaque_to_smt"]
let drawn_share (f:X.functions) (z:sample) =
  match z.core with | E.Win -> True | E.Normal (receipt,_) ->
    match receipt.issued,z.draw with | None,_ -> True | Some _,None -> False
    | Some (y,_),Some m -> y == Atlas.KeySchedule.DH.encode (f.public (Flight.exponent m))

let exponent_of (v:J.draw) = match v with | None -> None | Some m -> Some (Flight.exponent m)

// The Core state after the draw is the exponent write of the drawn seed.
[@@"opaque_to_smt"]
let written_core (f:X.functions) (db:DB.state) (z:sample) =
  match z.core with | E.Win -> False | E.Normal (_,s) ->
    s == Atlas.KeySchedule.ActiveExponentPrefix.advance f db (exponent_of z.draw)

[@@"opaque_to_smt"]
let drawn_hit (f:X.functions) (db:DB.state) (st:T.state Ep.local) (z:sample) =
  z.prior_hit == J.guarded_hit f db (shares st) z.draw

let issued_key (f:X.functions) (z:sample) (y:nat) (m:B.bytes_of_len 128) :
  Lemma (requires drawn_share f z /\ z.draw == Some m /\
    (match z.core with | E.Normal (r,_) -> (match r.Flight.issued with | Some (y',_) -> y' == y | None -> False) | _ -> False))
    (ensures y == Atlas.KeySchedule.DH.encode (f.public (Flight.exponent m))) =
  reveal_opaque (`%drawn_share) (drawn_share f z)

let related (j limit:nat) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (st:T.state Ep.local) (act:N.action) (db:DB.state) (peer:TLS13.Crypto.Spec.x25519_public) (z:sample) =
  history j limit p parse f st act db peer z /\
  (match z.core with | E.Win -> False | E.Normal (receipt,s) -> Start.preserves_slots f db s /\
    (match receipt.issued with | None -> True | Some (y,_) ->
      (exists (seed:TLS13.Crypto.Spec.x25519_private). y == Atlas.KeySchedule.DH.encode (f.public seed) /\
        s.exponents y == Some (Atlas.KeySchedule.DH.encode seed)))) /\ drawn_share f z /\ written_core f db z /\ drawn_hit f db st z

let scheduled (b:N.limits) (st:T.state Ep.local) (act:N.action) (z:sample) =
  (Quiet.synchronized b st ==> Quiet.synchronized b z.native) /\
  Start.offers_at z.native.past == Start.offers_at st.past /\
  Arrival.journal_at z.native.past == Arrival.forget act (Arrival.journal_at st.past) /\
  (match z.native.past with | [] -> False | tick::prior ->
    prior == st.past /\ Origin.issued (Projection.tick Ep.project tick) == None)

private let schedule (b:N.limits) (k:N.kernel Ep.local) (id offered cap:nat)
  (st:T.state Ep.local{cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:Pair.cell st id{match c.local.pc with | Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick _) -> True | _ -> False})
  (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap) :
  Lemma (let next = J.advance b k id offered cap st c q in
    (Quiet.synchronized b st ==> Quiet.synchronized b next) /\
    Start.offers_at next.past == Start.offers_at st.past /\
    Arrival.journal_at next.past == Arrival.forget (N.Drive id offered cap) (Arrival.journal_at st.past) /\
    (match next.past with | [] -> False | tick::prior ->
      prior == st.past /\ Origin.issued (Projection.tick Ep.project tick) == None)) =
  let t = Tick.Ran id c (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left) q in
  assert (Start.offer_at t == None);
  assert (Arrival.entry t == None);
  assert (Arrival.journal_at (t::st.past) == Arrival.forget (N.Drive id offered cap) (Arrival.journal_at st.past));
  assert (Start.offers_at (t::st.past) == Start.offers_at st.past);
  if Quiet.synchronized b st then Quiet.drive_counters 0 b k st (Quiet.replay b st.world.public_log) id c offered cap q

private let slots (f:X.functions) (db:DB.state) (build:Flight.builder) (ready room:bool) (cap:nat) (ticks:pos) (v:J.draw) :
  Lemma (match J.endpoint f db build ready room cap ticks v with | E.Win -> False | E.Normal (receipt,s) ->
    Start.preserves_slots f db s /\ (match receipt.issued with | None -> True | Some (y,_) ->
      (exists (seed:TLS13.Crypto.Spec.x25519_private). y == Atlas.KeySchedule.DH.encode (f.public seed) /\
        s.exponents y == Some (Atlas.KeySchedule.DH.encode seed)))) =
  match v with | None -> Start.write_slots f db None | Some m ->
    let sk = Flight.exponent m in Start.write_slots f db (Some sk);
    assert (Atlas.KeySchedule.ActiveFocusedStartup.state f db (Some sk) == Ex.written f sk db) by (FStar.Tactics.trefl ());
    let y = Atlas.KeySchedule.DH.encode (f.public sk) in
    introduce exists (seed:TLS13.Crypto.Spec.x25519_private). y == Atlas.KeySchedule.DH.encode (f.public seed) /\
      (Ex.written f sk db).exponents y == Some (Atlas.KeySchedule.DH.encode seed) with sk and ()

let drawn (f:X.functions) (db:DB.state) (build:Flight.builder) (ready room:bool) (cap:nat) (ticks:pos) (z:sample) :
  Lemma (requires z.core == J.endpoint f db build ready room cap ticks z.draw) (ensures drawn_share f z /\ written_core f db z) =
  reveal_opaque (`%drawn_share) (drawn_share f z);
  reveal_opaque (`%written_core) (written_core f db z);
  match z.draw with | None -> () | Some m ->
    assert (Ex.written f (Flight.exponent m) db == Atlas.KeySchedule.ActiveExponentPrefix.advance f db (Some (Flight.exponent m)))
      by (FStar.Tactics.trefl ())

#push-options "--z3rlimit 40"
private let leaf (b:N.limits) (k:N.kernel Ep.local) (id offered cap:nat)
  (st:T.state Ep.local{cap <= st.world.output_left}) (c:Pair.cell st id) (src:Auth.source) (ticks:pos)
  (ep:Mixed.endpoint src ticks{ep == c.local /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (f:X.functions{X.realizes f}) (peer:TLS13.Crypto.Spec.x25519_public{Hello.peer_selected ep.conn peer})
  (j limit:nat) (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript) (db:DB.state{S.valid p db /\ Atlas.KeySchedule.ActiveSharedDH.roots db /\ Start.ledger st db})
  (run:J.draw -> N.quantum Ep.local c.side (min offered (B.length c.pending)) cap)
  (v:J.draw{run v == Mixed.issue src ticks ep (min offered (B.length c.pending)) cap v}) :
  Lemma (let left v = J.advance b k id offered cap st c (run v) in
    let right = J.endpoint f db (Hello.builder (Hello.header_of ep.conn)) (SH.ready ep.conn && Flight.probe f peer) (SH.send_room ep.conn) cap ticks in
    history j limit p parse f st (N.Drive id offered cap) db peer (mark f peer db (shares st) left right v)) =
  let av = min offered (B.length c.pending) in let input:B.bytes_of_len av = B.take av c.pending in
  let q = run v in let u = J.advance b k id offered cap st c q in
  let tick:Tick.tick Ep.local = Tick.Ran id c input cap (min b.per_drive st.world.work_left) q in
  let build = Hello.builder (Hello.header_of ep.conn) in
  Flight.probe_reply src ticks ep av cap f peer build v;
  Peer.native_issuance src ticks ep av cap limit p parse f db peer v;
  J.widen f db (shares st) v;
  let after:DB.state = match v with | None -> db | Some m -> Ex.written f (Flight.exponent m) db in
  (match v with | None | Some _ -> ());
  assert (db.stores == after.stores);
  Ext.same_stores db after; TLS.CoreProvenance.same_stores p 0 db after;
  assert (q.milestones == []);
  assert (q.draws == [(128,Some? v)]);
  assert (u.world.rng == FStar.List.Tot.append st.world.rng q.draws);
  Start.grow st u tick db after;
  assert (Mon.event_of tick == Mon.Idle);
  assert (u.world.public_log == (N.Drive id offered cap,N.Output q.emitted q.outcome)::st.world.public_log);
  let ready = SH.ready ep.conn && Flight.probe f peer in let room = SH.send_room ep.conn in
  match v with | None -> () | Some m ->
  Flight.sizes m;
  let receipt = Flight.finish build ready room cap ticks (FStar.Seq.slice m 0 32)
    (Atlas.KeySchedule.DH.encode (f.public (Flight.exponent m))) in
  if not (Flight.probe_mismatch f peer v) then (
    assert (receipt == Flight.native src ticks ep av cap v);
    assert (receipt.reply == N.Output q.emitted q.outcome);
    match receipt.issued with | None | Some _ -> ())
#pop-options

let coupling (l:D.dist (T.state Ep.local)) (r:D.dist J.end_of_turn) (ok:sample -> prop) (price probe:real) =
  exists (law:D.dist sample). D.map native law == l /\ D.equivalent #J.end_of_turn (D.map core law) r /\
    D.supported law ok /\ D.probability law hit <=. price /\ D.probability law mismatch == probe

private let join (f:X.functions) (peer:TLS13.Crypto.Spec.x25519_public) (db:DB.state) (xs:list nat)
  (left:J.draw -> T.state Ep.local) (right:J.draw -> J.end_of_turn) (d:D.dist J.draw)
  (l:D.dist (T.state Ep.local)) (r:D.dist J.end_of_turn) (ok:sample -> prop) :
  Lemma (requires D.map left d == l /\ D.equivalent #J.end_of_turn (D.map right d) r /\
    (forall v. ok (mark f peer db xs left right v)) /\ D.probability d (J.guarded_hit f db xs) <=. J.guarded_risk f db xs)
    (ensures coupling l r ok (J.guarded_risk f db xs) (D.probability d (Flight.probe_mismatch f peer))) =
  [@@FStar.Attributes.inline_let_vc] let tagged = mark f peer db xs left right in
  D.supported_all d (fun v -> ok (tagged v)); D.supported_map d tagged ok;
  marginals f peer db xs left right d;
  introduce exists (law:D.dist sample). D.map native law == l /\ D.equivalent #J.end_of_turn (D.map core law) r /\
    D.supported law ok /\ D.probability law hit <=. J.guarded_risk f db xs /\ D.probability law mismatch == D.probability d (Flight.probe_mismatch f peer)
    with (D.map tagged d) and ()

// The mark, including the refresh draw, lives only in the joint proof.
// Neither projection conditions on a clean receipt.
let refresh (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:U.provisioning count) (bs:list (A.binding keys)) (f:End.parameters pub time n) (clock:FStar.SizeT.t)
  (tail:N.kernel Ep.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (b:N.limits) (id offered cap:nat) (st:T.state Ep.local{cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:Pair.cell st id) (src:Auth.source) (ticks:pos) (ep:Mixed.endpoint src ticks{ep == c.local /\ F.selected (A.directory bs) ep})
  (peer:TLS13.Crypto.Spec.x25519_public{Hello.peer_selected ep.conn peer /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (j limit:nat) (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p}) (parse:TLS.Check.transcript)
  (db:DB.state{S.valid p db /\ Atlas.KeySchedule.ActiveSharedDH.roots db /\ Start.ledger st db}) :
  Lemma (let k = End.kernel keys bs f clock tail () in let act = N.Drive id offered cap in
    let h = st.world.rng in let d = RNG.ideal_source f.policy (St.representative h) 128 in
    let build = Hello.builder (Hello.header_of ep.conn) in let ready = SH.ready ep.conn && Flight.probe f.x peer in
    let turn = Flight.turn (f.policy h 128) build ready (SH.send_room ep.conn) cap ticks in
    coupling (T.step b k st act) (E.run turn (Focus.step p f.x parse) db)
      (related j limit p parse f.x st act db peer) (J.guarded_risk f.x db (shares st)) (D.probability #J.draw d (Flight.probe_mismatch f.x peer))) =
  [@@FStar.Attributes.inline_let_vc] let k = End.kernel keys bs f clock tail () in
  [@@FStar.Attributes.inline_let_vc] let act = N.Drive id offered cap in
  [@@FStar.Attributes.inline_let_vc] let av = min offered (B.length c.pending) in
  [@@FStar.Attributes.inline_let_vc] let h = st.world.rng in
  [@@FStar.Attributes.inline_let_vc] let d = RNG.ideal_source f.policy (St.representative h) 128 in
  [@@FStar.Attributes.inline_let_vc] let run = F.emit (A.directory bs) f.hello f.x f.p256 ep av cap in
  [@@FStar.Attributes.inline_let_vc] let build = Hello.builder (Hello.header_of ep.conn) in
  [@@FStar.Attributes.inline_let_vc] let ready = SH.ready ep.conn && Flight.probe f.x peer in
  [@@FStar.Attributes.inline_let_vc] let turn = Flight.turn (f.policy h 128) build ready (SH.send_room ep.conn) cap ticks in
  [@@FStar.Attributes.inline_let_vc] let left v = J.advance b k id offered cap st c (run v) in
  [@@FStar.Attributes.inline_let_vc] let right = J.endpoint f.x db build ready (SH.send_room ep.conn) cap ticks in
  [@@FStar.Attributes.inline_let_vc] let ok = related j limit p parse f.x st act db peer in
  [@@FStar.Attributes.inline_let_vc] let tagged = mark f.x peer db (shares st) left right in
  let each (v:J.draw) : Lemma (ok (tagged v)) =
    Atlas.KeySchedule.ActiveClassicalPreplay.equal_draw (A.directory bs) f.hello f.x f.p256 src ticks ep av cap v;
    slots f.x db build ready (SH.send_room ep.conn) cap ticks v;
    drawn f.x db build ready (SH.send_room ep.conn) cap ticks (tagged v);
    reveal_opaque (`%drawn_hit) (drawn_hit f.x db st (tagged v));
    leaf b k id offered cap st c src ticks ep f.x peer j limit p parse db run v in
  FStar.Classical.forall_intro each;
  Cut.arbitrary_peer_cut keys bs f clock tail () b id offered cap st c src ticks ep peer p parse db;
  J.marginal p parse f.x db (RNG.ideal_source f.policy) f.policy (St.representative h) build ready (SH.send_room ep.conn) cap ticks;
  J.attempted_guard f.x db (shares st) (RNG.ideal_source f.policy) f.policy (St.representative h);
  join f.x peer db (shares st) left right d (T.step b k st act) (E.run turn (Focus.step p f.x parse) db) ok

module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module O = SSProve.Oracle
module Core = TLS.Core
module Answer = Atlas.KeySchedule.Adaptive
module DH = Atlas.KeySchedule.DH
module Route = Atlas.KeySchedule.ActivePairPrivateGenerate
module Nodes = Atlas.KeySchedule.NoPSKExecution
module Roots = Atlas.KeySchedule.ActiveSharedDH

let read_turn (#a:Type0) (parse:TLS.Check.transcript) (limit:nat) (peer:TLS13.Crypto.Spec.x25519_public)
  (finish:Flight.receipt -> option (Answer.answer & Answer.answer) -> Tot a) =
  Peer.route parse limit (DH.encode peer) (fun receipt c s -> O.Ret (finish receipt (Some (c,s))))
    (fun receipt -> O.Ret (finish receipt None))

let routed (#a:Type0) (parse:TLS.Check.transcript) (limit:nat) (peer:TLS13.Crypto.Spec.x25519_public)
  (y:nat) (raw:B.bytes{B.length raw <= limit /\ Route.matches parse (DH.encode peer) y (Atlas.KeySchedule.Encoding.from_bytes raw)})
  (receipt:Flight.receipt{receipt.issued == Some (y,raw)})
  (finish:Flight.receipt -> option (Answer.answer & Answer.answer) -> Tot a) :
  Lemma (let x = DH.encode peer in let msg = Atlas.KeySchedule.Encoding.from_bytes raw in
    read_turn parse limit peer finish receipt == Peer.program x y (Nodes.make_nodes x y msg msg)
      (fun c s -> O.Ret (finish receipt (Some (c,s))))) =
  [@@FStar.Attributes.inline_let_vc] let x = DH.encode peer in
  [@@FStar.Attributes.inline_let_vc] let k (c t:Answer.answer) : Peer.code a = O.Ret (finish receipt (Some (c,t))) in
  assert (read_turn parse limit peer finish receipt ==
    (match receipt.issued with | None -> O.Ret (finish receipt None) | Some (pk,bytes) ->
      let m = Atlas.KeySchedule.Encoding.from_bytes bytes in
      if B.length bytes <= limit && Route.matches parse x pk m then Peer.program x pk (Nodes.make_nodes x pk m m) k
      else O.Ret (finish receipt None))) by (FStar.Tactics.trefl ())

let read_state (#a:Type0) (p:TLS.Crypto.primitives) (before:DB.state) (out:E.result (a & DB.state)) =
  match out with | E.Win -> False | E.Normal (_,u) ->
    S.valid p u /\ Ext.extends before u /\ u.exponents == before.exponents

let replies (p:TLS.Crypto.primitives) (r:Nodes.nodes) (s:DB.state) (x:nat)
  (key:TLS13.Crypto.Spec.x25519_shared_secret) (raw:B.bytes) =
  let m = Atlas.KeySchedule.Derivations.atlas key raw raw in let bit = Some? (s.exponents x) in
  let ans = Atlas.KeySchedule.AdaptiveExecution.answer in let addr = Atlas.KeySchedule.Plan.address in
  ans (addr r.client_handshake) (Atlas.KeySchedule.ActiveAppPeerHandshake.stored m.client_handshake bit),
  ans (addr r.server_handshake) (Atlas.KeySchedule.ActiveAppPeerHandshake.stored m.server_handshake bit)

let clean_read (#a:Type0) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (limit:nat) (peer:TLS13.Crypto.Spec.x25519_public) (y:nat) (raw:B.bytes{B.length raw <= limit /\
    Route.matches parse (DH.encode peer) y (Atlas.KeySchedule.Encoding.from_bytes raw)})
  (receipt:Flight.receipt{receipt.issued == Some (y,raw)}) (key:TLS13.Crypto.Spec.x25519_shared_secret)
  (s u:DB.state{Peer.readback p parse f s u (DH.encode peer) y key raw})
  (finish:Flight.receipt -> option (Answer.answer & Answer.answer) -> Tot a) :
  Lemma (let x = DH.encode peer in let msg = Atlas.KeySchedule.Encoding.from_bytes raw in
    let r = Nodes.make_nodes x y msg msg in
    E.run (read_turn parse limit peer finish receipt) (Focus.step p f parse) s ==
      D.Return (E.Normal (finish receipt (Some (replies p r s x key raw)),u))) =
  let x = DH.encode peer in let msg = Atlas.KeySchedule.Encoding.from_bytes raw in let r = Nodes.make_nodes x y msg msg in
  let step = Focus.step p f parse in
  [@@FStar.Attributes.inline_let_vc] let k (c t:Answer.answer) : Peer.code a = O.Ret (finish receipt (Some (c,t))) in
  let c,t = replies p r s x key raw in
  routed parse limit peer y raw receipt finish;
  assert (read_turn parse limit peer finish receipt == Peer.program x y r k);
  assert (E.run (Peer.program x y r k) step s == E.run (k c t) step u)

let full_read (#a:Type0) (j limit:nat) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (st:T.state Ep.local) (act:N.action) (db:DB.state{Roots.roots db}) (peer:TLS13.Crypto.Spec.x25519_public)
  (finish:Flight.receipt -> option (Answer.answer & Answer.answer) -> Tot a)
  (z:sample{related j limit p parse f st act db peer z}) :
  Lemma (match z.core with | E.Win -> True | E.Normal (receipt,s) ->
    let d = E.run (read_turn parse limit peer finish receipt) (Focus.step p f parse) s in
    D.mass #(E.result (a & DB.state)) d == 1.0R /\ D.supported d (read_state p s)) =
  match z.core with | E.Win -> () | E.Normal (receipt,s) ->
  Ext.same_stores s s;
  match receipt.issued with | None -> () | Some (y,raw) ->
  let x = DH.encode peer in let msg = Atlas.KeySchedule.Encoding.from_bytes raw in
  if B.length raw <= limit && Route.matches parse x y msg then (
    routed parse limit peer y raw receipt finish;
    let zero = Atlas.KeySchedule.ActiveAppPeerHandshake.stored (TLS.Secrets.zeros 256) false in
    Ext.lookup db s (TLS.Handles.name_of TLS.Handles.ZeroSalt) TLS.Handles.ZeroSalt
      (Atlas.KeySchedule.ActiveAppPeerHandshake.stored [false] false);
    Ext.lookup db s (TLS.Handles.name_of (TLS.Handles.NoPSK TLS.Types.SHA256)) (TLS.Handles.NoPSK TLS.Types.SHA256) zero;
    Ext.lookup db s (TLS.Handles.name_of (TLS.Handles.ZeroIKM TLS.Types.SHA256)) (TLS.Handles.ZeroIKM TLS.Types.SHA256) zero;
    eliminate exists (seed:TLS13.Crypto.Spec.x25519_private). y == DH.encode (f.public seed) /\
      s.exponents y == Some (DH.encode seed) with (
      let u,c,t = Peer.resident p parse f seed peer msg s in
      let step = Focus.step p f parse in let r = Nodes.make_nodes x y msg msg in
      [@@FStar.Attributes.inline_let_vc] let k (c t:Answer.answer) : Peer.code a = O.Ret (finish receipt (Some (c,t))) in
      let answer = Atlas.KeySchedule.AdaptiveExecution.answer in let addr = Atlas.KeySchedule.Plan.address in
      assert (Peer.executes step s u x y r c t);
      assert (E.run (Peer.program x y r k) step s ==
        E.run (k (answer (addr r.client_handshake) c) (answer (addr r.server_handshake) t)) step u);
      assert (read_turn parse limit peer finish receipt == Peer.program x y r k)))

// Retain the sampled native quantum and its marks across the checked suffix.
// In particular the suffix is evaluated on exceptional receipts too.
unfold type resumed (a:Type0) = sample & E.result (a & DB.state)
let attach (#a:Type0) (z:sample) (out:E.result (a & DB.state)) : resumed a = z,out
let suffix (#a:Type0) (next:Flight.receipt -> Peer.code a) (step:E.handler Core.request Core.response DB.state) (z:sample) =
  match z.core with | E.Win -> D.Return (attach z E.Win)
  | E.Normal (receipt,s) -> D.map (attach z) (E.run (next receipt) step s)

let core_suffix (#a:Type0) (next:Flight.receipt -> Peer.code a) (step:E.handler Core.request Core.response DB.state)
  (z:sample) (test:E.result (a & DB.state) -> Tot real) :
  Lemma (D.expect (suffix next step z) (fun r -> test (snd r)) == Bind.scored next step test z.core) =
  match z.core with | E.Win -> () | E.Normal (v,s) ->
    assert (Bind.scored next step test (E.Normal (v,s)) == D.expect (E.run (next v) step s) test) by (FStar.Tactics.trefl ());
    D.expect_map_as #(E.result (a & DB.state)) #(resumed a) (E.run (next v) step s) (attach z) (fun r -> test (snd r)) test

let native_suffix (#a:Type0) (next:Flight.receipt -> Peer.code a) (step:E.handler Core.request Core.response DB.state)
  (z:sample) (test:sample -> Tot real) :
  Lemma (requires (match z.core with | E.Win -> True | E.Normal (v,s) -> D.mass #(E.result (a & DB.state)) (E.run (next v) step s) == 1.0R))
    (ensures D.expect (suffix next step z) (fun r -> test (fst r)) == test z) =
  match z.core with | E.Win -> () | E.Normal (v,s) ->
    [@@FStar.Attributes.inline_let_vc] let d = E.run (next v) step s in
    D.expect_map_as #(E.result (a & DB.state)) #(resumed a) d (attach z) (fun r -> test (fst r)) (fun _ -> test z);
    Atlas.KeySchedule.EntropyFactor.constant #(E.result (a & DB.state)) d (test z)

let continue (#a:Type0) (law:D.dist sample) (turn:Peer.code Flight.receipt)
  (next:Flight.receipt -> Peer.code a) (step:E.handler Core.request Core.response DB.state) (s:DB.state)
  (native_test:sample -> Tot real) (core_test:E.result (a & DB.state) -> Tot real) :
  Lemma (requires D.equivalent #J.end_of_turn (D.map core law) (E.run turn step s) /\
    D.supported law (fun z -> match z.core with | E.Win -> True | E.Normal (v,db) -> D.mass #(E.result (a & DB.state)) (E.run (next v) step db) == 1.0R))
    (ensures (let both = D.bind law (suffix next step) in
      D.expect both (fun r -> native_test (fst r)) == D.expect law native_test /\
      D.expect both (fun r -> core_test (snd r)) == D.expect (E.run (O.bind turn next) step s) core_test)) =
  [@@FStar.Attributes.inline_let_vc] let k = suffix next step in
  [@@FStar.Attributes.inline_let_vc] let l (r:resumed a) = native_test (fst r) in
  [@@FStar.Attributes.inline_let_vc] let r (v:resumed a) = core_test (snd v) in
  [@@FStar.Attributes.inline_let_vc] let score = Bind.scored next step core_test in
  [@@FStar.Attributes.inline_let_vc] let ok (z:sample) = match z.core with | E.Win -> True | E.Normal (v,db) -> D.mass #(E.result (a & DB.state)) (E.run (next v) step db) == 1.0R in
  let each (z:sample) : Lemma (ok z ==> D.expect (k z) l == native_test z) =
    if ok z then native_suffix next step z native_test in
  FStar.Classical.forall_intro each; D.supported_mono law ok (fun z -> D.expect (k z) l == native_test z);
  D.expect_bind law k l; D.expect_supported_ext law (fun z -> D.expect (k z) l) native_test;
  FStar.Classical.forall_intro (fun z -> core_suffix next step z core_test);
  calc (==) {
    D.expect (D.bind law k) r;
    == { D.expect_bind law k r } D.expect law (fun z -> D.expect (k z) r);
    == { D.expect_ext law (fun z -> D.expect (k z) r) (fun z -> score (core z)) } D.expect law (fun z -> score (core z));
    == { D.expect_map_as #sample #J.end_of_turn law core score (fun z -> score (core z)) } D.expect #J.end_of_turn (D.map core law) score;
    == { eliminate forall (g:J.end_of_turn -> Tot real). D.expect #J.end_of_turn (D.map core law) g == D.expect #J.end_of_turn (E.run turn step s) g with score }
      D.expect #J.end_of_turn (E.run turn step s) score;
    == { Bind.bound_run turn next step s core_test } D.expect (E.run (O.bind turn next) step s) core_test;
  }

let continue_read (#a:Type0) (j limit:nat) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (st:T.state Ep.local) (act:N.action) (db:DB.state{Roots.roots db}) (peer:TLS13.Crypto.Spec.x25519_public)
  (finish:Flight.receipt -> option (Answer.answer & Answer.answer) -> Tot a) (turn:Peer.code Flight.receipt)
  (law:D.dist sample{D.supported law (related j limit p parse f st act db peer) /\
    D.equivalent #J.end_of_turn (D.map core law) (E.run turn (Focus.step p f parse) db)})
  (native_test:sample -> Tot real) (core_test:E.result (a & DB.state) -> Tot real) :
  Lemma (let next = read_turn parse limit peer finish in let step = Focus.step p f parse in
    let both = D.bind law (suffix next step) in
    D.expect both (fun r -> native_test (fst r)) == D.expect law native_test /\
    D.expect both (fun r -> core_test (snd r)) == D.expect (E.run (O.bind turn next) step db) core_test) =
  let ok = related j limit p parse f st act db peer in
  let next = read_turn parse limit peer finish in let step = Focus.step p f parse in
  let full (z:sample) = match z.core with | E.Win -> True | E.Normal (v,s) ->
    D.mass #(E.result (a & DB.state)) (E.run (next v) step s) == 1.0R in
  let each (z:sample) : Lemma (ok z ==> full z) = if ok z then full_read j limit p parse f st act db peer finish z in
  FStar.Classical.forall_intro each; D.supported_mono law ok full;
  continue law turn next step db native_test core_test

module Ref = Atlas.KeySchedule.ActiveFocusedRefresh

// A successful RNG draw need not issue a ServerHello. Update the policy
// history at the RNG branch, rather than trying to infer it from the reply.
let record_draw (h:N.rng_history) (ok:bool) = FStar.List.Tot.append h [(128,ok)]
type resume (a:Type0) = N.rng_history -> Flight.receipt -> option (Answer.answer & Answer.answer) -> Tot a

let on_draw (#a:Type0) (h:N.rng_history) (parse:TLS.Check.transcript) (limit:nat) (peer:TLS13.Crypto.Spec.x25519_public)
  (build:Flight.builder) (ready room:bool) (cap:nat) (ticks:pos) (finish:resume a) : Ref.next a =
  fun r pk _ -> read_turn parse limit peer (finish (record_draw h true)) (Flight.finish build ready room cap ticks r pk)

let clocked (#a:Type0) (policy:RNG.failure_policy) (h:N.rng_history) (parse:TLS.Check.transcript) (limit:nat)
  (peer:TLS13.Crypto.Spec.x25519_public) (build:Flight.builder) (ready room:bool) (cap:nat) (ticks:pos)
  (finish:resume a) : Peer.code a =
  Ref.refresh (policy h 128) (O.Ret (finish (record_draw h false) Flight.failed None))
    (on_draw h parse limit peer build ready room cap ticks finish)

let clocked_joint (#a:Type0) (h:N.rng_history) (parse:TLS.Check.transcript) (limit:nat)
  (peer:TLS13.Crypto.Spec.x25519_public) (finish:resume a) (step:E.handler Core.request Core.response DB.state)
  (z:sample) =
  suffix (read_turn parse limit peer (finish (record_draw h (Some? z.draw)))) step z

let clocked_law (#a:Type0) (h:N.rng_history) (parse:TLS.Check.transcript) (limit:nat)
  (peer:TLS13.Crypto.Spec.x25519_public) (finish:resume a) (step:E.handler Core.request Core.response DB.state)
  (d:D.dist sample) : D.dist (resumed a) = D.bind d (clocked_joint h parse limit peer finish step)

let clocked_core (#a:Type0) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions) (db:DB.state) (xs:list nat)
  (policy:RNG.failure_policy) (h:N.rng_history) (limit:nat) (peer:TLS13.Crypto.Spec.x25519_public)
  (build:Flight.builder) (ready room:bool) (cap:nat) (ticks:pos) (finish:resume a)
  (left:J.draw -> T.state Ep.local) (test:E.result (a & DB.state) -> Tot real) :
  Lemma (let step = Focus.step p f parse in let d = RNG.ideal_source policy (St.representative h) 128 in
    let tag = mark f peer db xs left (J.endpoint f db build ready room cap ticks) in
    D.expect #(resumed a) (D.bind #sample #(resumed a) (D.map #J.draw #sample tag d) (clocked_joint h parse limit peer finish step)) (fun r -> test (snd r)) ==
      D.expect (E.run (clocked policy h parse limit peer build ready room cap ticks finish) step db) test) =
  [@@FStar.Attributes.inline_let_vc] let step = Focus.step p f parse in
  [@@FStar.Attributes.inline_let_vc] let d = RNG.ideal_source policy (St.representative h) 128 in
  [@@FStar.Attributes.inline_let_vc] let tag = mark f peer db xs left (J.endpoint f db build ready room cap ticks) in
  [@@FStar.Attributes.inline_let_vc] let k = clocked_joint h parse limit peer finish step in
  [@@FStar.Attributes.inline_let_vc] let obs (r:resumed a) = test (snd r) in
  let fail:Peer.code a = O.Ret (finish (record_draw h false) Flight.failed None) in
  let cont = on_draw h parse limit peer build ready room cap ticks finish in
  let value = Ref.draw_value p f parse db fail cont test in
  let each (v:J.draw) : Lemma (D.expect (k (tag v)) obs == value v) =
    let next = read_turn parse limit peer (finish (record_draw h (Some? v))) in
    core_suffix next step (tag v) test;
    match v with | None | Some _ -> () in
  FStar.Classical.forall_intro each;
  D.expect_bind (D.map #J.draw #sample tag d) k obs;
  D.expect_map_as #J.draw #sample d tag (fun z -> D.expect (k z) obs) value;
  Ref.measured p f parse db (RNG.ideal_source policy) policy (St.representative h) fail cont test;
  assert (clocked policy h parse limit peer build ready room cap ticks finish == Ref.refresh (policy h 128) fail cont);
  assert (D.expect #J.draw d value == D.expect (E.run (Ref.refresh (policy h 128) fail cont) step db) test);
  assert (D.expect (D.bind (D.map #J.draw #sample tag d) k) obs == D.expect #J.draw d value)

let clocked_native (#a:Type0) (j limit:nat) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (st:T.state Ep.local) (act:N.action) (db:DB.state{Roots.roots db}) (peer:TLS13.Crypto.Spec.x25519_public)
  (finish:resume a) (law:D.dist sample{D.supported law (related j limit p parse f st act db peer)})
  (test:sample -> Tot real) :
  Lemma (let next = clocked_joint st.world.rng parse limit peer finish (Focus.step p f parse) in
    D.expect (D.bind law next) (fun r -> test (fst r)) == D.expect law test) =
  let step = Focus.step p f parse in let h = st.world.rng in let ok = related j limit p parse f st act db peer in
  let k = clocked_joint h parse limit peer finish step in let obs (r:resumed a) = test (fst r) in
  let each (z:sample) : Lemma (ok z ==> D.expect (k z) obs == test z) =
    if ok z then (
      let done_ = finish (record_draw h (Some? z.draw)) in
      full_read j limit p parse f st act db peer done_ z;
      native_suffix (read_turn parse limit peer done_) step z test) in
  FStar.Classical.forall_intro each; D.supported_mono law ok (fun z -> D.expect (k z) obs == test z);
  D.expect_bind law k obs; D.expect_supported_ext law (fun z -> D.expect (k z) obs) test

let read_post (#a:Type0) (p:TLS.Crypto.primitives) (f:X.functions) (before:DB.state) (r:resumed a) =
  let z,out = r in match out with | E.Win -> False | E.Normal (_,after) ->
    S.valid p after /\ Ext.extends before after /\ Start.preserves_slots f before after /\ Start.ledger z.native after

let observed_read (#a:Type0) (limit:nat) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (peer:TLS13.Crypto.Spec.x25519_public) (finish:resume a) (r:resumed a) =
  let z,out = r in match z.core,out with | E.Normal (receipt,s),E.Normal (value,u) ->
    let h = z.native.world.rng in let x = DH.encode peer in
    (match receipt.Flight.issued with | None -> value == finish h receipt None /\ u == s | Some (y,raw) ->
      let msg = Atlas.KeySchedule.Encoding.from_bytes raw in
      if B.length raw <= limit && Route.matches parse x y msg then
        (not z.prior_hit /\ not z.mismatch ==> exists material key.
          z.draw == Some material /\ f.shared (Flight.exponent material) peer == Some key /\
          Peer.readback p parse f s u x y key raw /\
          value == finish h receipt (Some (replies p (Nodes.make_nodes x y msg msg) s x key raw)))
      else value == finish h receipt None /\ u == s)
    | _,_ -> False

#push-options "--z3rlimit 40"
let observe_leaf (#a:Type0) (j limit:nat) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (st:T.state Ep.local) (act:N.action) (db:DB.state{Roots.roots db}) (peer:TLS13.Crypto.Spec.x25519_public)
  (finish:resume a) (z:sample{related j limit p parse f st act db peer z}) :
  Lemma (D.supported (clocked_joint st.world.rng parse limit peer finish (Focus.step p f parse) z)
    (observed_read limit p parse f peer finish)) =
  match z.core with | E.Win -> false_elim () | E.Normal (receipt,s) ->
  [@@FStar.Attributes.inline_let_vc] let h = record_draw st.world.rng (Some? z.draw) in assert (z.native.world.rng == h);
  [@@FStar.Attributes.inline_let_vc] let done_ = finish h in
  [@@FStar.Attributes.inline_let_vc] let step = Focus.step p f parse in
  [@@FStar.Attributes.inline_let_vc] let x = DH.encode peer in
  [@@FStar.Attributes.inline_let_vc] let d = E.run (read_turn parse limit peer done_ receipt) step s in
  [@@FStar.Attributes.inline_let_vc] let post = observed_read limit p parse f peer finish in
  (match receipt.issued with | None -> () | Some (y,raw) ->
    let msg = Atlas.KeySchedule.Encoding.from_bytes raw in
    if B.length raw <= limit && Route.matches parse x y msg then (
      if z.prior_hit || z.mismatch then (
        full_read j limit p parse f st act db peer done_ z;
        let one (out:E.result (a & DB.state)) : Lemma (read_state p s out ==> post (attach z out)) =
          match out with | E.Win -> () | E.Normal (value,u) ->
            assert (post (attach z (E.Normal (value,u)))) by
              (FStar.Tactics.norm [delta_only [`%observed_read;`%attach;`%fst;`%snd];iota;zeta]; FStar.Tactics.smt ()) in
        FStar.Classical.forall_intro one;
        D.supported_mono d (read_state p s) (fun out -> post (attach z out)))
      else (
        eliminate exists (v:B.bytes_of_len 128) (key:TLS13.Crypto.Spec.x25519_shared_secret) (u:DB.state).
          z.draw == Some v /\ f.shared (Flight.exponent v) peer == Some key /\ Peer.readback p parse f s u x y key raw with (
          clean_read p parse f limit peer y raw receipt key s u done_;
          let value = done_ receipt (Some (replies p (Nodes.make_nodes x y msg msg) s x key raw)) in
          assert (d == D.Return (E.Normal (value,u)));
          introduce exists (m:B.bytes_of_len 128) (dh:TLS13.Crypto.Spec.x25519_shared_secret).
            z.draw == Some m /\ f.shared (Flight.exponent m) peer == Some dh /\
            Peer.readback p parse f s u x y dh raw /\
            value == finish z.native.world.rng receipt (Some (replies p (Nodes.make_nodes x y msg msg) s x dh raw))
            with v key and ();
          assert (post (attach z (E.Normal (value,u)))) by
            (FStar.Tactics.norm [delta_only [`%observed_read;`%attach;`%fst;`%snd];iota;zeta]; FStar.Tactics.smt ());
          assert (D.supported d (fun out -> post (attach z out)))))));
  D.supported_map d (attach z) post
#pop-options

let clocked_supported (#a:Type0) (j limit:nat) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (st:T.state Ep.local) (act:N.action) (db:DB.state{Roots.roots db}) (peer:TLS13.Crypto.Spec.x25519_public)
  (finish:resume a) (law:D.dist sample{D.supported law (related j limit p parse f st act db peer)}) :
  Lemma (let both = clocked_law st.world.rng parse limit peer finish (Focus.step p f parse) law in
    D.supported both (read_post p f db) /\ D.supported both (observed_read limit p parse f peer finish)) =
  let ok = related j limit p parse f st act db peer in let h = st.world.rng in let step = Focus.step p f parse in
  let k = clocked_joint h parse limit peer finish step in let post = read_post #a p f db in
  let each (z:sample) : Lemma (ok z ==> D.supported (k z) post) =
    if ok z then match z.core with | E.Win -> false_elim () | E.Normal (receipt,s) ->
    let done_ = finish (record_draw h (Some? z.draw)) in let next = read_turn parse limit peer done_ in
    let d = E.run (next receipt) step s in
    full_read j limit p parse f st act db peer done_ z;
    let point (out:E.result (a & DB.state)) : Lemma (read_state p s out ==> post (attach z out)) =
      if read_state p s out then match out with | E.Win -> false_elim () | E.Normal (_,u) ->
      Ext.transitive db s u;
      let tracked = Atlas.KeySchedule.ActiveAppShareOrigin.policy Ep.project z.native in
      let keep (v:N.agreement) : Lemma (tracked v /\ Tick.produced v z.native.past ==>
        Atlas.KeySchedule.ActiveAppCoreTest.real_rows v u) =
        if tracked v && Tick.produced v z.native.past then (
          let c,t = Atlas.KeySchedule.ActiveAppOutputChallenge.addresses v in
          Ext.lookup s u TLS.Types.CAT c {TLS.Store.value=Atlas.KeySchedule.Encoding.encode v.app.client_app;honest=true};
          Ext.lookup s u TLS.Types.SAT t {TLS.Store.value=Atlas.KeySchedule.Encoding.encode v.app.server_app;honest=true}) in
      FStar.Classical.forall_intro keep in
    FStar.Classical.forall_intro point;
    D.supported_mono d (read_state p s) (fun out -> post (attach z out)); D.supported_map d (attach z) post in
  FStar.Classical.forall_intro each; D.supported_mono law ok (fun z -> D.supported (k z) post);
  D.supported_bind law k post;
  let obs = observed_read limit p parse f peer finish in
  let observe (z:sample) : Lemma (ok z ==> D.supported (k z) obs) =
    if ok z then observe_leaf j limit p parse f st act db peer finish z in
  FStar.Classical.forall_intro observe; D.supported_mono law ok (fun z -> D.supported (k z) obs);
  D.supported_bind law k obs

let pre_read (#a:Type0) (b:N.limits) (j limit:nat) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript)
  (f:X.functions) (st:T.state Ep.local) (act:N.action) (db:DB.state) (peer:TLS13.Crypto.Spec.x25519_public)
  (r:resumed a) = related j limit p parse f st act db peer (fst r) /\ scheduled b st act (fst r)

let refresh_draw (#a:Type0) (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat)
  (dir:N.directory) (f:End.parameters pub time n) (b:N.limits) (kernel:N.kernel Ep.local)
  (id offered cap:nat) (st:T.state Ep.local{cap <= st.world.output_left}) (c:Pair.cell st id)
  (ep:Ep.local{F.selected dir ep}) (ticks:pos) (peer:TLS13.Crypto.Spec.x25519_public)
  (limit:nat) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:DB.state)
  (build:Flight.builder) (ready room:bool) (finish:resume a) : D.dist (resumed a) =
  let h = st.world.rng in let d = RNG.ideal_source f.policy (St.representative h) 128 in
  let run = F.emit dir f.hello f.x f.p256 ep (min offered (B.length c.pending)) cap in
  let left v = J.advance b kernel id offered cap st c (run v) in
  let tag = mark f.x peer db (shares st) left (J.endpoint f.x db build ready room cap ticks) in
  clocked_law h parse limit peer finish (Focus.step p f.x parse) (D.map #J.draw #sample tag d)

private let same_endpoint (f:X.functions) (s:DB.state) (g h:Flight.builder{forall r pk. g r pk == h r pk})
  (ready room:bool) (cap:nat) (ticks:pos) (v:J.draw) :
  Lemma (J.endpoint f s g ready room cap ticks v == J.endpoint f s h ready room cap ticks v) =
  match v with | None -> () | Some m ->
    let r = FStar.Seq.slice m 0 32 in let y = DH.encode (f.public (Flight.exponent m)) in
    assert (g r (DH.decode y) == h r (DH.decode y));
    assert (Flight.finish g ready room cap ticks r y == Flight.finish h ready room cap ticks r y)

let clocked_refresh (#a:Type0) (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:U.provisioning count) (bs:list (A.binding keys)) (f:End.parameters pub time n) (clock:FStar.SizeT.t)
  (tail:N.kernel Ep.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (b:N.limits) (id offered cap:nat) (st:T.state Ep.local{cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:Pair.cell st id) (src:Auth.source) (ticks:pos) (ep:Mixed.endpoint src ticks{ep == c.local /\ F.selected (A.directory bs) ep})
  (peer:TLS13.Crypto.Spec.x25519_public{Hello.peer_selected ep.conn peer /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (j limit:nat) (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p}) (parse:TLS.Check.transcript)
  (db:DB.state{S.valid p db /\ Roots.roots db /\ Start.ledger st db}) (finish:resume a)
  (build:Flight.builder{forall r k. build r k == Hello.produce (Hello.header_of ep.conn) r k})
  (native_test:T.state Ep.local -> Tot real) (core_test:E.result (a & DB.state) -> Tot real) :
  Lemma (let kernel = End.kernel keys bs f clock tail () in let act = N.Drive id offered cap in
    let h = st.world.rng in let d = RNG.ideal_source f.policy (St.representative h) 128 in
    let ready = SH.ready ep.conn && Flight.probe f.x peer in
    let room = SH.send_room ep.conn in let step = Focus.step p f.x parse in
    let law = refresh_draw (A.directory bs) f b kernel id offered cap st c ep ticks peer limit p parse db build ready room finish in
    D.expect law (fun r -> native_test (native (fst r))) == D.expect (T.step b kernel st act) native_test /\
    D.expect law (fun r -> core_test (snd r)) ==
      D.expect (E.run (clocked f.policy h parse limit peer build ready room cap ticks finish) step db) core_test /\
    D.probability law (fun r -> hit (fst r)) <=. J.guarded_risk f.x db (shares st) /\
    D.probability law (fun r -> mismatch (fst r)) == D.probability #J.draw d (Flight.probe_mismatch f.x peer) /\
    D.supported law (read_post p f.x db) /\ D.supported law (observed_read limit p parse f.x peer finish) /\
    D.supported law (pre_read b j limit p parse f.x st act db peer)) =
  [@@FStar.Attributes.inline_let_vc] let kernel = End.kernel keys bs f clock tail () in
  [@@FStar.Attributes.inline_let_vc] let act = N.Drive id offered cap in
  [@@FStar.Attributes.inline_let_vc] let h = st.world.rng in
  [@@FStar.Attributes.inline_let_vc] let d = RNG.ideal_source f.policy (St.representative h) 128 in
  [@@FStar.Attributes.inline_let_vc] let av = min offered (B.length c.pending) in
  [@@FStar.Attributes.inline_let_vc] let run = F.emit (A.directory bs) f.hello f.x f.p256 ep av cap in
  [@@FStar.Attributes.inline_let_vc] let ready = SH.ready ep.conn && Flight.probe f.x peer in
  [@@FStar.Attributes.inline_let_vc] let room = SH.send_room ep.conn in
  [@@FStar.Attributes.inline_let_vc] let left v = J.advance b kernel id offered cap st c (run v) in
  [@@FStar.Attributes.inline_let_vc] let right = J.endpoint f.x db build ready room cap ticks in
  [@@FStar.Attributes.inline_let_vc] let tag = mark f.x peer db (shares st) left right in
  [@@FStar.Attributes.inline_let_vc] let base = D.map #J.draw #sample tag d in
  let ok = related j limit p parse f.x st act db peer in
  let each (v:J.draw) : Lemma (ok (tag v)) =
    Atlas.KeySchedule.ActiveClassicalPreplay.equal_draw (A.directory bs) f.hello f.x f.p256 src ticks ep av cap v;
    let reference = Hello.builder (Hello.header_of ep.conn) in
    same_endpoint f.x db build reference ready room cap ticks v;
    slots f.x db build ready room cap ticks v;
    drawn f.x db build ready room cap ticks (tag v);
    reveal_opaque (`%drawn_hit) (drawn_hit f.x db st (tag v));
    leaf b kernel id offered cap st c src ticks ep f.x peer j limit p parse db run v in
  FStar.Classical.forall_intro each; D.supported_all #J.draw d (fun v -> ok (tag v)); D.supported_map #J.draw #sample d tag ok;
  [@@FStar.Attributes.inline_let_vc] let prior (z:sample) = ok z /\ scheduled b st act z in
  let sched (v:J.draw) : Lemma (prior (tag v)) = each v; schedule b kernel id offered cap st c (run v) in
  FStar.Classical.forall_intro sched; D.supported_all #J.draw d (fun v -> prior (tag v)); D.supported_map #J.draw #sample d tag prior;
  [@@FStar.Attributes.inline_let_vc] let step = Focus.step p f.x parse in
  [@@FStar.Attributes.inline_let_vc] let next = clocked_joint h parse limit peer finish step in
  [@@FStar.Attributes.inline_let_vc] let keep = pre_read #a b j limit p parse f.x st act db peer in
  assert (refresh_draw (A.directory bs) f b kernel id offered cap st c ep ticks peer limit p parse db build ready room finish ==
    clocked_law h parse limit peer finish step base) by (FStar.Tactics.trefl ());
  let kept (z:sample) : Lemma (prior z ==> D.supported (next z) keep) =
    if prior z then match z.core with | E.Win -> () | E.Normal (v,s) ->
      let done_ = finish (record_draw h (Some? z.draw)) in
      let sub = E.run (read_turn parse limit peer done_ v) step s in
      D.supported_all sub (fun out -> keep (attach z out)); D.supported_map sub (attach z) keep in
  FStar.Classical.forall_intro kept; D.supported_mono base prior (fun z -> D.supported (next z) keep);
  D.supported_bind base next keep;
  assert (D.supported (clocked_law h parse limit peer finish step base) keep);
  Cut.arbitrary_peer_cut keys bs f clock tail () b id offered cap st c src ticks ep peer p parse db;
  marginals f.x peer db (shares st) left right d;
  J.attempted_guard f.x db (shares st) (RNG.ideal_source f.policy) f.policy (St.representative h);
  clocked_native j limit p parse f.x st act db peer finish base (fun z -> native_test (native z));
  D.expect_map_as #sample #(T.state Ep.local) base native native_test (fun z -> native_test (native z));
  assert (D.map native base == T.step b kernel st act);
  clocked_native j limit p parse f.x st act db peer finish base (D.indicator hit);
  clocked_native j limit p parse f.x st act db peer finish base (D.indicator mismatch);
  clocked_supported j limit p parse f.x st act db peer finish base;
  clocked_core p parse f.x db (shares st) f.policy h limit peer build ready room cap ticks finish left core_test
