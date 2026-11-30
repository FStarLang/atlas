module Atlas.KeySchedule.ActiveAppSeedCells

// Every live client's stored startup scalar was issued by a tick of the
// native trace, so it is one of the scalars ActiveSeedTable keeps resident
// in Core. This holds on every scheduler tick, including other sessions'
// ticks, and transfers along reachable-cell matching.

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot
module SZ = FStar.SizeT
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Cut = Atlas.KeySchedule.ActiveCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module ST = Atlas.KeySchedule.ActiveSeedTable
module SO = Atlas.KeySchedule.ActiveStartupOrigin
module CP = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Pull = Atlas.KeySchedule.ActivePairStartupResidual
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Cells = Atlas.KeySchedule.ActiveAppReachableCells
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec

let scalar (ep:Ep.local) : option Cr.x25519_private =
  match SO.stored ep.conn with | Some v -> v.CS.start_client_key_share_private | None -> None

let cell_ok (ss:list Cr.x25519_private) (slot:option (N.cell Ep.local)) : prop =
  match slot with | None -> True | Some c ->
    CP.domain c.side c.local /\
    (c.side == N.Client ==> (match scalar c.local with | Some sk -> L.mem sk ss | None -> True))

let issued (st:T.state Ep.local) = ST.seeds (Proj.trace Ep.project st.past)

let tracks (st:T.state Ep.local) : prop = forall (id:N.sid). cell_ok (issued st) (st.world.at id)

let initial (st:T.state Ep.local) : Lemma (requires (forall id. st.world.at id == None)) (ensures tracks st) = ()

private let widen (ss ss':list Cr.x25519_private) (slot:option (N.cell Ep.local)) :
  Lemma (requires cell_ok ss slot /\ (forall sk. L.mem sk ss ==> L.mem sk ss')) (ensures cell_ok ss' slot) = ()

let transfer (x:T.state Ep.local{tracks x}) (y:T.state Ep.local{Cells.matches x y}) : Lemma (tracks y) =
  let one (id:N.sid) : Lemma (cell_ok (issued y) (y.world.at id)) = Cells.cell x y id in
  FStar.Classical.forall_intro one

// Kernel facts: fresh cells are in the domain and hold no startup.
let kernel_ok (k:N.kernel Ep.local) : prop =
  Guard.initializes CP.domain k /\ Guard.implements CP.domain k Ep.project Check.spec /\
  (forall name. SO.stored (k.init_client name).conn == None)

let kernel (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Guard.implements CP.domain tail Ep.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256}) :
  Lemma (kernel_ok (End.kernel keys bs f clock tail ())) =
  let k = End.kernel keys bs f clock tail () in
  Atlas.KeySchedule.ActiveClassicalClientProjection.projection keys bs f clock tail ();
  let one (name:TLS13.Types.hostname) : Lemma (SO.stored (k.init_client name).conn == None) =
    let cfg = TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time in
    assert (k.init_client name == Ep.initial_client cfg clock) in
  FStar.Classical.forall_intro one

private let born (k:N.kernel Ep.local{kernel_ok k}) (ss:list Cr.x25519_private) (v:N.cell Ep.local) :
  Lemma (requires Start.initial k v) (ensures cell_ok ss (Some v)) =
  eliminate exists name. Start.from k v name with (
    assert (Guard.initializes CP.domain k);
    assert (CP.domain v.side v.local);
    match v.side,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ -> assert (SO.stored (k.init_client name).conn == None)
    | N.Server,_ -> ())

private let quiet_world (k:N.kernel Ep.local{kernel_ok k}) (ss:list Cr.x25519_private) (w u:N.world Ep.local) :
  Lemma (requires (forall id. cell_ok ss (w.at id)) /\ Start.frame k w u) (ensures forall id. cell_ok ss (u.at id)) =
  let one (id:N.sid) : Lemma (cell_ok ss (u.at id)) =
    assert (Start.framed k w u id);
    match u.at id with | None -> () | Some v ->
      match w.at id with | None -> born k ss v | Some _ -> () in
  FStar.Classical.forall_intro one

private let quiet (b:N.limits) (k:N.kernel Ep.local{kernel_ok k}) (st:T.state Ep.local{tracks st})
  (a:N.action{not (T.enabled b st.world a)}) : Lemma (D.supported (T.step b k st a) tracks) =
  let w = st.world in let d = T.step b k st a in
  assert (d == T.quiet b k st a);
  let past (x:T.state Ep.local) : prop = x.past == Cut.Quiet (T.disclosure k a)::st.past in
  assert (D.supported d past);
  let fresh (i:N.sid) : Lemma (i >= w.next ==> w.at i == None) = assert (Chain.slot w st.past i) in
  FStar.Classical.forall_intro fresh;
  (match a with | N.Drive i _ _ -> (match w.at i with | None | Some _ -> ()) | _ -> ());
  Start.quiet_step b k w a;
  Pull.pull d (fun x -> x.T.world) (Start.frame k w);
  D.supported_conj d past (fun x -> Start.frame k w x.T.world);
  let close (x:T.state Ep.local) : Lemma (requires past x /\ Start.frame k w x.T.world) (ensures tracks x) =
    assert (issued x == issued st);
    quiet_world k (issued st) w x.world in
  FStar.Classical.forall_intro (FStar.Classical.move_requires close);
  D.supported_mono d (fun x -> past x /\ Start.frame k w x.T.world) tracks

private let driven_cell (st:T.state Ep.local{tracks st}) (i:N.sid) (c:N.cell Ep.local{st.world.at i == Some c})
  (cap:nat) (input:B.bytes) (fuel:nat) (q:N.quantum Ep.local c.side (B.length input) cap) (h:N.rng_history) :
  Lemma (requires CP.domain c.side q.local' /\
      Check.spec c.side (Ep.project c.local) h input cap fuel (Proj.quantum Ep.project q))
    (ensures (let t = Cut.Ran i c input cap fuel q in
      let ss = ST.seeds (Proj.trace Ep.project (t::st.past)) in
      CP.domain c.side q.local' /\ (forall sk. L.mem sk (issued st) ==> L.mem sk ss) /\
      (c.side == N.Client ==> (match scalar q.local' with | Some sk -> L.mem sk ss | None -> True)))) =
  let t = Cut.Ran i c input cap fuel q in
  let pt = Proj.tick Ep.project t in
  assert (Proj.trace Ep.project (t::st.past) == pt::Proj.trace Ep.project st.past);
  assert (cell_ok (issued st) (st.world.at i));
  assert (forall sk. L.mem sk (issued st) ==> L.mem sk (ST.seeds (pt::Proj.trace Ep.project st.past)));
  match c.side with
  | N.Server -> ()
  | N.Client ->
    if SO.stored c.local.conn <> SO.stored q.local'.conn then (
      SO.receipt c.local.conn (Proj.quantum Ep.project q);
      assert (SO.stored c.local.conn == None);
      assert (ST.cseed pt == scalar q.local'))
    else assert (scalar q.local' == scalar c.local)

private let drive (b:N.limits) (k:N.kernel Ep.local{kernel_ok k}) (st:T.state Ep.local{tracks st})
  (a:N.action{T.enabled b st.world a}) : Lemma (D.supported (T.step b k st a) tracks) =
  let w = st.world in
  let N.Drive i offered cap = a in
  let Some c = w.at i in
  let n = min offered (B.length c.pending) in let fuel = min b.per_drive w.work_left in
  let input = B.take n c.pending in
  assert (B.length input == n);
  T.driven_step b k st i offered cap c;
  let d = k.drive c.side c.local w.rng input cap fuel in
  assert (cell_ok (issued st) (w.at i));
  Guard.at CP.domain Ep.project Check.spec k c.side c.local w.rng input cap fuel;
  let one (q:N.quantum Ep.local c.side n cap) :
    Lemma (requires CP.domain c.side q.local' /\
        Check.spec c.side (Ep.project c.local) w.rng input cap fuel (Proj.quantum Ep.project q))
      (ensures D.supported (T.drive_result k st i c n cap fuel a q) tracks) =
    let x = T.driven k st i c n cap fuel a q in
    Chain.drive_table w i c n cap fuel q;
    assert (B.length input == n);
    driven_cell st i c cap input fuel q w.rng;
    let ss = issued x in
    assert (x.past == Cut.Ran i c input cap fuel q::st.past);
    let each (id:N.sid) : Lemma (cell_ok ss (x.world.at id)) =
      if id = i then () else widen (issued st) ss (w.at id) in
    FStar.Classical.forall_intro each in
  FStar.Classical.forall_intro (FStar.Classical.move_requires one);
  D.supported_mono d (fun q -> CP.domain c.side q.local' /\
    Check.spec c.side (Ep.project c.local) w.rng input cap fuel (Proj.quantum Ep.project q))
    (fun q -> D.supported (T.drive_result k st i c n cap fuel a q) tracks);
  D.supported_bind d (T.drive_result k st i c n cap fuel a) tracks

let round (b:N.limits) (k:N.kernel Ep.local{kernel_ok k}) (st:T.state Ep.local{tracks st}) (a:N.action) :
  Lemma (D.supported (T.step b k st a) tracks) =
  if T.enabled b st.world a then drive b k st a else quiet b k st a

// The invariant as callers carry it: opaque, so its quantifier stays out of
// unrelated proof contexts.
[@@"opaque_to_smt"] let held (st:T.state Ep.local) : prop = tracks st

let reveal (st:T.state Ep.local) : Lemma (held st <==> tracks st) = reveal_opaque (`%held) held

let held_initial (st:T.state Ep.local) : Lemma (requires (forall id. st.world.at id == None)) (ensures held st) =
  reveal st

let held_transfer (x:T.state Ep.local{held x}) (y:T.state Ep.local{Cells.matches x y}) : Lemma (held y) =
  reveal x; reveal y; transfer x y

let held_round (b:N.limits) (k:N.kernel Ep.local{kernel_ok k}) (st:T.state Ep.local{held st}) (a:N.action) :
  Lemma (D.supported (T.step b k st a) held) =
  reveal st; round b k st a;
  FStar.Classical.forall_intro reveal;
  D.supported_mono (T.step b k st a) tracks held
