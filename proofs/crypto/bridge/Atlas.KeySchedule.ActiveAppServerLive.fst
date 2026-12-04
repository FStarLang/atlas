module Atlas.KeySchedule.ActiveAppServerLive

// Live server sessions in their ingress phase (ActiveAppIngressReplay).
// Every ingress image is in one of four shapes: the fresh allocation, the
// probe, the ClientHello read, or a tick right after the ClientHello read
// (`hello_tick`). In the first three the next drive is the ingress
// transition; at a hello tick the session is selected for refresh, for
// refusal, or is apart (hybrid). These are facts about the verified server
// state machine on every attacker input.

module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Start = Atlas.KeySchedule.ActiveServerStartupInstance
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module HR = Atlas.KeySchedule.ActiveServerHelloRead
module RS = Atlas.KeySchedule.ActiveReadSchedule
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Refusal = Atlas.KeySchedule.ActiveServerRefreshRefusal
module Buf = Atlas.KeySchedule.ActiveClassicalFlight
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module AS = Atlas.KeySchedule.ActiveServerApartStable
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module B = TLS13.Bytes
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1"

let fresh (st:CS.connection_state) : bool =
  let hs = st.cs_model.model_handshake in
  None? hs.hs_client_hello && None? hs.hs_server_selection && None? hs.hs_keys.ks_shared_secret && None? hs.hs_server_hello

let hello_tick (x:E.local) : bool =
  match x.pc with
  | E.Server (K.Tick n) ->
    let hs = x.conn.cs_model.model_handshake in
    n > 0 && x.conn.cs_model.model_control = CS.ControlHandshaking CS.HsClientHelloReceived &&
    Some? hs.hs_client_hello && None? hs.hs_server_selection && None? hs.hs_keys.ks_shared_secret && None? hs.hs_server_hello
  | _ -> false

let shaped (x:E.local) : bool =
  Start.select x || (Start.awaits_hello x && fresh x.conn) || (Read.selected x && fresh x.conn) || hello_tick x

let shape (d:N.directory) (v:I.image) : prop = Refusal.registered d v.I.leaf /\ shaped v.I.ep

let shape_of (d:N.directory) (v:option I.image) : prop = match v with | None -> True | Some v -> shape d v

private let read_core (reader:Read.reader) (ep:E.local{Read.selected ep /\ ST.server_end_to_end_invariant ep.conn})
  (input:B.bytes) (cap:nat) :
  Lemma (E.reads ep /\ (let q = Read.issue reader ep input cap in
    q == E.read ep [] input cap reader.Read.width reader.Read.fuel B.empty B.empty /\ E.synchronized q.N.local' /\
    ST.server_end_to_end_invariant q.N.local'.E.conn)) =
  Read.native reader ep input cap [] B.empty B.empty

#push-options "--z3rlimit 200"
private let read_shape (reader:Read.reader) (ep:E.local{Read.selected ep /\ fresh ep.conn /\ ST.server_end_to_end_invariant ep.conn})
  (input:B.bytes) (cap:nat) :
  Lemma (let q = Read.issue reader ep input cap in
    q.N.outcome == N.Running ==> ((Start.awaits_hello q.N.local' /\ fresh q.N.local'.E.conn) \/ hello_tick q.N.local')) =
  read_core reader ep input cap;
  let E.Server (K.Read n) = ep.pc in
  let r = RS.receive input ep.physical ep.ahead HR.capacity (SZ.v reader.Read.fuel) reader.Read.width in
  if r.RS.left > 0 then (
    let bytes = Atlas.KeySchedule.Encoding.from_bytes r.RS.buffered in
    let status,used,msg = HR.dispatch reader.Read.decode (HR.ready ep.conn) bytes in
    match status,msg with
    | ST.StepOk,Some (TLS13.Messages.TlsHandshake (TLS13.Messages.ClientHello _)) -> ()
    | ST.StepOk,Some TLS13.Messages.TlsChangeCipherSpec -> ()
    | _,_ -> ())
#pop-options

// One ingress drive from a shaped image.
let step_shape (reader:Read.reader) (v:I.image) (input:B.bytes) (cap:nat) :
  Lemma (requires shaped v.I.ep)
    (ensures (match I.drive reader v.I.ep input cap with
      | None -> hello_tick v.I.ep
      | Some q -> q.N.outcome == N.Running ==>
        (shaped q.N.local' /\ (hello_tick q.N.local' ==> Read.selected v.I.ep /\ fresh v.I.ep.E.conn)))) =
  let ep = v.I.ep in
  if Start.select ep then Start.next_probe ep (B.length input) cap
  else if Start.awaits_hello ep then Read.ready ep (B.length input) cap
  else if Read.selected ep then read_shape reader ep input cap
  else ()

private let rec registered_lookup (d:N.directory) (name:TLS13.Types.hostname) :
  Lemma (ensures (match N.lookup name d with | None -> True | Some cred -> Refusal.registered d cred.N.identity))
    (decreases d) =
  match d with | [] -> () | (who,_)::tl -> if who <> name then registered_lookup tl name

let update_shape (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (d:N.directory) (id:N.sid)
  (old:option I.image) (a:N.action) (r:N.reply) :
  Lemma (requires SZ.v clock > 0 /\ pub.N.certificates == N.public_directory d /\ shape_of d old)
    (ensures shape_of d (I.update pub clock reader id old a r)) =
  match a,r with
  | N.Start role name,N.Started i -> if i <> id then () else (
    I.directory d name; registered_lookup d name;
    match role,I.certificate pub.N.certificates name with
    | N.Server,Some leaf -> if B.length leaf <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len then (
        let v = I.allocated clock leaf in assert (Start.select v.I.ep)) else ()
    | _ -> ())
  | N.Drive i offered cap,N.Output wire status -> if i <> id then () else (
    match old with | None -> () | Some v ->
      let input = B.take (min offered (B.length v.I.pending)) v.I.pending in
      step_shape reader v input cap)
  | _ -> ()

let rec replay_shape (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (d:N.directory) (id:N.sid) (h:N.history) :
  Lemma (requires SZ.v clock > 0 /\ pub.N.certificates == N.public_directory d)
    (ensures shape_of d (I.replay pub clock reader id h)) (decreases h) =
  match h with | [] -> () | (a,r)::prior ->
    replay_shape pub clock reader d id prior;
    update_shape pub clock reader d id (I.replay pub clock reader id prior) a r

// At a hello tick of a registered leaf the session is ready for its
// flight, refused, or (when ready but hybrid) apart.
let hello_route (d:N.directory) (v:I.image{shape d v /\ hello_tick v.I.ep}) :
  Lemma (let known = Reg.lookup (Reg.leaves d) in
    I.gate (Reg.leaves d) v.I.ep \/ Refusal.selected_for known v.I.ep \/ AS.apart v.I.ep.E.conn) =
  Reg.registered d v.I.leaf

// The arrival journal records every hello tick. When an ingress image is
// at a hello tick, the server's last drive read the ClientHello from a
// fresh state, so the flight controller's journal holds its pc and plan.

module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module T = Atlas.KeySchedule.ActiveChronology
module Cut = Atlas.KeySchedule.ActiveCut
module D = SSProve.Distribution
module C = Atlas.KeySchedule.ActiveAppController
module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module Cells = Atlas.KeySchedule.ActiveAppReachableCells
module Origin = Atlas.KeySchedule.ActiveAppOriginWalk
module Pull = Atlas.KeySchedule.ActivePairStartupResidual
module Tracks = Atlas.KeySchedule.ActiveAppClientTracks
module Chain = Atlas.KeySchedule.ActiveSessionChain

let planned_at (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (h:N.history) (j:Plan.journal) (id:N.sid) : prop =
  match I.replay pub clock reader id h with
  | None -> True
  | Some v -> hello_tick v.I.ep ==>
    (match Plan.lookup id j with
     | None -> False
     | Some a -> E.Server a.Plan.pc == v.I.ep.E.pc /\ a.Plan.plan == Plan.snapshot v.I.ep.E.conn)

let planned_w (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (h:N.history) (j:Plan.journal) : prop =
  forall (id:N.sid). planned_at pub clock reader h j id

let planned (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (st:T.state E.local) : prop =
  SZ.v clock > 0 ==> planned_w pub clock reader st.T.world.N.public_log (Plan.journal_at st.T.past)

let allocated_quiet (clock:SZ.t) (leaf:B.bytes{B.length leaf <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len}) :
  Lemma (not (hello_tick (I.allocated clock leaf).I.ep)) =
  let v = I.allocated clock leaf in
  assert (v.I.ep == E.initial_server (Init.server_cfg leaf) clock)

// Non-drive replies never create a hello tick.
private let static_one (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (h:N.history) (j:Plan.journal)
  (a:N.action) (r:N.reply) (id:N.sid) :
  Lemma (requires planned_at pub clock reader h j id /\ ~(N.Drive? a /\ N.Output? r))
    (ensures planned_at pub clock reader ((a,r)::h) j id) =
  match a,r with
  | N.Start role name,N.Started i -> if i <> id then () else (
    match role,I.certificate pub.N.certificates name with
    | N.Server,Some leaf -> if B.length leaf <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len then
        allocated_quiet clock leaf else ()
    | _ -> ())
  | _ -> ()

let static (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (h:N.history) (j:Plan.journal) (a:N.action) (r:N.reply) :
  Lemma (requires planned_w pub clock reader h j /\ ~(N.Drive? a /\ N.Output? r))
    (ensures planned_w pub clock reader ((a,r)::h) j) =
  FStar.Classical.forall_intro (FStar.Classical.move_requires (static_one pub clock reader h j a r))

private let quiet_world (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (j:Plan.journal)
  (b:N.limits) (k:N.kernel E.local) (w:N.world E.local{planned_w pub clock reader w.N.public_log j})
  (a:N.action{not (T.enabled b w a)}) :
  Lemma (D.supported (N.step b k w a) (fun u -> planned_w pub clock reader u.N.public_log j)) =
  let h = w.N.public_log in
  let st (r:N.reply{~(N.Drive? a /\ N.Output? r)}) : Lemma (planned_w pub clock reader ((a,r)::h) j) =
    static pub clock reader h j a r in
  match a with
  | N.Start role name ->
    if w.N.next >= b.N.sessions then st N.Refused else (
      match role,N.lookup name k.N.credentials with
      | N.Server,None -> st N.Refused
      | _,_ -> st (N.Started w.N.next))
  | N.CorruptSigningKey name -> (match N.lookup name k.N.credentials with
    | None -> st N.Refused | Some cred -> st (N.Disclosed cred.N.scalar))
  | N.Feed i bytes -> st N.Ok; st N.Refused
  | N.Disconnect i -> st N.Ok; st N.Refused
  | N.Drive i _ _ -> st N.Refused

// The obligation the kernel law discharges for the driven session.
let exact (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (h:N.history) (i:N.sid) (offered:nat)
  (#side:N.role) (#n #cap:nat) (q:N.quantum E.local side n cap) : prop =
  match I.replay pub clock reader i h with | None -> True | Some v ->
    let input = B.take (min offered (B.length v.I.pending)) v.I.pending in
    match I.drive reader v.I.ep input cap with | None -> True | Some known ->
      side == N.Server /\ n == B.length input /\ q == known

#push-options "--z3rlimit 40"
private let driven_one (pub:N.public_setup) (clock:SZ.t{SZ.v clock > 0}) (reader:Read.reader)
  (k:N.kernel E.local{pub.N.certificates == N.public_directory k.N.credentials})
  (st:T.state E.local{I.tracks pub clock reader st.T.world /\
    planned_w pub clock reader st.T.world.N.public_log (Plan.journal_at st.T.past)})
  (i:N.sid) (c:N.cell E.local) (n:nat{n <= B.length c.N.pending /\ st.T.world.N.at i == Some c /\ c.N.live})
  (cap:nat{cap <= st.T.world.N.output_left}) (fuel:nat{fuel <= st.T.world.N.work_left}) (offered:nat{n == min offered (B.length c.N.pending)})
  (q:N.quantum E.local c.N.side n cap{exact pub clock reader st.T.world.N.public_log i offered q}) (id:N.sid) :
  Lemma (let x = T.driven k st i c n cap fuel (N.Drive i offered cap) q in
    planned_at pub clock reader x.T.world.N.public_log (Plan.journal_at x.T.past) id) =
  let a = N.Drive i offered cap in
  let x = T.driven k st i c n cap fuel a q in
  let w = st.T.world in let h = w.N.public_log in
  let input = B.take n c.N.pending in
  let t = Cut.Ran i c input cap fuel q in
  Tracks.driven_log k st i c n cap fuel a q;
  assert (x.T.past == t::st.T.past);
  assert (planned_at pub clock reader h (Plan.journal_at st.T.past) id);
  assert (I.agrees (I.replay pub clock reader i h) (w.N.at i));
  if id <> i then (match Plan.entry t with | None -> () | Some _ -> ())
  else match I.replay pub clock reader i h with | None -> () | Some v ->
    match I.drive reader v.I.ep input cap with | None -> () | Some known ->
      if q.N.outcome = N.Running then (
        replay_shape pub clock reader k.N.credentials i h;
        step_shape reader v input cap;
        if hello_tick q.N.local' then (
          assert (Read.selected v.I.ep /\ fresh v.I.ep.E.conn);
          assert (c.N.local == v.I.ep /\ c.N.side == N.Server);
          let E.Server (K.Read _) = c.N.local.E.pc in
          let E.Server pc = q.N.local'.E.pc in
          assert (Plan.entry t == Some (i,{Plan.pc=pc;Plan.physical=q.N.local'.E.physical;Plan.ahead=q.N.local'.E.ahead;
            Plan.used=q.N.consumed;Plan.plan=Plan.snapshot q.N.local'.E.conn}))))
#pop-options

private let rec supported_forall (#t #a:Type0) (d:D.dist a) (p:t -> a -> prop) :
  Lemma (requires forall (j:t). D.supported d (p j)) (ensures D.supported d (fun x -> forall (j:t). p j x)) (decreases d) =
  match d with
  | D.Choice l r | D.Weighted _ l r ->
    let left (j:t) : Lemma (D.supported l (p j)) = assert (D.supported d (p j)) in
    let right (j:t) : Lemma (D.supported r (p j)) = assert (D.supported d (p j)) in
    FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
    supported_forall l p; supported_forall r p
  | _ -> ()

let ok (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (st:T.state E.local) : prop =
  I.tracks pub clock reader st.T.world /\ planned pub clock reader st

#push-options "--z3rlimit 60"
let round (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (b:N.limits)
  (k:N.kernel E.local{pub.N.certificates == N.public_directory k.N.credentials /\ I.handles reader k /\
    (forall name (cred:N.credential). k.N.init_server name cred == Init.server clock cred.N.identity)})
  (st:T.state E.local{ok pub clock reader st}) (a:N.action) :
  Lemma (D.supported (T.step b k st a) (ok pub clock reader)) =
  let d = T.step b k st a in
  I.round pub clock reader b k st.T.world a;
  Pull.pull d (fun u -> u.T.world) (I.tracks pub clock reader);
  let w = st.T.world in
  (if SZ.v clock = 0 then D.supported_all d (planned pub clock reader)
  else if not (T.enabled b w a) then (
    let j = Plan.journal_at st.T.past in
    let past (x:T.state E.local) : prop = x.T.past == Cut.Quiet (T.disclosure k a)::st.T.past in
    let good (u:N.world E.local) : prop = planned_w pub clock reader u.N.public_log j in
    assert (D.supported d past);
    quiet_world pub clock reader j b k w a;
    Pull.pull d (fun x -> x.T.world) good;
    D.supported_conj d past (fun x -> good x.T.world);
    D.supported_mono d (fun x -> past x /\ good x.T.world) (planned pub clock reader))
  else (
    let N.Drive i offered cap = a in
    let Some c = w.N.at i in
    let m = min offered (B.length c.N.pending) in let fuel = min b.N.per_drive w.N.work_left in
    T.driven_step b k st i offered cap c;
    let law = k.N.drive c.N.side c.N.local w.N.rng (B.take m c.N.pending) cap fuel in
    let pre (q:N.quantum E.local c.N.side m cap) : prop = exact pub clock reader w.N.public_log i offered q in
    assert (I.agrees (I.replay pub clock reader i w.N.public_log) (w.N.at i));
    (match I.replay pub clock reader i w.N.public_log with
     | None -> D.supported_all law pre
     | Some v ->
       match I.drive reader v.I.ep (B.take m c.N.pending) cap with
       | None -> D.supported_all law pre
       | Some known -> assert (law == D.Return known));
    let each (q:N.quantum E.local c.N.side m cap) :
      Lemma (requires pre q) (ensures D.supported (T.drive_result k st i c m cap fuel a q) (planned pub clock reader)) =
        FStar.Classical.forall_intro (driven_one pub clock reader k st i c m cap fuel offered q) in
    FStar.Classical.forall_intro (FStar.Classical.move_requires each);
    D.supported_mono law pre (fun q -> D.supported (T.drive_result k st i c m cap fuel a q) (planned pub clock reader));
    D.supported_bind law (T.drive_result k st i c m cap fuel a) (planned pub clock reader)));
  D.supported_conj d (fun u -> I.tracks pub clock reader u.T.world) (planned pub clock reader);
  D.supported_mono d (fun u -> I.tracks pub clock reader u.T.world /\ planned pub clock reader u) (ok pub clock reader)
#pop-options

let transfer (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader)
  (x:T.state E.local{ok pub clock reader x}) (y:T.state E.local{Cells.matches x y}) : Lemma (ok pub clock reader y) =
  let one (id:N.sid) : Lemma (I.agrees (I.replay pub clock reader id y.T.world.N.public_log) (y.T.world.N.at id)) =
    Cells.cell x y id; assert (I.agrees (I.replay pub clock reader id x.T.world.N.public_log) (x.T.world.N.at id)) in
  FStar.Classical.forall_intro one

let domain (e:C.setup) (clock:SZ.t) (reader:Read.reader)
  (_:unit{I.handles reader e.C.kernel /\
    (forall name (cred:N.credential). e.C.kernel.N.init_server name cred == Init.server clock cred.N.identity)}) :
  d:BW.domain e{forall st. d.BW.ok st <==> ok e.C.pub clock reader st} =
  let start () : Lemma (ok e.C.pub clock reader (fst (fst (Origin.initial e)))) =
    I.initial e.C.pub clock reader e.C.limits;
    assert ((fst (fst (Origin.initial e))).T.world == N.initial e.C.limits) in
  let rd (st:T.state E.local{ok e.C.pub clock reader st}) (a:N.action) :
    Lemma (D.supported (T.step e.C.limits e.C.kernel st a) (ok e.C.pub clock reader)) =
    round e.C.pub clock reader e.C.limits e.C.kernel st a in
  Cells.domain e (ok e.C.pub clock reader) start rd (transfer e.C.pub clock reader)

// Every live server ingress image that is not apart is routed: ingress,
// refresh (its ClientHello is in the journal with an X25519 peer share),
// or refusal. Nothing is left to the residual charge.

module R = Atlas.KeySchedule.ActiveAppOriginRouting
module F = Atlas.KeySchedule.ActiveAppFlightCache
module Refuse = Atlas.KeySchedule.ActiveAppRefusalCommand

let routed (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (d:N.directory) (j:nat)
  (pc:F.state) (id offered cap:nat) (v:I.image) :
  Lemma (requires SZ.v clock > 0 /\ pub.N.certificates == N.public_directory d /\
      I.replay pub clock reader id pc.F.base.C.log == Some v /\
      planned_w pub clock reader pc.F.base.C.log pc.F.base.C.arrivals /\ not (AS.apart v.I.ep.E.conn))
    (ensures not (R.Remaining? (R.select pub clock reader (Reg.leaves d) j pc id offered cap))) =
  let h = pc.F.base.C.log in
  replay_shape pub clock reader d id h;
  let input = B.take (min offered (B.length v.I.pending)) v.I.pending in
  match I.drive reader v.I.ep input cap with
  | Some _ -> ()
  | None ->
    step_shape reader v input cap;
    hello_route d v;
    assert (planned_at pub clock reader h pc.F.base.C.arrivals id);
    let E.Server (K.Tick n) = v.I.ep.E.pc in
    let Some ch = v.I.ep.E.conn.CS.cs_model.CS.model_handshake.CS.hs_client_hello in
    assert (v.I.ep.E.conn.CS.cs_model.CS.model_config.CS.config_role == CS.ServerEndpoint);
    assert (not (AS.early v.I.ep.E.conn));
    let Some a = Plan.lookup id pc.F.base.C.arrivals in
    let Some fl = a.Plan.plan in
    assert (fl.Plan.ch == ch);
    assert (Some? (Plan.peer fl));
    assert (Some? (Plan.select id pc.F.base.C.arrivals))
