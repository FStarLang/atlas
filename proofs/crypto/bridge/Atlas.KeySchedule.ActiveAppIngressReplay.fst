module Atlas.KeySchedule.ActiveAppIngressReplay

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Start = Atlas.KeySchedule.ActiveServerStartupInstance
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module B = TLS13.Bytes
module D = SSProve.Distribution
module SZ = FStar.SizeT
module T = Atlas.KeySchedule.ActiveChronology
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Chain = Atlas.KeySchedule.ActiveSessionChain
module C = Atlas.KeySchedule.ActiveAppController
module Clock = Atlas.KeySchedule.ActiveServerClock

module ST = TLS13.Impl.Server.Types
module Bounds = TLS13.Impl.ConnectionState.Bounds
module CS = TLS13.Spec.StateMachine
noeq type image = {
  leaf:l:B.bytes{B.length l <= Bounds.max_server_certificate_chain_len};
  ep:x:E.local{E.synchronized x /\ ST.server_end_to_end_invariant x.conn /\ x.conn.cs_model.model_config == Init.server_cfg leaf};
  pending:B.bytes
}

let rec certificate (cs:list (TLS13.Types.hostname & B.bytes)) (name:TLS13.Types.hostname) : Tot (option B.bytes) (decreases cs) =
  match cs with | [] -> None | (who,leaf)::tl -> if who = name then Some leaf else certificate tl name

let rec directory (d:N.directory) (name:TLS13.Types.hostname) :
  Lemma (ensures certificate (N.public_directory d) name ==
    (match N.lookup name d with | None -> None | Some cred -> Some cred.identity)) (decreases d) =
  match d with | [] -> () | (who,_)::tl -> if who <> name then directory tl name

let drive (reader:Read.reader) (ep:E.local) (input:B.bytes) (cap:nat) :
  option (N.quantum E.local N.Server (B.length input) cap) =
  if Start.select ep then Some (Start.issue ep (B.length input) cap)
  else if Start.awaits_hello ep then Some (Start.probe ep (B.length input) cap)
  else if Read.selected ep then Some (Read.issue reader ep input cap)
  else None

let allocated (clock:SZ.t) (leaf:B.bytes{B.length leaf <= Bounds.max_server_certificate_chain_len}) : image =
  let ep = E.initial_server (Init.server_cfg leaf) clock in
  {leaf;ep;pending=B.empty}

private let read_config (reader:Read.reader) (ep:E.local{Read.selected ep}) (input:B.bytes) (cap:nat) :
  Lemma ((Read.issue reader ep input cap).local'.conn.cs_model.model_config == ep.conn.cs_model.model_config) =
  let E.Server (Clock.Read ticks) = ep.pc in
  let r = Atlas.KeySchedule.ActiveReadSchedule.receive input ep.physical ep.ahead Atlas.KeySchedule.ActiveServerHelloRead.capacity
    (SZ.v reader.fuel) reader.width in
  if r.left > 0 then (
    let bytes = Atlas.KeySchedule.Encoding.from_bytes r.buffered in
    let status,used,msg = Atlas.KeySchedule.ActiveServerHelloRead.dispatch reader.decode
      (Atlas.KeySchedule.ActiveServerHelloRead.ready ep.conn) bytes in
    match status,msg with
    | ST.StepOk,Some (TLS13.Messages.TlsHandshake (TLS13.Messages.ClientHello _))
    | ST.StepOk,Some TLS13.Messages.TlsChangeCipherSpec | ST.ConnectionFailed,Some (TLS13.Messages.TlsAlert _) | _,_ -> ())

private let drive_state (reader:Read.reader) (v:image) (input:B.bytes) (cap:nat)
  (q:N.quantum E.local N.Server (B.length input) cap{drive reader v.ep input cap == Some q}) :
  Lemma (E.synchronized q.local' /\ ST.server_end_to_end_invariant q.local'.conn /\
    q.local'.conn.cs_model.model_config == Init.server_cfg v.leaf) =
  let ep = v.ep in if Start.select ep then (
    Start.native ep (B.length input) cap;
    let _ = E.initial_server ep.conn.cs_model.model_config 1sz in
    let _ = E.server_start ep (B.length input) cap in ())
  else if Start.awaits_hello ep then Start.probe_native ep (B.length input) cap
  else (Read.native reader ep input cap [] B.empty B.empty; read_config reader ep input cap)

let update (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (id:N.sid) (old:option image) (a:N.action) (r:N.reply) =
  match a,r with
  | N.Start role name,N.Started i -> if i <> id then old else
    (match role,certificate pub.certificates name with
    | N.Server,Some leaf -> if B.length leaf <= Bounds.max_server_certificate_chain_len then Some (allocated clock leaf) else None | _ -> None)
  | N.Feed i bytes,N.Ok -> if i <> id then old else
    (match old with | None -> None | Some v -> Some {v with pending=B.append v.pending bytes})
  | N.Disconnect i,N.Ok -> if i = id then None else old
  | N.Drive i offered cap,N.Output wire status -> if i <> id then old else
    (match old with | None -> None | Some v ->
      let input = B.take (min offered (B.length v.pending)) v.pending in
      match drive reader v.ep input cap with | None -> None | Some q ->
        if status = N.Running && status = q.outcome && wire = q.emitted then (
          drive_state reader v input cap q;
          Some {v with ep=q.local';pending=B.drop q.consumed v.pending}) else None)
  | _ -> old

let rec replay (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (id:N.sid) (h:N.history) : Tot (option image) (decreases h) =
  match h with | [] -> None | (a,r)::prior -> update pub clock reader id (replay pub clock reader id prior) a r

let agrees (v:option image) (c:option (N.cell E.local)) =
  match v with | None -> True | Some v -> match c with | None -> False | Some c ->
    c.live /\ c.side == N.Server /\ c.local == v.ep /\ c.pending == v.pending

let tracks (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (w:N.world E.local) =
  forall id. agrees (replay pub clock reader id w.public_log) (w.at id)

let initial (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (b:N.limits) :
  Lemma (tracks pub clock reader (N.initial b)) = ()

let handles (reader:Read.reader) (k:N.kernel E.local) = forall ep h input cap (work:pos).
  match drive reader ep input cap with | None -> True | Some q -> k.drive N.Server ep h input cap work == D.Return q

let provisioned (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Atlas.KeySchedule.ActiveAliases.binding keys))
  (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let k = End.kernel keys bs f clock tail () in handles f.reader k /\
    (forall name (cred:N.credential). k.init_server name cred == Init.server clock cred.identity)) =
  let k = End.kernel keys bs f clock tail () in
  introduce forall ep h input cap (work:pos). (match drive f.reader ep input cap with | None -> True | Some q ->
    k.drive N.Server ep h input cap work == D.Return q) with
    (if Start.select ep then () else if Start.awaits_hello ep then () else if Read.selected ep then () else ())

private let rec bind_on (#a #b:Type0) (p:a -> prop) (q:b -> prop) (d:D.dist a{D.supported d p})
  (f:a -> Tot (D.dist b)) (one:(x:a{p x} -> Lemma (D.supported (f x) q))) :
  Lemma (ensures D.supported (D.bind d f) q) (decreases d) =
  match d with | D.Return x -> one x | D.Choice l r | D.Weighted _ l r -> bind_on p q l f one; bind_on p q r f one | D.Abort -> ()

let round (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (b:N.limits)
  (k:N.kernel E.local{pub.certificates == N.public_directory k.credentials /\ handles reader k /\
    (forall name (cred:N.credential). k.init_server name cred == Init.server clock cred.identity)})
  (w:N.world E.local{tracks pub clock reader w}) (a:N.action) :
  Lemma (D.supported (N.step b k w a) (tracks pub clock reader)) =
  let old id = replay pub clock reader id w.public_log in
  match a with
  | N.Start role name -> directory k.credentials name;
    (match role,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Feed i _ | N.Disconnect i -> (match w.at i with | None | Some _ -> ())
  | N.Drive i offered cap -> match w.at i with | None -> () | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      let av = min offered (B.length c.pending) in let input = B.take av c.pending in let work = min b.per_drive w.work_left in
      let law = k.drive c.side c.local w.rng input cap work in let answer = N.drive_answer w i c av cap work a in
      let same (q:N.quantum E.local c.side av cap) = match old i with | None -> True | Some v ->
        (match drive reader v.ep input cap with | None -> True | Some known -> q == known) in
      assert (agrees (old i) (w.at i));
      let every () : Lemma (D.supported law same) =
        match old i with | None -> D.supported_all law same | Some v ->
        match drive reader v.ep input cap with | None -> D.supported_all law same | Some known ->
          assert (law == D.Return known); assert (same known) in
      every ();
      let each (q:N.quantum E.local c.side av cap{same q}) : Lemma (D.supported (answer q) (tracks pub clock reader)) =
        Chain.drive_table w i c av cap work q;
        let u = N.finish_drive w i c av cap work q in let reply = N.Output q.emitted q.outcome in
        let sigs = match c.side,c.intended with | N.Server,Some p -> FStar.List.Tot.append w.signatures (N.tag_attempts i p q.attempts)
          | _ -> w.signatures in
        Atlas.KeySchedule.ActiveAppQuiet.unchanged {w with signatures=sigs;work_left=w.work_left-work;output_left=w.output_left-cap;
          rng=FStar.List.Tot.append w.rng q.draws} i c.intended q.milestones;
        assert (u.public_log == w.public_log);
        let slot (id:N.sid) : Lemma (agrees (update pub clock reader id (old id) a reply) (u.at id)) =
          assert (agrees (old id) (w.at id));
          if i = id then (match old i with | None -> () | Some v -> match drive reader v.ep input cap with | None | Some _ -> ()) in
        FStar.Classical.forall_intro slot; () in
      N.scheduled_drive b k w i c offered cap;
      bind_on same (tracks pub clock reader) law answer each)

let rec run (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (b:N.limits)
  (k:N.kernel E.local{pub.certificates == N.public_directory k.credentials /\ handles reader k /\
    (forall name (cred:N.credential). k.init_server name cred == Init.server clock cred.identity)})
  (a:N.strategy) (fuel:nat) (w:N.world E.local{tracks pub clock reader w}) :
  Lemma (ensures D.supported (N.interact b k a fuel w) (tracks pub clock reader)) (decreases fuel) =
  if fuel > 0 then (
    let ok = tracks pub clock reader in let next = N.interact b k a (fuel-1) in let follow = N.follow b k w next in
    let one (choice:option N.action) : Lemma (D.supported (follow choice) ok) =
      match choice with | None -> () | Some act ->
        round pub clock reader b k w act;
        bind_on ok ok (N.step b k w act) next (fun u -> run pub clock reader b k a (fuel-1) u) in
    FStar.Classical.forall_intro one; let choices = a w.public_log in
    D.supported_all choices (fun choice -> D.supported (follow choice) ok); D.supported_bind choices follow ok;
    N.scheduled_round b k a fuel w)

let experiment (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Atlas.KeySchedule.ActiveAliases.binding keys))
  (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ pub.certificates == N.public_directory (Atlas.KeySchedule.ActiveAliases.directory bs)})
  (b:N.limits) (a:N.strategy) :
  Lemma (let k = End.kernel keys bs f clock tail () in
    D.supported (N.real b k a) (tracks pub clock f.reader)) =
  provisioned keys bs f clock tail (); initial pub clock f.reader b;
  run pub clock f.reader b (End.kernel keys bs f clock tail ()) a b.actions (N.initial b)

let ingress (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (j:nat) (s:C.control) (id offered cap:nat) =
  match replay pub clock reader id s.log with | None -> None | Some v ->
    if not (Read.selected v.ep) || Some? v.ep.conn.cs_model.model_handshake.hs_client_hello then None else
    let E.Server (Clock.Read ticks) = v.ep.pc in
    Some (C.ingress_tick j s id offered cap reader (Plan.before v.ep.conn) ticks v.pending v.ep.physical v.ep.ahead)

let ingress_exact (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Atlas.KeySchedule.ActiveAliases.binding keys))
  (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()})
  (z:C.joint e{tracks pub clock f.reader (fst z).world}) (id offered cap:nat{cap <= (fst z).world.output_left /\ (fst z).world.work_left > 0})
  (cmd:Atlas.KeySchedule.ActiveAppScheduler.code C.control{ingress pub clock f.reader e.index (C.pc e z) id offered cap == Some cmd}) :
  Tot (u:C.joint e{snd u == snd z /\ T.step e.limits e.kernel (fst z) (N.Drive id offered cap) == D.Return (fst u) /\
    SSProve.Stopped.run cmd (C.step e) (snd z) == D.Return (SSProve.Stopped.Normal (C.pc e u,snd u))}) =
  let st = fst z in let s = C.pc e z in let Some v = replay pub clock f.reader id s.log in
  assert (agrees (Some v) (st.world.at id));
  let Some c = st.world.at id in
  C.ingress keys bs f clock tail () e z id offered cap c

module F = Atlas.KeySchedule.ActiveAppFlightCache
module Cut = Atlas.KeySchedule.ActiveCut
module Q = Atlas.KeySchedule.ActiveAppQuiet
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module Slots = Atlas.KeySchedule.ActiveAppPeerHistory
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module DB = TLS.Components

let arrival (x after:E.local) (used:nat) : option Plan.arrival =
  match x.pc,after.pc with | E.Server (Clock.Read _),E.Server pc ->
    Some {Plan.pc=pc;physical=after.physical;ahead=after.ahead;used;
      plan=(if None? x.conn.cs_model.model_handshake.hs_client_hello then Plan.snapshot after.conn else None)}
  | _ -> None

let observe (#av:nat) (j:nat) (s:F.state) (id offered cap:nat) (ep:E.local) (q:N.quantum E.local N.Server av cap) : F.state =
  let act = N.Drive id offered cap in let pc = s.base in
  {s with base={pc with log=(act,N.Output q.emitted q.outcome)::pc.log;
    monitor=J.advance_ticket j pc.monitor J.Idle;arrivals=(id,arrival ep q.local' q.consumed)::pc.arrivals}}

private let journal (id:N.sid) (c:N.cell E.local{c.side == N.Server}) (input:B.bytes) (cap work:nat)
  (q:N.quantum E.local c.side (B.length input) cap) (past:list (Cut.tick E.local)) :
  Lemma (Plan.journal_at (Cut.Ran id c input cap work q::past) ==
    (id,arrival c.local q.local' q.consumed)::Plan.journal_at past) =
  match c.local.pc,q.local'.pc with | E.Server (Clock.Read _),E.Server _ | _,_ -> ()

let prefix_tick (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (j:nat) (s:F.state) (id offered cap:nat) =
  match replay pub clock reader id s.base.log with | None -> None | Some v ->
  let input = B.take (min offered (B.length v.pending)) v.pending in
  match drive reader v.ep input cap with | None -> None | Some q -> Some (observe j s id offered cap v.ep q)

private let silent (reader:Read.reader) (ep:E.local) (input:B.bytes) (cap:nat)
  (q:N.quantum E.local N.Server (B.length input) cap{drive reader ep input cap == Some q}) :
  Lemma (q.draws == [] /\ q.milestones == []) =
  if Start.select ep then () else if Start.awaits_hello ep then () else let _ = Read.issue reader ep input cap in ()

let prefix_turn (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader)
  (e:C.setup{handles reader e.kernel})
  (z:F.aligned e{tracks pub clock reader (fst (fst z)).world})
  (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (s:F.state{prefix_tick pub clock reader e.index (F.control e z) id offered cap == Some s}) :
  Tot (u:F.aligned e{snd (fst u) == snd (fst z) /\ F.control e u == s /\
    T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u))}) =
  let joint,xs = z in let st,db = joint in let ctl = F.control e z in let w = st.world in
  let Some v = replay pub clock reader id ctl.base.log in assert (agrees (Some v) (w.at id)); let Some c = w.at id in
  let av = min offered (B.length v.pending) in let input = B.take av v.pending in let work = min e.limits.per_drive w.work_left in
  let Some q = drive reader v.ep input cap in silent reader v.ep input cap q;
  let act = N.Drive id offered cap in let next = T.driven e.kernel st id c av cap work act q in
  let tick = Cut.Ran id c input cap work q in let ts = Proj.trace E.project st.past in let t = Proj.tick E.project tick in
  Q.drive_counters e.index e.limits e.kernel st (Q.replay e.limits w.public_log) id c offered cap q;
  assert (Ledger.offer_at tick == None /\ Origin.issued t == None);
  journal id c input cap work q st.past;
  FStar.List.Tot.Properties.append_l_nil w.rng;
  TLS.StateExtension.same_stores db db; Ledger.grow st next tick db db; Slots.offer_step e.dh ts t db db;
  assert (C.valid e.limits e.pr e.dh next db);
  assert (Proj.trace E.project next.past == t::ts);
  let frame (i:N.sid) (entry:F.entry) : Lemma (F.lookup i xs == Some entry ==> exists key bit. F.tracked (t::ts) entry key bit db) =
    introduce _ ==> _ with (
      eliminate exists key bit. F.tracked ts entry key bit db with (
        F.advance e.pr ts t entry key bit db db;
        introduce exists key' bit'. F.tracked (t::ts) entry key' bit' db with key bit and ())) in
  FStar.Classical.forall_intro_2 frame;
  T.driven_step e.limits e.kernel st id offered cap c;
  assert (e.kernel.drive c.side c.local w.rng input cap work == D.Return q);
  (next,db),xs

module Walk = Atlas.KeySchedule.ActiveAppCachedWalk
module Scheduler = Atlas.KeySchedule.ActiveAppScheduler
module O = SSProve.Oracle
module Registry = Atlas.KeySchedule.ActiveRefreshInterpreter
module Buf = Atlas.KeySchedule.ActiveClassicalFlight

let gate (leaves:list Registry.leaf) (ep:E.local) =
  match ep.pc with | E.Server (Clock.Tick ticks) -> ticks > 0 && Buf.ready_for (Registry.lookup leaves) ep.conn &&
    not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) &&
    ep.physical = B.append ep.conn.cs_wire_log.raw_received ep.ahead | _ -> false

let exact_gate (d:N.directory) (ep:E.local) : Lemma (gate (Registry.leaves d) ep == Buf.selected d ep) =
  match ep.conn.cs_model.model_config.config_server with | None -> () | Some cfg -> Registry.registered d cfg.server_credential_identity

let eligible_refresh (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (leaves:list Registry.leaf)
  (s:F.state) (id:N.sid) = match replay pub clock reader id s.base.log with | None -> false | Some v -> gate leaves v.ep

module Alias = Atlas.KeySchedule.ActiveAliases
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Refusal = Atlas.KeySchedule.ActiveServerRefreshRefusal
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Mixed = Atlas.KeySchedule.ActiveMixedRefresh

let rec bound (#count:pos) (#keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (leaf:B.bytes) :
  Lemma (ensures Refusal.registered (Alias.directory bs) leaf ==> Some? (Server.by_leaf bs leaf)) (decreases bs) =
  match bs with | [] -> () | b::tl -> if b.leaf <> leaf then bound tl leaf

let source (#count:pos) (keys:Prov.provisioning count) (bs:list (Alias.binding keys))
  (v:image{gate (Registry.leaves (Alias.directory bs)) v.ep}) (ticks:pos{v.ep.pc == E.Server (Clock.Tick ticks)}) :
  (src:Atlas.KeySchedule.ActiveAuthBranches.source & ep:Mixed.endpoint src ticks{ep == v.ep}) =
  exact_gate (Alias.directory bs) v.ep;
  let cfg = v.ep.conn.cs_model.model_config in
  bound bs v.leaf;
  let Some cred = Server.by_leaf bs v.leaf in
  Init.allocation 1sz (Alias.credential cred);
  Atlas.KeySchedule.ActiveEndpointClassicalFlight.profile v.leaf v.ep.conn;
  (| Server.source keys cred cfg,v.ep |)

let dispatch (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (leaves:list Registry.leaf) (codec:Buf.functions)
  (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (limit:nat) (e:C.setup) (remaining:Walk.drive e) : Walk.drive e =
  fun s a -> match a with | N.Drive id offered cap ->
    (match prefix_tick pub clock reader e.index s id offered cap with | Some u -> O.Ret u
     | None -> if eligible_refresh pub clock reader leaves s id then
       (match Walk.refresh_tick e codec policy s id offered cap limit with | Some cmd -> cmd | None -> remaining s a)
       else remaining s a)
  | _ -> remaining s a

let prefix_law (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (leaves:list Registry.leaf) (codec:Buf.functions)
  (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (limit:nat) (e:C.setup{handles reader e.kernel}) (remaining:Walk.drive e)
  (z:F.aligned e{tracks pub clock reader (fst (fst z)).world}) (id offered cap:nat{Walk.enabled e (F.control e z) (N.Drive id offered cap)})
  (s:F.state{prefix_tick pub clock reader e.index (F.control e z) id offered cap == Some s}) :
  Tot (u:F.aligned e{let act = N.Drive id offered cap in T.step e.limits e.kernel (fst (fst z)) act == D.Return (fst (fst u)) /\
    SSProve.Stopped.run (dispatch pub clock reader leaves codec policy limit e remaining (F.control e z) act)
      (C.step e) (snd (fst z)) == D.Return (SSProve.Stopped.Normal (F.control e u,snd (fst u)))}) =
  let st = fst (fst z) in let act = N.Drive id offered cap in
  Q.decide e.limits e.kernel st.world (Q.replay e.limits st.world.public_log) act;
  let Some c = st.world.at id in
  prefix_turn pub clock reader e z id offered cap s

module Shared = Atlas.KeySchedule.ActiveSharedRefresh
module RNG = Atlas.KeySchedule.RandomTrace
module Game = Atlas.KeySchedule.ActivePairHelloGame
open FStar.Real

let refresh_law (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel E.local{Atlas.KeySchedule.X25519.realizes f.x /\ Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) (remaining:Walk.drive e)
  (z:F.aligned e{tracks pub clock f.reader (fst (fst z)).world})
  (id offered cap:nat{Walk.enabled e (F.control e z) (N.Drive id offered cap) /\
    eligible_refresh pub clock f.reader (Registry.leaves (Alias.directory bs)) (F.control e z) id})
  (p:Plan.selection{Plan.select id (F.control e z).base.arrivals == Some p}) :
  Tot (d:D.dist (Walk.branch e){let s = F.control e z in let act = N.Drive id offered cap in let st,db = fst z in
    let cmd = dispatch pub clock f.reader (Registry.leaves (Alias.directory bs)) f.hello f.policy limit e remaining s act in
    (forall l. D.expect d (fun v -> l (fst (Walk.boundary e v))) == D.expect (T.step e.limits e.kernel st act) l) /\
    (forall r. D.expect d (fun v -> r (snd (Walk.boundary e v))) == D.expect (SSProve.Stopped.run cmd (C.step e) db) r) /\
    D.probability d Inr? <=. Shared.risk f.x db +. D.probability #Shared.draw
      (RNG.ideal_source f.policy (Atlas.KeySchedule.ActiveClientStart.representative s.base.rng) 128) (Game.probe_mismatch f.x p.pk)}) =
  let s = F.control e z in let st = fst (fst z) in let w = st.world in let act = N.Drive id offered cap in
  let d = Alias.directory bs in let leaves = Registry.leaves d in
  let Some v = replay pub clock f.reader id s.base.log in assert (agrees (Some v) (w.at id)); let Some c = w.at id in
  Q.decide e.limits e.kernel w (Q.replay e.limits w.public_log) act;
  assert (Chain.slot w st.past id); Plan.current w st.past id c p;
  exact_gate d v.ep; let (|src,ep|) = source keys bs v p.ticks in
  let input = B.take (min offered (B.length v.pending)) v.pending in
  assert (not (Start.select v.ep) /\ not (Start.awaits_hello v.ep) /\ not (Read.selected v.ep));
  assert (drive f.reader v.ep input cap == None);
  assert (prefix_tick pub clock f.reader e.index s id offered cap == None);
  let law = Walk.refresh keys bs f clock tail () e z id offered cap p src c ep limit in
  let cmd = F.command e f.hello f.policy s id offered cap limit p in
  assert (Walk.refresh_tick e f.hello f.policy s id offered cap limit == Some cmd) by (
    FStar.Tactics.norm [delta_only [`%Walk.refresh_tick];iota;zeta];
    FStar.Tactics.grewrite (quote (Plan.select id s.base.arrivals)) (quote (Some #Plan.selection p)); FStar.Tactics.smt ());
  assert (dispatch pub clock f.reader leaves f.hello f.policy limit e remaining s act == cmd);
  law
