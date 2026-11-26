module Atlas.KeySchedule.ActiveAppWriterReplay

module W = Atlas.KeySchedule.ActiveAppProtectedWrite
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Reader = Atlas.KeySchedule.ActiveServerHelloIngress
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module N = Atlas.KeySchedule.ActiveHandshake
module F = Atlas.KeySchedule.ActiveAppFlightCache
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Clock = Atlas.KeySchedule.ActiveServerClock
module S = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Cr = TLS13.Crypto.Spec
module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module B = TLS13.Bytes
module SZ = FStar.SizeT

type phase = | WriteInstall | ReadInstall | Extensions | Certificate | Sign | Verify | Finished
type image = {alg:Cr.aead_alg; chain:Cert.chain; ticks:pos; stage:phase}

let begin_flight (xs:list Reg.leaf) (v:I.image) : option image =
  match v.ep.pc,v.ep.conn.cs_model.model_handshake.hs_client_hello with
  | Ep.Server (Clock.Tick n),Some ch ->
    if n <= 1 || B.length v.leaf = 0 || not (I.gate xs v.ep) ||
      CM.client_hello_kex_group_for ch <> Cr.KexX25519 || None? (S.client_hello_kex ch Cr.KexX25519)
    then None else Some {alg=S.aead_alg_of_cipher_suite (CM.server_selected_suite v.ep.conn);
      chain=v.leaf;ticks=n-1;stage=WriteInstall}
  | _,_ -> None

module Buf = Atlas.KeySchedule.ActiveClassicalFlight
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Registry = Atlas.KeySchedule.ActiveServerRefreshRefusal
module X = Atlas.KeySchedule.X25519
module P256 = Atlas.KeySchedule.ClientHelloSampling
module CL = TLS13.ConnectionLog
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module Keys = TLS13.Keys

let refresh (d:N.directory) (v:I.image{I.gate (Reg.leaves d) v.ep})
  (peer:Cr.x25519_public{Atlas.KeySchedule.ActivePairHello.peer_selected v.ep.conn peer})
  (codec:Buf.functions) (x:X.functions) (p:P256.p256_public_function) (av cap:nat) (draw:Buf.draw) :
  Lemma (requires B.length v.leaf > 0)
    (ensures (if Buf.selected d v.ep then let q = Buf.issue d codec x p v.ep av cap draw in
      q.outcome == N.Running ==>
      (match begin_flight (Reg.leaves d) v,draw with | Some img,Some material ->
        let h = q.local'.conn.cs_model.model_handshake in
        Atlas.KeySchedule.ServerKeyInstallation.pending q.local'.conn /\
        img.stage == WriteInstall /\ q.local'.pc == Ep.Server (Clock.Tick img.ticks) /\
        img.alg == S.negotiated_aead_alg h /\
        (match q.local'.conn.cs_model.model_config.config_server with | Some cfg -> cfg.S.server_certificate_chain == img.chain | _ -> False) /\
        (match x.shared (CL.raw_slice material 32 64) peer with | None -> False | Some shared ->
          h.hs_keys.ks_handshake_secret == Some (Keys.handshake_secret (Keys.early_secret B.empty) shared))
       | _,_ -> False) else False)) =
  I.exact_gate d v.ep;
  let ep = v.ep in let st = ep.conn in let Ep.Server (Clock.Tick ticks) = ep.pc in
  Atlas.KeySchedule.ServerKeyInstallation.uninstalled_at_client_hello st;
  let q = Buf.issue d codec x p ep av cap draw in
  if q.outcome = N.Running then (
    let Some material = draw in let sel = Buf.public_selection x p st material in
    let seed = CL.raw_slice material 32 64 in let Some shared = x.shared seed peer in
    let derived = Buf.derived codec (CM.selected_server_parameters_state st sel) shared in
    assert (Buf.derive codec x st sel material == Some derived);
    let after,wire = Buf.produce codec x p derived material in
    assert (q.local'.conn == after);
    let random = CL.raw_slice material 0 32 in let pk = x.public seed in
    let sid = CM.stored_client_hello_session_id derived in let suite = CM.server_selected_suite st in
    assert (CM.server_selected_suite derived == suite);
    let sh,body,raw = (codec.hello Cr.KexX25519 suite) random pk sid in
    assert (after == Buf.sent derived sh body raw);
    Atlas.KeySchedule.ServerHello.constructed random pk sid suite)

let advance (v:image) (bytes:B.bytes) : option image =
  if v.ticks = 1 then None else match v.stage with
  | WriteInstall | ReadInstall ->
    if bytes <> B.empty then None else
    Some {v with stage=(if WriteInstall? v.stage then ReadInstall else Extensions);ticks=v.ticks-1}
  | Extensions -> Some {v with stage=Certificate;ticks=v.ticks-1}
  | Certificate -> Some {v with stage=Sign;ticks=v.ticks-1}
  | Sign -> if bytes = B.empty then Some {v with stage=Verify;ticks=v.ticks-1} else None
  | Verify -> Some {v with stage=Finished;ticks=v.ticks-1}
  | Finished -> None

let update (xs:list Reg.leaf) (id:N.sid) (ingress:option I.image) (old:option image)
  (a:N.action) (r:N.reply) =
  match a,r with
  | N.Start _ _,N.Started i | N.Disconnect i,N.Ok -> if i = id then None else old
  | N.Drive i _ _,N.Output bytes status -> if i <> id then old else
    if status <> N.Running then None else
    (match ingress with | Some v -> begin_flight xs v
     | None -> match old with | Some v -> advance v bytes | None -> None)
  | _ -> old

let rec replay (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf)
  (id:N.sid) (h:N.history) : Tot (option I.image & option image) (decreases h) =
  match h with | [] -> None,None | (a,r)::tail ->
    let pre,old = replay pub clock rd xs id tail in
    I.update pub clock rd id pre a r,update xs id pre old a r

let rec ingress_exact (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf)
  (id:N.sid) (h:N.history) :
  Lemma (ensures fst (replay pub clock rd xs id h) == I.replay pub clock rd id h) (decreases h) =
  match h with | [] -> () | _::tail -> ingress_exact pub clock rd xs id tail

let locate (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf) (limit:nat) : W.locate =
  fun s id -> match snd (replay pub clock rd xs id s.base.log),F.lookup id s.flights with
  | Some v,Some slot ->
    (if B.length slot.F.transcript > limit then None else match v.stage,slot.F.progress with
     | Extensions,F.Hellos -> if B.length slot.F.transcript + 6 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len
       then Some {W.alg=v.alg;ticks=v.ticks;msg=W.Extensions} else None
     | Certificate,F.Extensions t -> if B.length t + 13 + TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len <=
       TLS13.Impl.ConnectionState.Bounds.max_transcript_len then Some {W.alg=v.alg;ticks=v.ticks;msg=W.Certificate v.chain} else None
     | Verify,F.Signature t signature -> if B.length t + 8 + B.length signature <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len
       then Some {W.alg=v.alg;ticks=v.ticks;msg=W.Verify signature} else None
     | _,_ -> None)
  | _,_ -> None

module Install = Atlas.KeySchedule.ActiveInstallLaw
module Sch = TLS13.Impl.Server.Schedule
module ST = TLS13.Impl.Server.Types
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module D = SSProve.Distribution

let installing (n:nat) (ep:Ep.local) (v:image) =
  Install.selected n ep /\ ep.pc == Ep.Server (Clock.Tick v.ticks) /\
  ep.conn.cs_model.model_control == S.ControlHandshaking S.HsServerHelloSent /\
  (let h = ep.conn.cs_model.model_handshake in
   v.alg == S.negotiated_aead_alg h /\ None? h.hs_keys.ks_client_handshake_traffic) /\
  (match ep.conn.cs_model.model_config.config_server with | Some cfg -> cfg.S.server_certificate_chain == v.chain | None -> False) /\
  (match v.stage with | WriteInstall -> Sch.installation_kind ep.conn == Some ST.LocalInstallServerHandshakeTrafficKeys
   | ReadInstall -> Sch.installation_kind ep.conn == Some ST.LocalInstallClientHandshakeTrafficKeys | _ -> False)

let first_install (n:nat) (d:N.directory) (v:I.image{I.gate (Reg.leaves d) v.ep /\ B.length v.leaf > 0})
  (peer:Cr.x25519_public{Atlas.KeySchedule.ActivePairHello.peer_selected v.ep.conn peer})
  (codec:Buf.functions) (x:X.functions) (p:P256.p256_public_function) (av cap:nat) (draw:Buf.draw) :
  Lemma (if Buf.selected d v.ep then let q = Buf.issue d codec x p v.ep av cap draw in
    q.outcome == N.Running /\ B.length (F.transcript q.local') <= n ==>
    (match begin_flight (Reg.leaves d) v with | Some img -> installing n q.local' img | _ -> False)
    else False) =
  I.exact_gate d v.ep; refresh d v peer codec x p av cap draw;
  Atlas.KeySchedule.ServerKeyInstallation.uninstalled_at_client_hello v.ep.conn;
  Install.after_flight n d codec x p v.ep av cap draw

let routed (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:Ep.local) (v:image{installing n ep v})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((End.kernel keys bs f clock tail ()).drive N.Server ep hist input cap work ==
    D.Return (Install.issue f.protected.installs ep (B.length input) cap)) =
  let k = End.kernel keys bs f clock tail () in
  let other = Atlas.KeySchedule.ActiveNamedOfferLaw.kernel f.profiles (End.after_offer f tail) in
  let sk = Server.kernel keys bs f.protected f.policy other in
  assert (k.drive N.Server ep hist input cap work == sk.drive N.Server ep hist input cap work);
  let rest = Server.writes f.protected other in
  (match Server.route bs ep with | None -> () | Some b ->
    let src = Server.source keys b ep.conn.cs_model.model_config in
    assert (not (Atlas.KeySchedule.ActiveProductionLaw.selected n ep) /\
      not (Atlas.KeySchedule.ActiveSigningLaw.selected n src ep)));
  assert (sk.drive N.Server ep hist input cap work == rest.drive N.Server ep hist input cap work);
  assert (not (Atlas.KeySchedule.ActiveExtensionsLaw.selected ep) /\ not (Cert.selected ep) /\
    not (Atlas.KeySchedule.ActiveCertificateVerifyLaw.selected ep))

let install_reply (ticks:pos) = N.Output B.empty (if ticks = 1 then N.Failure else N.Running)

let install_quantum (#n:nat) (tab:Install.tables n) (ep:Ep.local) (v:image{installing n ep v}) (av cap:nat) :
  Lemma (let q = Install.issue tab ep av cap in let ep' = q.local' in
    N.Output q.emitted q.outcome == install_reply v.ticks /\ q.draws == [] /\ q.milestones == [] /\
    F.transcript ep' == F.transcript ep /\
    (q.outcome == N.Running ==> ep'.pc == Ep.Server (Clock.Tick (v.ticks-1)) /\
      (match v.stage with | WriteInstall -> (match advance v q.emitted with | Some next -> installing n ep' next | None -> False)
       | ReadInstall -> Some? ep'.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic | _ -> False))) =
  let Some ev = Atlas.KeySchedule.ActiveServerInstall.event ep.conn in
  let after = CM.installed_traffic_keys_for_role_state ep.conn ev in
  let q = Install.issue tab ep av cap in assert (q.local'.conn == after);
  assert (q.local'.pc == Ep.Server (Clock.boundary (v.ticks-1) after));
  match v.stage with | ReadInstall | WriteInstall ->
    if v.ticks = 1 then () else () | _ -> false_elim ()

module C = Atlas.KeySchedule.ActiveAppController
module Quiet = Atlas.KeySchedule.ActiveAppQuiet
module T = Atlas.KeySchedule.ActiveChronology
module Cut = Atlas.KeySchedule.ActiveCut
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module Slots = Atlas.KeySchedule.ActiveAppPeerHistory
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Proj = Atlas.KeySchedule.ActiveTraceProjection

let observe (j:nat) (s:F.state) (id offered cap:nat) (ticks:pos) : F.state =
  let a = N.Drive id offered cap in let pc = s.base in
  {base={pc with log=(a,install_reply ticks)::pc.log; monitor=J.advance_ticket j pc.monitor J.Idle;
     arrivals=Plan.forget a pc.arrivals}; flights=(if ticks = 1 then (id,None)::s.flights else s.flights)}

private let prefix_length (b:B.bytes) (n:nat{n <= B.length b}) : Lemma (B.length (B.take n b) == n) = ()

private let frame (p:TLS.Crypto.primitives) (ts:Slots.past) (t:Cut.tick S.connection_state{Origin.issued t == None})
  (xs:F.cache) (id:N.sid) (ticks:pos) (db:TLS.Components.state{Atlas.KeySchedule.ActiveSharedSchedule.valid p db /\ F.sound ts xs db}) :
  Lemma (F.sound (t::ts) (if ticks = 1 then (id,None)::xs else xs) db) =
  TLS.StateExtension.reflexive db;
  let ys:F.cache = if ticks = 1 then (id,None)::xs else xs in
  let each (i:N.sid) (entry:F.entry) : Lemma (F.lookup i ys == Some entry ==> exists key bit. F.tracked (t::ts) entry key bit db) =
    introduce _ ==> _ with (
      assert (F.lookup i xs == Some entry);
      eliminate exists key bit. F.tracked ts entry key bit db with (
        F.advance p ts t entry key bit db db;
        introduce exists k b. F.tracked (t::ts) entry k b db with key bit and ())) in
  FStar.Classical.forall_intro_2 each

private let silent (e:C.setup) (z:F.aligned e)
  (id offered cap:nat{let w = (fst (fst z)).world in cap <= w.output_left /\ w.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server})
  (ticks:pos{c.local.pc == Ep.Server (Clock.Tick ticks)})
  (q:N.quantum Ep.local N.Server (min offered (B.length c.pending)) cap{let w = (fst (fst z)).world in
    q.draws == [] /\ q.milestones == [] /\ N.Output q.emitted q.outcome == install_reply ticks /\
    e.kernel.drive c.side c.local w.rng (B.take (min offered (B.length c.pending)) c.pending) cap
      (min e.limits.per_drive w.work_left) == D.Return q}) :
  Tot (u:F.aligned e{let a = N.Drive id offered cap in
    T.step e.limits e.kernel (fst (fst z)) a == D.Return (fst (fst u)) /\ snd (fst u) == snd (fst z) /\
    F.control e u == observe e.index (F.control e z) id offered cap ticks /\
    (match (fst (fst u)).world.at id with | None -> False | Some cell ->
      cell.local == q.local' /\ cell.live == (q.outcome = N.Running))}) =
  let st,db = fst z in let w = st.world in let act = N.Drive id offered cap in let xs = snd z in
  let av = min offered (B.length c.pending) in let work = min e.limits.per_drive w.work_left in
  let input = B.take av c.pending in
  let tick = Cut.Ran id c input cap work q in let next = T.driven e.kernel st id c av cap work act q in
  let ts = Proj.trace Ep.project st.past in let t = Proj.tick Ep.project tick in
  Quiet.drive_counters e.index e.limits e.kernel st (Quiet.replay e.limits w.public_log) id c offered cap q;
  TLS.StateExtension.reflexive db; Ledger.grow st next tick db db;
  assert (Origin.issued t == None); Slots.offer_step e.dh ts t db db;
  assert (Proj.trace Ep.project next.past == t::ts);
  assert (Plan.entry tick == None /\ Ledger.offer_at tick == None);
  assert (Plan.journal_at next.past == (id,None)::(F.control e z).base.arrivals);
  FStar.List.Tot.Properties.append_l_nil w.rng;
  let ys:F.cache = if ticks = 1 then (id,None)::xs else xs in
  frame e.pr ts t xs id ticks db;
  T.driven_step e.limits e.kernel st id offered cap c;
  assert (next.world.at id == Some {c with local=q.local';pending=B.drop q.consumed c.pending;live=(q.outcome = N.Running)});
  if ticks = 1 then assert (q.outcome == N.Failure) else assert (q.outcome == N.Running);
  (next,db),ys

let turn (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (z:F.aligned e)
  (id offered cap:nat{let w = (fst (fst z)).world in cap <= w.output_left /\ w.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server})
  (v:image{installing n c.local v}) =
  let w = (fst (fst z)).world in let av = min offered (B.length c.pending) in let input = B.take av c.pending in
  prefix_length c.pending av;
  routed keys bs f clock tail () c.local v w.rng input cap (min e.limits.per_drive w.work_left);
  install_quantum f.protected.installs c.local v av cap;
  silent e z id offered cap c v.ticks (Install.issue f.protected.installs c.local av cap)

let idle (id:N.sid) (ev:N.action & N.reply) =
  match ev with
  | N.Drive i _ _,N.Output _ _ | N.Start _ _,N.Started i | N.Disconnect i,N.Ok -> i <> id
  | _ -> true

let rec unchanged (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf)
  (id:N.sid) (h:N.history) (inter:N.history{FStar.List.Tot.for_all (idle id) inter}) :
  Lemma (ensures (let before = replay pub clock rd xs id h in
    let after = replay pub clock rd xs id (inter @ h) in snd after == snd before /\
    (None? (fst before) ==> None? (fst after)))) (decreases inter) =
  match inter with | [] -> () | (a,r)::tl ->
    unchanged pub clock rd xs id h tl;
    let pre,old = replay pub clock rd xs id (tl @ h) in
    match a,r with
    | N.Start _ _,N.Started i | N.Disconnect i,N.Ok | N.Drive i _ _,N.Output _ _ -> ()
    | N.Feed i _,N.Ok -> (match pre with | Some _ | None -> ())
    | _,_ -> ()

let ran (id offered cap:nat) (bytes:B.bytes) : N.action & N.reply =
  N.Drive id offered cap,N.Output bytes N.Running

let start_replay (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf) (id:N.sid) (h:N.history)
  (v:I.image{I.replay pub clock rd id h == Some v /\ I.gate xs v.ep}) (offered cap:nat) (wire:B.bytes) :
  Lemma (replay pub clock rd xs id (ran id offered cap wire::h) == (None,begin_flight xs v)) =
  ingress_exact pub clock rd xs id h;
  let ep = v.ep in assert (not (Atlas.KeySchedule.ActiveServerStartupInstance.select ep) /\
    not (Atlas.KeySchedule.ActiveServerStartupInstance.awaits_hello ep) /\ not (Reader.selected ep))

let next_replay (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf) (id:N.sid)
  (h:N.history) (v:image{replay pub clock rd xs id h == (None,Some v)}) (offered cap:nat) (wire:B.bytes)
  (inter:N.history{FStar.List.Tot.for_all (idle id) inter}) :
  Lemma (replay pub clock rd xs id (ran id offered cap wire::(inter @ h)) == (None,advance v wire)) =
  unchanged pub clock rd xs id h inter

let after_installs (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf) (id:N.sid)
  (h:N.history) (v:image{replay pub clock rd xs id h == (None,Some v) /\ v.stage == WriteInstall /\ v.ticks > 2})
  (o1 c1 o2 c2:nat) (inter1:N.history{FStar.List.Tot.for_all (idle id) inter1})
  (inter2:N.history{FStar.List.Tot.for_all (idle id) inter2}) :
  Lemma (let h1 = ran id o1 c1 B.empty::(inter1 @ h) in let h2 = ran id o2 c2 B.empty::(inter2 @ h1) in
    replay pub clock rd xs id h2 == (None, Some {v with ticks=v.ticks-2;stage=Extensions})) =
  next_replay pub clock rd xs id h v o1 c1 B.empty inter1;
  let h1 = ran id o1 c1 B.empty::(inter1 @ h) in
  next_replay pub clock rd xs id h1 {v with stage=ReadInstall;ticks=v.ticks-1} o2 c2 B.empty inter2

let installs (#n:nat) (tab:Install.tables n) (ep:Ep.local) (av1 cap1 av2 cap2:nat) =
  if not (Install.selected n ep) then None else
  let w = Install.issue tab ep av1 cap1 in if w.outcome <> N.Running || not (Install.selected n w.local') then None else
  let r = Install.issue tab w.local' av2 cap2 in if r.outcome = N.Running then Some r.local' else None

let extensions (#n:nat) (tab:Install.tables n) (d:N.directory) (v:I.image{I.gate (Reg.leaves d) v.ep /\ B.length v.leaf > 0})
  (peer:Cr.x25519_public{Atlas.KeySchedule.ActivePairHello.peer_selected v.ep.conn peer})
  (codec:Buf.functions) (x:X.functions) (p:P256.p256_public_function) (av cap av1 cap1 av2 cap2:nat)
  (material:B.bytes_of_len 128) (shared:Cr.x25519_shared_secret{x.shared (CL.raw_slice material 32 64) peer == Some shared})
  (slot:F.entry) (bit:bool) (db:TLS.Components.state{F.resident slot shared bit db})
  (expand:W.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l}) :
  Lemma (if Buf.selected d v.ep then let q = Buf.issue d codec x p v.ep av cap (Some material) in
    let hello = F.transcript q.local' in
    q.outcome == N.Running /\ slot.transcript == hello /\ slot.progress == F.Hellos /\ B.length hello <= n /\
    B.length hello + 6 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len ==>
    (match begin_flight (Reg.leaves d) v with | None -> False | Some img ->
      img.ticks > 2 ==> (match installs tab q.local' av1 cap1 av2 cap2 with | None -> False | Some ep ->
        W.selected ep W.Extensions /\ W.aligned ep W.Extensions slot /\ W.keys_for ep img.alg slot (expand img.alg) /\
        ep.pc == Ep.Server (Clock.Tick (img.ticks-2)) /\
        (match ep.conn.cs_model.model_config.config_server with | Some cfg -> cfg.S.server_certificate_chain == img.chain | _ -> False)))
    else False) =
  I.exact_gate d v.ep; refresh d v peer codec x p av cap (Some material);
  first_install n d v peer codec x p av cap (Some material);
  let q = Buf.issue d codec x p v.ep av cap (Some material) in let ep = q.local' in let hello = F.transcript ep in
  if q.outcome = N.Running && slot.transcript = hello && F.Hellos? slot.progress && B.length hello <= n &&
    B.length hello + 6 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len then (
    let Some img = begin_flight (Reg.leaves d) v in
    if img.ticks > 2 then (
      W.installed tab ep av1 cap1 slot shared bit db (expand img.alg);
      install_quantum tab ep img av1 cap1;
      let w = Install.issue tab ep av1 cap1 in let img' = {img with stage=ReadInstall;ticks=img.ticks-1} in
      let Some ev = Atlas.KeySchedule.ActiveServerInstall.event ep.conn in
      assert (w.local'.conn == CM.installed_traffic_keys_for_role_state ep.conn ev);
      install_quantum tab w.local' img' av2 cap2;
      W.read_install tab w.local' av2 cap2 img.alg (expand img.alg) slot;
      Atlas.KeySchedule.ActiveExtensionsLaw.after_reader tab w.local' img'.ticks av2 cap2))

module Walk = Atlas.KeySchedule.ActiveAppCachedWalk
module O = SSProve.Oracle

let install_at (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf) (n:nat)
  (s:F.state) (id:N.sid) =
  match snd (replay pub clock rd xs id s.base.log),F.lookup id s.flights with
  | Some img,Some slot -> if (WriteInstall? img.stage || ReadInstall? img.stage) && F.Hellos? slot.F.progress &&
    B.length slot.F.transcript <= n then Some img else None
  | _,_ -> None

let dispatch (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf)
  (f:Server.tools n) (expand:W.expansions) (e:C.setup) (remaining:Walk.drive e) : Walk.drive e =
  let writes = W.dispatch f expand (locate pub clock rd xs n) e remaining in
  fun s a -> match a with | N.Drive id offered cap ->
    (match install_at pub clock rd xs n s id with | Some img -> O.Ret (observe e.index s id offered cap img.ticks)
     | None -> writes s a) | _ -> writes s a

let normal (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf)
  (f:Server.tools n) (expand:W.expansions) (e:C.setup) (remaining:Walk.drive e) (norm:Walk.normalized e remaining) :
  Walk.normalized e (dispatch pub clock rd xs f expand e remaining) =
  let writes = W.normal f expand (locate pub clock rd xs n) e remaining norm in
  fun s a db -> match a with | N.Drive id offered cap ->
    (match install_at pub clock rd xs n s id with | Some _ -> () | None -> writes s a db)
    | _ -> writes s a db

let located_extensions (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf) (n:nat) (id:N.sid)
  (h:N.history) (v:I.image{I.replay pub clock rd id h == Some v /\ I.gate xs v.ep})
  (img:image{begin_flight xs v == Some img /\ img.ticks > 2})
  (o0 c0 o1 c1 o2 c2:nat) (wire:B.bytes)
  (inter1:N.history{FStar.List.Tot.for_all (idle id) inter1}) (inter2:N.history{FStar.List.Tot.for_all (idle id) inter2})
  (inter3:N.history{FStar.List.Tot.for_all (idle id) inter3})
  (s:F.state{let h0 = ran id o0 c0 wire::h in let h1 = ran id o1 c1 B.empty::(inter1 @ h0) in
    s.base.log == inter3 @ (ran id o2 c2 B.empty::(inter2 @ h1))})
  (slot:F.entry{F.lookup id s.flights == Some slot /\ slot.progress == F.Hellos /\ B.length slot.transcript <= n /\
    B.length slot.transcript + 6 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len}) :
  Lemma (install_at pub clock rd xs n s id == None /\
    locate pub clock rd xs n s id == Some {W.alg=img.alg;ticks=img.ticks-2;msg=W.Extensions}) =
  start_replay pub clock rd xs id h v o0 c0 wire;
  let h0 = ran id o0 c0 wire::h in let h1 = ran id o1 c1 B.empty::(inter1 @ h0) in
  after_installs pub clock rd xs id h0 img o1 c1 o2 c2 inter1 inter2;
  unchanged pub clock rd xs id (ran id o2 c2 B.empty::(inter2 @ h1)) inter3

module Bounds = TLS13.Impl.ConnectionState.Bounds
module Traffic = Atlas.KeySchedule.ActiveTrafficFinished

private let ee_address (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf) (n id:nat) (s:F.state)
  (img:image{snd (replay pub clock rd xs id s.base.log) == Some img /\ img.stage == Extensions})
  (slot:F.entry{F.lookup id s.flights == Some slot /\ slot.progress == F.Hellos /\ B.length slot.transcript <= n /\
     B.length slot.transcript + 6 <= Bounds.max_transcript_len}) :
  Lemma (locate pub clock rd xs n s id == Some {W.alg=img.alg;ticks=img.ticks;msg=W.Extensions}) = ()

private let cert_address (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf) (n id:nat) (s:F.state)
  (img:image{snd (replay pub clock rd xs id s.base.log) == Some img /\ img.stage == Certificate})
  (t:B.bytes{B.length t + 13 + Bounds.max_server_certificate_chain_len <= Bounds.max_transcript_len})
  (slot:F.entry{F.lookup id s.flights == Some slot /\ slot.progress == F.Extensions t /\ B.length slot.transcript <= n}) :
  Lemma (locate pub clock rd xs n s id == Some {W.alg=img.alg;ticks=img.ticks;msg=W.Certificate img.chain}) = ()

let extensions_turn (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()})
  (z:F.aligned e) (expand:W.expansions)
  (id offered cap:nat{let w = (fst (fst z)).world in cap <= w.output_left /\ w.work_left > 0})
  (img:image{let xs = Reg.leaves (Alias.directory bs) in
    replay pub clock f.reader xs id (F.control e z).base.log == (None,Some img) /\ img.stage == Extensions})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server /\
    W.selected c.local W.Extensions /\ c.local.pc == Ep.Server (Clock.Tick img.ticks) /\
    (match c.local.conn.cs_model.model_config.config_server with | Some cfg -> cfg.S.server_certificate_chain == img.chain | None -> False)})
  (slot:F.entry{F.lookup id (snd z) == Some slot /\ W.aligned c.local W.Extensions slot /\
    B.length slot.transcript <= n /\ W.keys_for c.local img.alg slot (expand img.alg)}) :
  Tot (u:F.aligned e{let s = F.control e z in let s' = F.control e u in let xs = Reg.leaves (Alias.directory bs) in
    T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    snd (fst u) == snd (fst z) /\ locate pub clock f.reader xs n s id == Some {W.alg=img.alg;ticks=img.ticks;msg=W.Extensions} /\
    (let q = W.quantum f.protected c.local W.Extensions (min offered (B.length c.pending)) cap in
     if q.outcome = N.Running then
       (match (fst (fst u)).world.at id,F.lookup id s'.flights with | Some cell,Some slot' ->
        cell.N.live /\ cell.N.local == q.local' /\ W.aligned cell.N.local (W.Certificate img.chain) slot' /\
        W.keys_for cell.N.local img.alg slot' (expand img.alg) /\ img.ticks > 1 /\
        (B.length (F.transcript cell.N.local) + 13 + Bounds.max_server_certificate_chain_len <= Bounds.max_transcript_len ==>
         W.selected cell.N.local (W.Certificate img.chain) /\ (if img.ticks > 1 then
           locate pub clock f.reader xs n s' id == Some {W.alg=img.alg;ticks=img.ticks-1;msg=W.Certificate img.chain}
           else False)) | _,_ -> False)
     else locate pub clock f.reader xs n s' id == None)}) =
  let xs = Reg.leaves (Alias.directory bs) in let s = F.control e z in let ep = c.local in
  ee_address pub clock f.reader xs n id s img slot;
  let av = min offered (B.length c.pending) in let q = W.quantum f.protected ep W.Extensions av cap in
  let u = W.drive keys bs f clock tail () e z id offered cap c W.Extensions img.ticks img.alg (expand img.alg) slot in
  let s' = F.control e u in
  assert (s'.base.log == (N.Drive id offered cap,N.Output q.emitted q.outcome)::s.base.log);
  if q.outcome = N.Running then (
    next_replay pub clock f.reader xs id s.base.log img offered cap q.emitted [];
    assert (img.ticks > 1);
    let next = {img with stage=Certificate;ticks=img.ticks-1} in
    assert (snd (replay pub clock f.reader xs id s'.base.log) == Some next);
    let t = F.transcript q.local' in if B.length t + 13 + Bounds.max_server_certificate_chain_len <= Bounds.max_transcript_len then
      cert_address pub clock f.reader xs n id s' next t {slot with progress=F.Extensions t};
    Cert.after_extensions f.protected.extensions ep av cap;
    let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
    assert (q.local'.conn == Atlas.KeySchedule.ActiveExtensionsLaw.sent f.protected.extensions ep.conn (f.protected.extensions.packet w.alg k iv)));
  u
