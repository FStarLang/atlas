module Atlas.KeySchedule.ActiveAppOriginFinished

module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement
module F = Atlas.KeySchedule.ActiveAppFlightCache
module R = Atlas.KeySchedule.ActiveAppWriterReplay
module I = Atlas.KeySchedule.ActiveRefreshInterpreter
module P = Atlas.KeySchedule.ActiveProductionLaw
module After = Atlas.KeySchedule.ActiveAppAfterReads
module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module X = Atlas.KeySchedule.Encoding
module Mac = Atlas.KeySchedule.Finished
module A = Atlas.KeySchedule.ActiveAgreement
module B = TLS13.Bytes
module Cr = TLS13.Crypto.Spec
module S = TLS13.Spec.StateMachine
module DB = TLS.Components

noeq type output = {reply:N.reply; through:B.bytes; ops:l:list Atlas.KeySchedule.Plan.legal_operation{FStar.List.Tot.length l == 2}}

let packet (#n:nat) (codec:P.functions n) (mac:Mac.builder) (alg:Cr.aead_alg) (ticks:pos)
  (v:F.entry) (cap:nat) : option output =
  match v.progress with | F.Signed before ->
    let traffic = X.decode v.server.value in
    if B.length traffic = 32 && B.length before + 36 <= n then
      let _,body,wire = codec alg traffic before in
      Some {reply=After.writer_reply cap ticks wire;through=B.append before body;ops=F.operations mac v before}
    else None
  | _ -> None

let locate (#n:nat) (pub:N.public_setup) (clock:FStar.SizeT.t) (rd:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (xs:list I.leaf) (codec:P.functions n) (mac:Mac.builder) (pc:F.state) (id cap:nat) =
  match snd (R.replay pub clock rd xs id pc.base.log),F.lookup id pc.flights with
  | Some img,Some v -> if R.Finished? img.R.stage then packet codec mac img.R.alg img.R.ticks v cap else None
  | _,_ -> None

let traffic (n:nat) (ep:Ep.local{P.selected n ep /\ TLS13.Impl.Server.Types.server_end_to_end_invariant ep.conn})
  (v:F.entry) (ts:Atlas.KeySchedule.ActiveAppPeerHistory.past) (db:DB.state{Ag.linked ep v ts db}) :
  Lemma (let h = ep.conn.cs_model.model_handshake in match h.hs_keys.ks_server_handshake_traffic with | None -> False | Some key ->
    X.decode v.server.value == key.traffic_secret) =
  eliminate exists (l:A.local) (sel:S.server_handshake_selection) (bit:bool).
    Ag.anchored ep.conn l sel /\ F.matches v l /\ F.tracked ts v l.shared bit db with (
      let server = Ag.complete n ep l sel in let h = ep.conn.cs_model.model_handshake in
      let Some k = h.hs_keys.ks_server_handshake_traffic in
      P.checkpoint ep.conn;
      assert (TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes TLS13.Spec.StateMachine.KeyIdentifiers.TH_SH h ==
        Some (A.hellos server.messages));
      Atlas.KeySchedule.Reachable.server_handshake_material ep.conn server.shared (A.hellos server.messages) k;
      assert (v.server.value == X.encode (A.sht server)); X.decode_encode (A.sht server))

let exact (#n:nat) (codec:P.functions n) (mac:Mac.builder) (ep:Ep.local{P.selected n ep /\ TLS13.Impl.Server.Types.server_end_to_end_invariant ep.conn})
  (pc:F.state) (id cap:nat) (v:F.entry{F.lookup id pc.flights == Some v /\ v.progress == F.Signed (F.transcript ep)})
  (ts:Atlas.KeySchedule.ActiveAppPeerHistory.past) (db:DB.state{Ag.linked ep v ts db})
  (pub:N.public_setup) (clock:FStar.SizeT.t) (rd:Atlas.KeySchedule.ActiveServerHelloIngress.reader) (xs:list I.leaf)
  (img:R.image{snd (R.replay pub clock rd xs id pc.base.log) == Some img /\ img.stage == R.Finished /\
    img.alg == ep.conn.cs_model.model_record.record_write.alg /\ ep.pc == Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick img.ticks)}) :
  Lemma (match locate pub clock rd xs codec mac pc id cap with | None -> False | Some out ->
    out.reply == After.reply_at codec ep cap /\ out.through == After.through codec ep /\ F.writer_tick mac pc id == Some out.ops) =
  traffic n ep v ts db;
  let h = ep.conn.cs_model.model_handshake in let Some key = h.hs_keys.ks_server_handshake_traffic in
  let _,body,wire = codec img.alg key.traffic_secret h.hs_transcript in ()

module T = Atlas.KeySchedule.ActiveChronology
module E = SSProve.Stopped
module D = SSProve.Distribution
module C = Atlas.KeySchedule.ActiveAppController
module W = Atlas.KeySchedule.ActiveAppOriginWalk
module Cut = Atlas.KeySchedule.ActiveCut
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module HS = Atlas.KeySchedule.ActiveAppPeerHandshake
module Writer = Atlas.KeySchedule.ActiveAppPeerWriter
module Store = Atlas.KeySchedule.ActiveSharedSchedule
module Ext = TLS.StateExtension
module O = SSProve.Oracle

let observed (index:nat) (pc:F.state) (id offered cap:nat) (r:N.reply) : F.state =
  let a = N.Drive id offered cap in let s = pc.base in
  {base={s with log=(a,r)::s.log;monitor=J.advance_ticket index s.monitor J.Idle;arrivals=Plan.forget a s.arrivals};
   flights=(id,None)::pc.flights}

let command (index:nat) (pc:F.state) (id offered cap:nat) (out:output) : Atlas.KeySchedule.ActiveAppScheduler.code F.state =
  O.bind (Atlas.KeySchedule.Plan.program out.ops) (fun () -> O.Ret (observed index pc id offered cap out.reply))

let budget (index:nat) (pc:F.state) (id offered cap:nat) (out:output) :
  Lemma (SSProve.QueryBound.bounded (command index pc id offered cap out) 2) =
  Atlas.KeySchedule.Plan.bounded out.ops;
  SSProve.QueryBound.bind (Atlas.KeySchedule.Plan.program out.ops)
    (fun () -> O.Ret (observed index pc id offered cap out.reply)) 2 0

private let returned (p:TLS.Crypto.primitives) (track:N.agreement -> bool) (before:DB.state)
  (next:T.state Ep.local) (core:D.dist (E.result (unit & DB.state))) :
  Lemma (requires After.joint_step track p before (D.Return next) core)
    (ensures exists after. core == D.Return (E.Normal ((),after)) /\ J.ledger_for track next.past after /\
      Store.valid p after /\ Ext.extends before after) =
  eliminate exists (law:D.dist (T.state Ep.local & E.result (unit & DB.state))).
    D.map fst law == D.Return next /\ D.map snd law == core /\ D.supported law (After.coupled_rows track p before)
  with (match law with | D.Return (u,E.Normal ((),after)) ->
    introduce exists db. core == D.Return (E.Normal ((),db)) /\ J.ledger_for track next.past db /\
      Store.valid p db /\ Ext.extends before db with after and () | _ -> false_elim ())

private let hellos (ep:Ep.local{TLS13.Impl.Server.Types.server_end_to_end_invariant ep.conn}) (l:A.local)
  (sel:S.server_handshake_selection{Ag.anchored ep.conn l sel}) :
  Lemma (P.hello ep.conn.cs_model.model_handshake == A.hellos l.messages) =
  P.checkpoint ep.conn;
  assert (TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes TLS13.Spec.StateMachine.KeyIdentifiers.TH_SH ep.conn.cs_model.model_handshake ==
    Some (A.hellos l.messages)) by (FStar.Tactics.norm [delta_only [`%TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes;
      `%TLS13.Spec.StateMachine.Correspondence.append_handshake_bytes];iota;zeta]; FStar.Tactics.smt ())

let exponents (#n:nat) (mac:Mac.builder{Mac.realizes n mac}) (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees n p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees n parse}) (dh:TLS.Core.dh) (point:N.point)
  (ep:Ep.local{P.selected n ep /\ TLS13.Impl.Server.Types.server_end_to_end_invariant ep.conn})
  (v:F.entry{v.progress == F.Signed (F.transcript ep)}) (ts:Atlas.KeySchedule.ActiveAppPeerHistory.past)
  (db:DB.state{Store.valid p db /\ Ag.linked ep v ts db}) (after:DB.state{
    HS.run p parse dh db (F.operations mac v (F.transcript ep)) == D.Return (E.Normal ((),after))}) :
  Lemma (after.exponents == db.exponents) =
  eliminate exists (l:A.local) (sel:S.server_handshake_selection) (bit:bool).
    Ag.anchored ep.conn l sel /\ F.matches v l /\ F.tracked ts v l.shared bit db with (
      let server = Ag.complete n ep l sel in let tag = A.tag server in
      hellos ep l sel;
      TLS13.Impl.Server.Send.lemma_serialize_handshake_finished_len tag;
      F.finish_address n mac v server bit db (F.transcript ep);
      let _ = Writer.rows point server tag n p parse dh bit db in ())

module Quiet = Atlas.KeySchedule.ActiveAppQuiet
module Hist = Atlas.KeySchedule.ActiveAppPeerHistory
module L = Atlas.KeySchedule.ActiveAppStartupLedger
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Prov = Atlas.KeySchedule.ActiveCredentialUnion

private let prefix_length (b:B.bytes) (n:nat{n <= B.length b}) : Lemma (B.length (B.take n b) == n) = ()

let successor (e:C.setup) (z:W.state e) (id offered cap:nat{let w = (fst (fst z)).world in cap <= w.output_left /\ w.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server /\ Ep.Server? c.local.pc})
  (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap{q.draws == []})
  (after:DB.state{let st,db = fst z in let av = min offered (B.length c.pending) in
    let u = T.driven e.kernel st id c av cap (min e.limits.per_drive st.world.work_left) (N.Drive id offered cap) q in
    J.ledger_for (Origin.policy Ep.project st) u.past after /\ Ext.extends db after /\ Store.valid e.pr after /\ after.exponents == db.exponents})
  (_:unit{match c.local.pc with | Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick _) -> True | _ -> False}) :
  Tot (u:W.state e{let st = fst (fst z) in let av = min offered (B.length c.pending) in
    fst (fst u) == T.driven e.kernel st id c av cap (min e.limits.per_drive st.world.work_left) (N.Drive id offered cap) q /\
    snd (fst u) == after /\ F.control e u == observed e.index (F.control e z) id offered cap (N.Output q.emitted q.outcome)}) =
  let st,db = fst z in let w = st.world in let pc = F.control e z in let xs = snd z in
  let a = N.Drive id offered cap in let av = min offered (B.length c.pending) in let work = min e.limits.per_drive w.work_left in
  prefix_length c.pending av; let input = B.take av c.pending in
  let native = T.driven e.kernel st id c av cap work a q in let tick = Cut.Ran id c input cap work q in
  let t = Proj.tick Ep.project tick in let ts = Proj.trace Ep.project st.past in
  Quiet.drive_counters e.index e.limits e.kernel st (Quiet.replay e.limits w.public_log) id c offered cap q;
  assert (Proj.trace Ep.project native.past == t::ts /\ Origin.issued t == None);
  assert (L.offer_at tick == None /\ Plan.entry tick == None /\ J.event_of tick == J.Idle);
  let same (v:N.agreement) : Lemma (Origin.policy Ep.project native v == Origin.policy Ep.project st v) = () in
  FStar.Classical.forall_intro same; assert (L.ledger native after);
  C.rooted db after; Hist.offer_step e.dh ts t db after;
  FStar.List.Tot.Properties.append_l_nil w.rng;
  assert (C.valid e.limits e.pr e.dh native after);
  Atlas.KeySchedule.ActiveSessionChain.drive_table w id c av cap work q;
  let rest:F.cache = (id,None)::xs in
  let each (j:N.sid) : Lemma (Ag.origin_at native after rest j) =
    match F.lookup j rest with | None -> () | Some slot ->
    assert (j <> id /\ F.lookup j xs == Some slot); assert (Ag.linked_at e z j);
    let Some cell = w.at j in assert (native.world.at j == Some cell);
    Ag.preserve e.pr ts t cell.local cell.local slot slot.progress db after in
  FStar.Classical.forall_intro each;
  let sound (j:N.sid) (v:F.entry) : Lemma (F.lookup j rest == Some v ==> exists key bit. F.tracked (t::ts) v key bit after) =
    introduce _ ==> _ with (
      let Some cell = native.world.at j in
      eliminate exists (l:A.local) (sel:S.server_handshake_selection) (bit:bool).
        Ag.anchored cell.local.conn l sel /\ F.matches v l /\ F.tracked (t::ts) v l.shared bit after
      with (introduce exists key b. F.tracked (t::ts) v key b after with l.shared bit and ())) in
  FStar.Classical.forall_intro_2 sound; (native,after),rest

module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module H = Atlas.KeySchedule.Plan
module SZ = FStar.SizeT
open FStar.Real

module Nodes = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH
module Check = Atlas.KeySchedule.ActivePairPrivateGenerate

let authorized (parse:TLS.Check.transcript) (mac:Mac.builder) (v:F.entry) =
  match v.progress with | F.Signed before ->
    let x = DH.encode v.peer in let hello = X.from_bytes v.transcript in
    Check.matches parse x v.own hello && Check.matches parse x v.own (mac (X.from_bytes before) v.server.value)
  | _ -> false

private let selected_authorized (#n:nat) (mac:Mac.builder{Mac.realizes n mac}) (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees n parse})
  (ep:Ep.local{P.selected n ep /\ TLS13.Impl.Server.Types.server_end_to_end_invariant ep.conn})
  (v:F.entry{v.progress == F.Signed (F.transcript ep)}) (ts:Hist.past) (db:DB.state{Ag.linked ep v ts db}) :
  Lemma (authorized parse mac v) =
  eliminate exists (l:A.local) (sel:S.server_handshake_selection) (bit:bool).
    Ag.anchored ep.conn l sel /\ F.matches v l /\ F.tracked ts v l.shared bit db with (
      let server = Ag.complete n ep l sel in let tag = A.tag server in
      hellos ep l sel;
      TLS13.Impl.Server.Send.lemma_serialize_handshake_finished_len tag;
      Atlas.KeySchedule.ActiveAppCoreTest.compatible n parse server.messages tag;
      Mac.correspondence n mac (F.transcript ep) (A.sht server);
      assert (v.server.value == X.encode (A.sht server));
      let fin = mac (X.from_bytes (F.transcript ep)) v.server.value in
      X.bytes_roundtrip fin;
      assert (X.to_bytes fin == A.finished server.messages tag);
      let x = DH.encode v.peer in let y = v.own in let hello = X.from_bytes v.transcript in
      assert (Nodes.compatible parse x y hello fin);
      assert (Check.matches parse x y hello /\ Check.matches parse x y fin))

let dispatch (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (xs:list I.leaf) (codec:P.functions n) (mac:Mac.builder) (e:C.setup) (rest:CW.drive e) : CW.drive e =
  fun pc a -> match a with | N.Drive id offered cap ->
    (match locate pub clock rd xs codec mac pc id cap,F.lookup id pc.flights with
     | Some out,Some v -> if authorized e.parse mac v then command e.index pc id offered cap out else rest pc a
     | _,_ -> rest pc a) | _ -> rest pc a

module Cmd = Atlas.KeySchedule.ActiveAppDispatchNormal
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module OW = Atlas.KeySchedule.ActiveAppOriginWriter

let controller (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) : CW.drive e =
  Cmd.dispatch keys bs f clock expand limit e
    (dispatch pub clock f.reader (I.leaves (Alias.directory bs)) f.protected.finished f.mac e rest)

private let route (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (z:W.state e{Client.both pub clock f.reader e.kernel (fst (fst z)).world})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap) /\ Some? (F.lookup id (snd z))})
  (img:R.image{snd (R.replay pub clock f.reader (I.leaves (Alias.directory bs)) id (F.control e z).base.log) == Some img /\ img.stage == R.Finished}) :
  Lemma (let pc = F.control e z in let a = N.Drive id offered cap in
    controller keys bs f clock expand limit e rest pc a ==
    dispatch pub clock f.reader (I.leaves (Alias.directory bs)) f.protected.finished f.mac e rest pc a) =
  let xs = I.leaves (Alias.directory bs) in let pc = F.control e z in
  let next = dispatch pub clock f.reader xs f.protected.finished f.mac e rest in
  OW.command keys bs f clock expand limit e next z id offered cap;
  let Some slot = F.lookup id pc.flights in
  assert (R.install_at pub clock f.reader xs n pc id == None /\ R.locate pub clock f.reader xs n pc id == None)

private let scored (e:C.setup) (pc:F.state) (id offered cap:nat) (out:output) (db after:DB.state{
  E.run (H.program out.ops) (C.step e) db == D.Return (E.Normal ((),after))}) (test:E.result (F.state & DB.state) -> Tot real) :
  Lemma (D.expect (E.run (command e.index pc id offered cap out) (C.step e) db) test ==
    test (E.Normal (observed e.index pc id offered cap out.reply,after))) =
  [@@FStar.Attributes.inline_let_vc] let resume (_:unit) : Atlas.KeySchedule.ActiveAppScheduler.code F.state = O.Ret (observed e.index pc id offered cap out.reply) in
  assert (command e.index pc id offered cap out == O.bind (H.program out.ops) resume) by (FStar.Tactics.trefl ());
  assert (Bind.scored resume (C.step e) test (E.Normal ((),after)) == test (E.Normal (observed e.index pc id offered cap out.reply,after)));
  Bind.bound_run (H.program out.ops) resume (C.step e) db test

let resident_normal (e:C.setup) (mac:Mac.builder) (pc:F.state) (id offered cap:nat)
  (v:F.entry{authorized e.parse mac v}) (before:B.bytes{v.progress == F.Signed before})
  (out:output{out.ops == F.operations mac v before}) (db:DB.state{CW.inv e pc db})
  (master:TLS.Store.stored{Store.key db (H.address (F.nodes v).master) == Some master}) :
  Lemma (CW.normal e (command e.index pc id offered cap out) db) =
  let x = DH.encode v.peer in let y = v.own in let hello = X.from_bytes v.transcript in
  let fin = mac (X.from_bytes before) v.server.value in let r = Nodes.make_nodes x y hello fin in
  assert ((F.nodes v).master == r.master);
  let after = HS.application e.pr e.parse (DH.completion e.dh) x y hello fin r master db in
  scored e pc id offered cap out db after (fun _ -> 1.0R);
  Cmd.live e (command e.index pc id offered cap out) db

let backed (pc:F.state) (db:DB.state) =
  forall id v. F.lookup id pc.flights == Some v ==> Some? (Store.key db (H.address (F.nodes v).master))

let backed_frame (pc:F.state) (db after:DB.state{backed pc db /\ Ext.extends db after}) :
  Lemma (backed pc after) =
  let one (id:N.sid) (v:F.entry) : Lemma (F.lookup id pc.flights == Some v ==>
    Some? (Store.key after (H.address (F.nodes v).master))) =
    introduce _ ==> _ with (
      let h = H.address (F.nodes v).master in let Some master = Store.key db h in
      Ext.lookup db after (TLS.Handles.name_of h) h master) in
  FStar.Classical.forall_intro_2 one

let synchronized_backed (e:C.setup) (z:W.state e) :
  Lemma (backed (F.control e z) (snd (fst z))) =
  let st,db = fst z in let ts = Proj.trace Ep.project st.past in
  let one (id:N.sid) (v:F.entry) : Lemma (F.lookup id (snd z) == Some v ==>
    Some? (Store.key db (H.address (F.nodes v).master))) =
    introduce _ ==> _ with (
      eliminate exists key bit. F.tracked ts v key bit db with ()) in
  FStar.Classical.forall_intro_2 one

let dispatch_normal (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (xs:list I.leaf) (codec:P.functions n) (mac:Mac.builder) (e:C.setup) (rest:CW.drive e)
  (pc:F.state) (a:N.action{CW.enabled e pc a}) (db:DB.state{CW.inv e pc db /\ backed pc db})
  (_:unit{CW.normal e (rest pc a) db}) :
  Lemma (CW.normal e (dispatch pub clock rd xs codec mac e rest pc a) db) =
  match a with | N.Drive id offered cap ->
    (match locate pub clock rd xs codec mac pc id cap,F.lookup id pc.flights with
     | Some out,Some v -> if authorized e.parse mac v then (
       let F.Signed before = v.F.progress in
       let Some img = snd (R.replay pub clock rd xs id pc.base.log) in
       assert (packet codec mac img.R.alg img.R.ticks v cap == Some out);
       let Some master = Store.key db (H.address (F.nodes v).master) in
       resident_normal e mac pc id offered cap v before out db master)
     | _,_ -> ())
  | _ -> ()

private let singleton (e:C.setup) (go:CW.drive e) (z u:W.state e)
  (a:N.action{CW.enabled e (F.control e z) a})
  (_:unit{T.step e.limits e.kernel (fst (fst z)) a == D.Return (fst (fst u)) /\
    (forall r. D.expect (E.run (go (F.control e z) a) (C.step e) (snd (fst z))) r ==
      r (E.Normal (F.control e u,snd (fst u))))}) :
  Tot (d:D.dist (W.branch e){G.coupled e go z a 0.0R d /\ D.probability d Inr? == 0.0R}) =
  let b:W.branch e = Inl u in
  assert (W.boundary e b == (fst (fst u),E.Normal (F.control e u,snd (fst u))));
  D.Return b

private let bind_one (#a #b:Type0) (x:a) (k:a -> D.dist b) :
  Lemma (D.bind (D.Return x) k == k x) = ()

private let normal (#a:Type0) (d:D.dist (E.result (unit & a)){exists v. d == D.Return (E.Normal ((),v))}) :
  v:a{d == D.Return (E.Normal ((),v))} =
  match d with | D.Return (E.Normal ((),v)) -> v | _ -> false_elim ()

let law (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ Atlas.KeySchedule.Primitives.agrees n e.pr /\ Atlas.KeySchedule.Transcript.agrees n e.parse})
  (expand:Write.expansions) (limit:nat) (rest:CW.drive e)
  (z:W.state e{Client.both pub clock f.reader e.kernel (fst (fst z)).world}) (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap)})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server /\ P.selected n c.local /\
    Ep.synchronized c.local /\ TLS13.Impl.Server.Types.server_end_to_end_invariant c.local.conn})
  (cred:Alias.binding keys{FStar.List.Tot.memP cred bs /\ (match c.local.conn.cs_model.model_config.config_server with
    | Some cfg -> cfg.S.server_credential_identity == cred.leaf | None -> False)})
  (v:F.entry{F.lookup id (snd z) == Some v /\ v.progress == F.Signed (F.transcript c.local)})
  (img:R.image{snd (R.replay pub clock f.reader (I.leaves (Alias.directory bs)) id (F.control e z).base.log) == Some img /\ img.stage == R.Finished /\
    img.alg == c.local.conn.cs_model.model_record.record_write.alg /\ c.local.pc == Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick img.ticks)})
  (_:unit{match c.local.conn.cs_model.model_handshake.hs_certificate_verify with
    | Some cv -> TLS13.Wire.Semantics.certificateVerify_scheme cv == TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False}) :
  Tot (d:D.dist (W.branch e){G.coupled e (controller keys bs f clock expand limit e rest)
    z (N.Drive id offered cap) 0.0R d /\ D.probability d Inr? == 0.0R}) =
  let st = fst (fst z) in let db = snd (fst z) in let w = st.world in let a = N.Drive id offered cap in
  let pc = F.control e z in let src = Atlas.KeySchedule.ActiveServerFlightLaw.source keys cred c.local.conn.cs_model.model_config in
  let point = src.cred.verification_point in let xs = I.leaves (Alias.directory bs) in let ts = Proj.trace Ep.project st.past in
  Quiet.decide e.limits e.kernel w (Quiet.replay e.limits w.public_log) a;
  assert (Ag.linked_at e z id);
  let av = min offered (B.length c.pending) in let work = min e.limits.per_drive w.work_left in prefix_length c.pending av;
  End.production keys bs f clock tail () e.limits w id c cred offered cap;
  let q = P.issue f.protected.installs f.protected.finished point c.local av cap in
  After.reply_exact f.protected.installs f.protected.finished point c.local av cap;
  let next = T.driven e.kernel st id c av cap work a q in
  T.driven_step e.limits e.kernel st id offered cap c;
  assert (e.kernel.drive c.side c.local w.rng (B.take av c.pending) cap work == D.Return q);
  assert (T.drive_result e.kernel st id c av cap work a q == D.Return next);
  bind_one #(N.quantum Ep.local c.side av cap) #(T.state Ep.local) q (T.drive_result e.kernel st id c av cap work a);
  assert (T.step e.limits e.kernel st a == D.Return next);
  exact f.protected.finished f.mac c.local pc id cap v ts db pub clock f.reader xs img;
  selected_authorized #n f.mac e.parse c.local v ts db;
  let Some out = locate pub clock f.reader xs f.protected.finished f.mac pc id cap in
  let dh = Atlas.KeySchedule.DH.completion e.dh in let core = HS.run e.pr e.parse dh db out.ops in
  Ag.finished keys bs f clock tail () e.limits st id c cred offered cap pc v e.pr e.parse dh db;
  returned e.pr (Origin.policy Ep.project st) db next core;
  let after = normal core in
    exponents #n f.mac e.pr e.parse dh point c.local v ts db after;
    let Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick _) = c.local.pc in
    let u = successor e z id offered cap c q after () in
    route keys bs f clock expand limit e rest z id offered cap img;
    let go = controller keys bs f clock expand limit e rest in
    assert (F.lookup id pc.flights == Some v /\ authorized e.parse f.mac v);
    assert (dispatch pub clock f.reader xs f.protected.finished f.mac e rest pc a == command e.index pc id offered cap out)
      by (FStar.Tactics.norm [delta_only [`%dispatch];iota;zeta]; FStar.Tactics.smt ());
    assert (go pc a == command e.index pc id offered cap out);
    assert (out.reply == N.Output q.emitted q.outcome);
    assert (F.control e u == observed e.index pc id offered cap out.reply /\ snd (fst u) == after);
    assert (E.run (H.program out.ops) (C.step e) db == D.Return (E.Normal ((),after)));
    let right (r:E.result (F.state & DB.state) -> Tot real) : Lemma
      (D.expect (E.run (go pc a) (C.step e) db) r == r (E.Normal (F.control e u,snd (fst u)))) =
      scored e pc id offered cap out db after r in
    FStar.Classical.forall_intro right; singleton e go z u a ()
