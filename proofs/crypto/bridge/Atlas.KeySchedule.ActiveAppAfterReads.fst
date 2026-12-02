module Atlas.KeySchedule.ActiveAppAfterReads

module A = Atlas.KeySchedule.Adaptive
module Ag = Atlas.KeySchedule.ActiveAgreement
module B = TLS.Components
module Byte = TLS13.Bytes
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution
module DH = Atlas.KeySchedule.DH
module DX = Atlas.KeySchedule.DHExecution
module E = SSProve.Stopped
module Exec = Atlas.KeySchedule.AdaptiveExecution
module K = TLS.Store
module L = FStar.List.Tot
module M = Atlas.KeySchedule.Derivations
module N = Atlas.KeySchedule.NoPSKExecution
module O = SSProve.Oracle
module P = Atlas.KeySchedule.Plan
module S = Atlas.KeySchedule.ActiveSharedSchedule
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module X = Atlas.KeySchedule.Encoding
module Core = TLS.Core
module Ho = SSProve.Hoare
module Ext = TLS.StateExtension

let middle (p:TLS.Crypto.primitives) (f:Atlas.KeySchedule.X25519.functions) (c s:C.x25519_private) (hello:TLS.Types.bytes) =
  let x = DH.encode (f.public c) in let y = DH.encode (f.public s) in
  let shared = DH.shared f (DH.encode c) y in
  P.finish p (DX.combined f c s) (N.handshake_witnesses (N.make_nodes x y hello hello) (M.no_psk p shared hello hello))

private let at_return (#a:Type0) (d:D.dist (E.result (a & B.state))) (v:a) (s:B.state) (post:a -> B.state -> prop) :
  Lemma (requires d == D.Return (E.Normal (v,s)) /\ D.supported d (Ho.outcome post))
    (ensures post v s) = ()

private let valid_middle (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript)
  (f:Atlas.KeySchedule.X25519.functions{Atlas.KeySchedule.X25519.realizes f}) (c s:C.x25519_private) (hello:TLS.Types.bytes) :
  Lemma (requires N.compatible parse (DH.encode (f.public c)) (DH.encode (f.public s)) hello hello)
    (ensures S.valid p (middle p f c s hello)) =
  let x = DH.encode (f.public c) in let y = DH.encode (f.public s) in
  let dh = DH.completion f in let handler = P.checked_handler p parse dh in
  let pre = DX.written f s (DX.written f c B.initial) in let db = DX.combined f c s in
  TLS.StateInvariant.initial 0; TLS.Provenance.initial p; TLS.DirectLogs.initial Core.real_policy;
  TLS.CoreProvenance.same_stores p 0 B.initial pre;
  assert (S.valid p pre);
  DX.combine_initialized p f c s;
  E.run_invoke (Core.Combine x y) (P.handler p dh) pre;
  S.checked p parse dh (Core.Combine x y) pre;
  assert (handler (Core.Combine x y) pre == D.Return (E.Normal (TLS.Handles.dh_handle x y,db)));
  assert (S.valid p db);
  let r = N.make_nodes x y hello hello in let shared = DH.shared f (DH.encode c) y in
  let m = M.no_psk p shared hello hello in let es = N.handshake_witnesses r m in
  N.initialized p f c s; N.materialized p db x y shared hello hello r;
  N.authorized parse x y hello hello r; N.commands_match r m;
  Exec.shapes x y hello hello (N.make_nodes x y hello []) r m;
  FStar.List.Tot.Properties.append_mem_forall es (N.application_witnesses r m);
  introduce forall (e:P.entry). L.mem e es ==> P.authorized parse e.operation with
    (if L.mem e es then P.operation_member e (N.witnesses r m));
  P.run_checked p parse dh db es;
  let program = P.program (P.operations es) in
  Ho.invariant program handler (S.valid p) (S.checked p parse dh) db;
  Ho.sound program handler (fun _ next -> S.valid p next) db;
  assert (E.run program handler db == D.Return (E.Normal ((),P.finish p db es)));
  at_return (E.run program handler db) () (P.finish p db es) (fun _ next -> S.valid p next);
  assert (middle p f c s hello == P.finish p db es)

let interleaved (#a:Type0) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript)
  (f:Atlas.KeySchedule.X25519.functions{Atlas.KeySchedule.X25519.realizes f}) (c s:C.x25519_private) (hello:TLS.Types.bytes)
  (between:O.code Core.request Core.response a) :
  Lemma (requires N.compatible parse (DH.encode (f.public c)) (DH.encode (f.public s)) hello hello)
    (ensures (let start = middle p f c s hello in
      D.supported (E.run between (P.checked_handler p parse (DH.completion f)) start)
        (Ho.outcome #a (fun _ next -> S.valid p next /\ Ext.extends start next)))) =
  [@@FStar.Attributes.inline_let_vc] let start = middle p f c s hello in
  [@@FStar.Attributes.inline_let_vc] let dh = DH.completion f in
  [@@FStar.Attributes.inline_let_vc] let handler = P.checked_handler p parse dh in
  valid_middle p parse f c s hello;
  Ho.invariant between handler (S.valid p) (S.checked p parse dh) start;
  Ho.sound between handler (fun _ next -> S.valid p next) start;
  S.suffix p parse dh start between;
  Ho.join (E.run between handler start) (fun _ next -> S.valid p next) (fun _ next -> Ext.extends start next)
    (fun _ next -> S.valid p next /\ Ext.extends start next)

private let same_prefix p x y shared hello fin :
  Lemma (N.handshake_witnesses (N.make_nodes x y hello hello) (M.no_psk p shared hello hello) ==
    N.handshake_witnesses (N.make_nodes x y hello fin) (M.no_psk p shared hello fin)) =
  let a = N.make_nodes x y hello hello in let b = N.make_nodes x y hello fin in
  assert (a.early == b.early /\ a.early_salt == b.early_salt /\ a.handshake == b.handshake /\
    a.handshake_salt == b.handshake_salt /\ a.master == b.master /\
    a.client_handshake == b.client_handshake /\ a.server_handshake == b.server_handshake);
  assert (N.handshake_witnesses a (M.no_psk p shared hello hello) ==
    N.handshake_witnesses b (M.no_psk p shared hello fin)) by
    (FStar.Tactics.norm [delta_only [`%N.handshake_witnesses; `%N.witnesses; `%L.splitAt; `%fst; `%M.no_psk];iota;zeta;primops];
     FStar.Tactics.smt ())

// Interleaving may have populated either application row already. Execute only
// the two application Expands on the current shared store, without a new Combine.
let rows (point:Atlas.KeySchedule.ActiveHandshake.point) (client:Ag.local{Ag.client client})
  (server:Ag.local{Ag.server server /\ Ag.same_hellos client.messages server.messages})
  (tag:TLS13.Wire.Generated.Finished.finished)
  (limit:nat{Byte.length (Ag.hellos server.messages) <= limit /\ Byte.length (Ag.finished server.messages tag) <= limit})
  (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees limit parse})
  (f:Atlas.KeySchedule.X25519.functions{Atlas.KeySchedule.X25519.realizes f}) (db:B.state{S.valid p db}) :
  Lemma (requires TLS.StateExtension.extends (middle p f client.seed server.seed (X.from_bytes (Ag.hellos server.messages))) db)
    (ensures (let msg = server.messages in let x = DH.encode msg.client_public in let y = DH.encode msg.server_public in
      let hello = X.from_bytes (Ag.hellos msg) in let fin = X.from_bytes (Ag.finished msg tag) in
      let r = N.make_nodes x y hello fin in let m = M.no_psk p (X.encode server.shared) hello fin in
      let next = S.finish p db (N.application_witnesses r m) in
      E.run (P.program (A.application_commands r)) (P.checked_handler p parse (DH.completion f)) db == D.Return (E.Normal ((),next)) /\
      Test.real_rows (Ag.observation point server tag) next /\ S.valid p next)) =
  let msg = server.messages in let x = DH.encode msg.client_public in let y = DH.encode msg.server_public in
  let hello = X.from_bytes (Ag.hellos msg) in let fin = X.from_bytes (Ag.finished msg tag) in
  let shared = X.encode server.shared in let m = M.no_psk p shared hello fin in let r = N.make_nodes x y hello fin in
  let es = N.application_witnesses r m in let small = middle p f client.seed server.seed hello in
  C.lemma_x25519_shared_agreement client.seed server.seed msg.client_public msg.server_public;
  DH.roundtrip client.seed; DH.roundtrip msg.server_public;
  assert (f.public client.seed == msg.client_public /\ f.public server.seed == msg.server_public /\
    DH.shared f (DH.encode client.seed) y == shared);
  N.initialized p f client.seed server.seed; same_prefix p x y shared hello fin;
  N.materialized p (DX.combined f client.seed server.seed) x y shared hello fin r;
  Test.compatible limit parse msg tag; N.authorized parse x y hello fin r; N.commands_match r m;
  Exec.shapes x y hello fin (N.make_nodes x y hello []) r m;
  FStar.List.Tot.Properties.append_mem_forall (N.handshake_witnesses r m) es;
  introduce forall (e:P.entry). L.mem e es ==> P.authorized parse e.operation with
    (if L.mem e es then P.operation_member e (N.witnesses r m));
  introduce forall h. Some? (S.key small h) ==> S.key db h == S.key small h with
    (match S.key small h with | Some v -> TLS.StateExtension.lookup small db (TLS.Handles.name_of h) h v | None -> ());
  S.execute p parse (DH.completion f) small db es;
  let final = P.finish p small es in let next = S.finish p db es in
  assert (P.operations es == A.application_commands r);
  assert (E.run (P.program (A.application_commands r)) (P.checked_handler p parse (DH.completion f)) db == D.Return (E.Normal ((),next)));
  let c = P.address r.client_application in let s = P.address r.server_application in
  assert (S.key next c == S.key final c /\ S.key next s == S.key final s);
  M.correspondence limit p server.shared (Ag.hellos msg) (Ag.finished msg tag);
  Atlas.KeySchedule.ActiveAppOutputChallenge.local_addresses point server tag;
  let v = Ag.observation point server tag in
  assert (m.client_application == X.encode v.app.client_app /\ m.server_application == X.encode v.app.server_app);
  assert (Test.real_rows v next)

module Prod = Atlas.KeySchedule.ActiveProductionLaw
module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module Net = Atlas.KeySchedule.ActiveHandshake
module Server = Atlas.KeySchedule.ActiveServer
module CS = TLS13.Spec.StateMachine

// Use the plaintext Finished body from the writer, never the capped
// ciphertext prefix or the private application keys in a milestone.
let through (#limit:nat) (codec:Prod.functions limit) (ep:EP.local{Prod.selected limit ep}) :
  t:Byte.bytes{Byte.length t <= limit} =
  let m = ep.conn.cs_model in let h = m.model_handshake in
  let Some traffic = h.hs_keys.ks_server_handshake_traffic in
  let _,body,_ = codec m.model_record.record_write.alg traffic.traffic_secret h.hs_transcript in
  Byte.append h.hs_transcript body

let writer (#limit:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables limit) (codec:Prod.functions limit)
  (point:Net.point) (ep:EP.local{Prod.selected limit ep}) (av cap:nat)
  (server:Ag.local) (sel:CS.server_handshake_selection) :
  Lemma (requires (let h = ep.conn.cs_model.model_handshake in
    Server.local_receipt server ep.conn sel /\ h.hs_transcript == Ag.pre_finished server.messages /\
    (match h.hs_certificate_verify with | Some cv -> TLS13.Wire.Semantics.certificateVerify_scheme cv ==
      TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False) /\ Prod.coherent h))
    (ensures (let tag = Ag.tag server in
      Prod.hello ep.conn.cs_model.model_handshake == Ag.hellos server.messages /\
      through codec ep == Ag.finished server.messages tag /\
      (Prod.issue tab codec point ep av cap).milestones == [Net.ProducedServerFinished (Ag.observation point server tag)])) =
  let st = ep.conn in let h = st.cs_model.model_handshake in
  let Some traffic = h.hs_keys.ks_server_handshake_traffic in
  let fin,body,_ = codec st.cs_model.model_record.record_write.alg traffic.traffic_secret h.hs_transcript in
  let t = Byte.append h.hs_transcript body in
  Server.legitimate server st sel;
  assert (TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes TLS13.Spec.StateMachine.KeyIdentifiers.TH_SH h ==
    Some (Ag.hellos server.messages));
  Atlas.KeySchedule.Reachable.base_secrets st server.shared;
  Atlas.KeySchedule.Reachable.server_handshake_material st server.shared (Ag.hellos server.messages) traffic;
  assert (fin == Ag.tag server /\ t == Ag.finished server.messages fin);
  Prod.exact tab point h fin t;
  assert (Atlas.KeySchedule.ActiveServerMilestone.observation point h fin == Some (Ag.observation point server fin));
  assert ((Prod.issue tab codec point ep av cap).milestones == Prod.events (Prod.observation tab point h t))

private let allowance (offered available:nat) : n:nat{n <= available /\ n == min offered available} =
  min offered available

let scheduled_rows (#limit:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables limit) (codec:Prod.functions limit)
  (src:Atlas.KeySchedule.ActiveAuthBranches.source) (b:Net.limits) (w:Net.world EP.local)
  (tail:Net.kernel EP.local) (i:Net.sid)
  (c:Net.cell EP.local{w.at i == Some c /\ c.side == Net.Server /\ c.live /\ Prod.selected limit c.local /\
    EP.synchronized c.local /\ TLS13.Impl.Server.Types.server_end_to_end_invariant c.local.conn /\
    c.local.conn.cs_model.model_config == src.cfg})
  (o cap:nat{cap <= w.output_left /\ w.work_left > 0})
  (client:Ag.local{Ag.client client}) (server:Ag.local{Ag.same_hellos client.messages server.messages})
  (sel:CS.server_handshake_selection) (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees limit parse})
  (f:Atlas.KeySchedule.X25519.functions{Atlas.KeySchedule.X25519.realizes f}) (db:B.state{S.valid p db}) :
  Lemma (requires (let h = c.local.conn.cs_model.model_handshake in
    Server.local_receipt server c.local.conn sel /\ h.hs_transcript == Ag.pre_finished server.messages /\
    (match h.hs_certificate_verify with | Some cv -> TLS13.Wire.Semantics.certificateVerify_scheme cv ==
      TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False) /\
    Ext.extends (middle p f client.seed server.seed (X.from_bytes (Prod.hello h))) db))
    (ensures (let h = c.local.conn.cs_model.model_handshake in let point = src.cred.verification_point in
      let hello = X.from_bytes (Prod.hello h) in let fin = X.from_bytes (through codec c.local) in
      let r = N.make_nodes (DH.encode (f.public client.seed)) (DH.encode (f.public server.seed)) hello fin in
      let m = M.no_psk p (X.encode server.shared) hello fin in let next = S.finish p db (N.application_witnesses r m) in
      let av = allowance o (Byte.length c.pending) in let q = Prod.issue tab codec point c.local av cap in
      let act = Net.Drive i o cap in let v = Ag.observation point server (Ag.tag server) in
      Net.step b (Prod.kernel tab codec point tail) w act == Net.drive_answer w i c av cap (allowance b.per_drive w.work_left) act q /\
      q.milestones == [Net.ProducedServerFinished v] /\
      E.run (P.program (A.application_commands r)) (P.checked_handler p parse (DH.completion f)) db ==
        D.Return (E.Normal ((),next)) /\ Test.real_rows v next /\ S.valid p next)) =
  let av = allowance o (Byte.length c.pending) in let point = src.cred.verification_point in
  Prod.scheduled tab codec tail src b w i c o cap;
  Prod.native tab codec src c.local av cap;
  Prod.checkpoint c.local.conn;
  Server.legitimate server c.local.conn sel;
  writer tab codec point c.local av cap server sel;
  assert (Byte.length (Prod.hello c.local.conn.cs_model.model_handshake) <= limit);
  assert (Byte.length (through codec c.local) <= limit);
  rows point client server (Ag.tag server) limit p parse f db

module Game = Atlas.KeySchedule.ActiveAppPlanGame
module Master = Atlas.KeySchedule.ActiveAppMasterPrefix
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module Guard = Atlas.KeySchedule.ActiveAppGuardedTest
module Sim = TLS.OutputSimulator
module Out = TLS.OutputFunctionality
module Q = SSProve.QueryBound

// Only the Finished checkpoint changes after the handshake reads; the
// honest master address to protect in the simulator is already determined.
let ideal_suffix (#a:Type0) (e:Game.context) (test:Bind.test a) (k:unit -> O.code Core.request Core.response a)
  (fuel:nat{Q.bounded (k ()) fuel}) (u:Sim.state) (db:Out.state) :
  Lemma (requires Master.master (N.make_nodes e.x e.y e.hello []) u /\
    Guard.vacant (Game.c e) (Game.s e) db /\ Game.unread e k)
    (ensures Game.test_gap e test (O.bind (P.program (A.application_commands e.r)) k) u db (Game.cost db fuel)) =
  let first = N.make_nodes e.x e.y e.hello [] in let r = e.r in
  assert (first.early == r.early /\ first.early_salt == r.early_salt /\ first.handshake == r.handshake /\
    first.handshake_salt == r.handshake_salt /\ first.master == r.master);
  assert (Master.master r u);
  Game.application e test k fuel u db

module Chron = Atlas.KeySchedule.ActiveChronology
module Tick = Atlas.KeySchedule.ActiveAppIssuingTick
module Cut = Atlas.KeySchedule.ActiveCut
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge

private let reported (pair:Tick.pair) (first:option Tick.position) (next:Chron.state EP.local) =
  Tick.first pair next.past == first /\ (forall future. Tick.first pair (L.append future next.past) == first)

private let supported_return (#a:Type0) (d:D.dist a) (v:a) (ok:a -> prop) :
  Lemma (requires d == D.Return v /\ ok v) (ensures D.supported d ok) = ()

private let first_report (#s:Type0) (pair:Tick.pair) (i:Net.sid) (tick:Cut.tick s{Tick.report pair tick == Some i})
  (past:list (Cut.tick s)) : Lemma (Tick.first pair (tick::past) ==
    (match Tick.first pair past with | None -> Some (L.length past,i) | Some pos -> Some pos)) =
  match Tick.first pair past with | None | Some _ -> ()

let issuance (#limit:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables limit) (codec:Prod.functions limit)
  (point:Net.point) (b:Net.limits) (st:Chron.state EP.local) (tail:Net.kernel EP.local) (i:Net.sid)
  (c:Net.cell EP.local{st.world.at i == Some c /\ c.side == Net.Server /\ c.live /\ Prod.selected limit c.local})
  (o cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0})
  (v:Net.agreement{(Prod.issue tab codec point c.local (allowance o (Byte.length c.pending)) cap).milestones ==
    [Net.ProducedServerFinished v]}) :
  Lemma (let k = Prod.kernel tab codec point tail in let act = Net.Drive i o cap in let pair = Pick.addresses v in
    let first = match Tick.first pair st.past with | None -> Some (L.length st.past,i) | Some pos -> Some pos in
    D.supported (Chron.step b k st act) (reported pair first)) =
  let k = Prod.kernel tab codec point tail in let act = Net.Drive i o cap in
  let av = allowance o (Byte.length c.pending) in let work = allowance b.per_drive st.world.work_left in
  let input = Byte.take av c.pending in let q = Prod.issue tab codec point c.local av cap in
  let next = Chron.driven k st i c av cap work act q in let pair = Pick.addresses v in
  let tick = Cut.Ran i c input cap work q in
  assert (Tick.report pair tick == Some i);
  assert (next.past == tick::st.past);
  first_report pair i tick st.past;
  assert (Some? (Tick.first pair next.past));
  introduce forall future. Tick.first pair (L.append future next.past) == Tick.first pair next.past with
    (Tick.stable pair next.past future);
  Chron.driven_step b k st i o cap c;
  assert (k.drive c.side c.local st.world.rng input cap work == D.Return q);
  assert (Chron.step b k st act == D.Return next);
  let first = match Tick.first pair st.past with | None -> Some (L.length st.past,i) | Some pos -> Some pos in
  assert (Tick.first pair next.past == first);
  assert (reported pair first next);
  supported_return (Chron.step b k st act) next (reported pair first)

module Joint = Atlas.KeySchedule.ActiveAppNominationJoint

let coupled_rows (track:Net.agreement -> bool) (p:TLS.Crypto.primitives) (before:B.state) (z:Chron.state EP.local & E.result (unit & B.state)) =
  match snd z with | E.Win -> False | E.Normal (_,db) -> Joint.ledger_for track (fst z).past db /\ S.valid p db /\ Ext.extends before db

let joint_step (track:Net.agreement -> bool) (p:TLS.Crypto.primitives) (db:B.state) (native:D.dist (Chron.state EP.local)) (core:D.dist (E.result (unit & B.state))) =
  exists (law:D.dist (Chron.state EP.local & E.result (unit & B.state))).
    D.map fst law == native /\ D.map snd law == core /\ D.supported law (coupled_rows track p db)

private let join_step (track:Net.agreement -> bool) (p:TLS.Crypto.primitives) (before:B.state) (after:B.state{S.valid p after}) (next:Chron.state EP.local) (native:D.dist (Chron.state EP.local))
  (core:D.dist (E.result (unit & B.state))) :
  Lemma (requires Joint.ledger_for track next.past after /\ Ext.extends before after /\ native == D.Return next /\
      core == D.Return (E.Normal ((),after))) (ensures joint_step track p before native core) =
  let z:Chron.state EP.local & E.result (unit & B.state) = next,E.Normal ((),after) in
  introduce exists (law:D.dist (Chron.state EP.local & E.result (unit & B.state))).
    D.map fst law == native /\ D.map snd law == core /\ D.supported law (coupled_rows track p before) with (D.Return z) and ()

let writer_step (#limit:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables limit) (codec:Prod.functions limit)
  (point:Net.point) (b:Net.limits) (st:Chron.state EP.local) (tail:Net.kernel EP.local) (i:Net.sid)
  (c:Net.cell EP.local{st.world.at i == Some c /\ c.side == Net.Server /\ c.live /\ Prod.selected limit c.local})
  (o cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0})
  (v:Net.agreement{(Prod.issue tab codec point c.local (allowance o (Byte.length c.pending)) cap).milestones == [Net.ProducedServerFinished v]})
  (track:Net.agreement -> bool) (p:TLS.Crypto.primitives) (db:B.state{Joint.ledger_for track st.past db})
  (after:B.state{Ext.extends db after /\ (track v ==> Test.real_rows v after) /\ S.valid p after})
  (core:D.dist (E.result (unit & B.state)){core == D.Return (E.Normal ((),after))}) :
  Lemma (joint_step track p db (Chron.step b (Prod.kernel tab codec point tail) st (Net.Drive i o cap)) core) =
  let k = Prod.kernel tab codec point tail in let act = Net.Drive i o cap in
  let av = allowance o (Byte.length c.pending) in let work = allowance b.per_drive st.world.work_left in
  let input = Byte.take av c.pending in let q = Prod.issue tab codec point c.local av cap in
  let next = Chron.driven k st i c av cap work act q in let tick = Cut.Ran i c input cap work q in
  Chron.driven_step b k st i o cap c;
  assert (k.drive c.side c.local st.world.rng input cap work == D.Return q);
  assert (Chron.step b k st act == D.Return next);
  let only (other:Net.agreement) : Lemma (track other /\ Joint.emitted other tick ==> Test.real_rows other after) =
    assert (Cut.emits other [Net.ProducedServerFinished v] == (other = v)) in
  FStar.Classical.forall_intro only; Joint.advance_for track st.past tick db after;
  join_step track p db after next (Chron.step b k st act) core

// Pair the native writer and the checked application subprogram, before
// sampling any next network action. Both sides continue from their own stores.
let production_joint (#limit:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables limit) (codec:Prod.functions limit)
  (src:Atlas.KeySchedule.ActiveAuthBranches.source) (b:Net.limits) (st:Chron.state EP.local)
  (tail:Net.kernel EP.local) (i:Net.sid)
  (c:Net.cell EP.local{st.world.at i == Some c /\ c.side == Net.Server /\ c.live /\ Prod.selected limit c.local /\
    EP.synchronized c.local /\ TLS13.Impl.Server.Types.server_end_to_end_invariant c.local.conn /\
    c.local.conn.cs_model.model_config == src.cfg})
  (o cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0})
  (client:Ag.local{Ag.client client}) (server:Ag.local{Ag.same_hellos client.messages server.messages})
  (sel:CS.server_handshake_selection) (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees limit parse})
  (f:Atlas.KeySchedule.X25519.functions{Atlas.KeySchedule.X25519.realizes f}) (track:Net.agreement -> bool)
  (db:B.state{S.valid p db /\ Joint.ledger_for track st.past db}) :
  Lemma (requires (let h = c.local.conn.cs_model.model_handshake in
    Server.local_receipt server c.local.conn sel /\ h.hs_transcript == Ag.pre_finished server.messages /\
    (match h.hs_certificate_verify with | Some cv -> TLS13.Wire.Semantics.certificateVerify_scheme cv ==
      TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False) /\
    Ext.extends (middle p f client.seed server.seed (X.from_bytes (Prod.hello h))) db))
    (ensures (let h = c.local.conn.cs_model.model_handshake in let point = src.cred.verification_point in
      let hello = X.from_bytes (Prod.hello h) in let fin = X.from_bytes (through codec c.local) in
      let r = N.make_nodes (DH.encode (f.public client.seed)) (DH.encode (f.public server.seed)) hello fin in
      let cmd = P.program (A.application_commands r) in let k = Prod.kernel tab codec point tail in
      joint_step track p db (Chron.step b k st (Net.Drive i o cap)) (E.run cmd (P.checked_handler p parse (DH.completion f)) db))) =
  let w = st.world in let h = c.local.conn.cs_model.model_handshake in let point = src.cred.verification_point in
  let hello = X.from_bytes (Prod.hello h) in let fin = X.from_bytes (through codec c.local) in
  let r = N.make_nodes (DH.encode (f.public client.seed)) (DH.encode (f.public server.seed)) hello fin in
  let m = M.no_psk p (X.encode server.shared) hello fin in let after = S.finish p db (N.application_witnesses r m) in
  let cmd = P.program (A.application_commands r) in
  let dh = DH.completion f in
  scheduled_rows tab codec src b w tail i c o cap client server sel p parse f db;
  assert (E.run cmd (P.checked_handler p parse dh) db == D.Return (E.Normal ((),after)));
  S.suffix p parse dh db cmd;
  at_return (E.run cmd (P.checked_handler p parse dh) db) () after (fun _ next -> Ext.extends db next);
  let v = Ag.observation point server (Ag.tag server) in
  writer_step tab codec point b st tail i c o cap v track p db after (E.run cmd (P.checked_handler p parse dh) db)

let client_share (x:C.x25519_public) (v:Net.agreement) = v.client_share = x

let peer (h:CS.handshake_state) =
  match h.hs_client_hello with | None -> None | Some ch -> CS.client_hello_kex ch C.KexX25519

private let untracked (#n:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables n) (point:Net.point)
  (x:C.x25519_public) (h:CS.handshake_state{Prod.bounded n h /\ peer h <> Some x})
  (through:Byte.bytes{Byte.length through <= n}) (v:Net.agreement) :
  Lemma (client_share x v ==> not (Cut.emits v (Prod.events (Prod.observation tab point h through)))) =
  match h.hs_client_hello,h.hs_server_hello,h.hs_certificate_verify,h.hs_keys.ks_handshake_secret,h.hs_keys.ks_master_secret with
  | Some ch,Some sh,Some cv,Some hs,Some master ->
    (match CS.client_hello_kex ch C.KexX25519,CS.server_hello_kex sh,TLS13.Wire.Semantics.serverHello_cipher_suite sh with
    | Some client,Some (|g,server|),Some suite -> if g = C.KexX25519 then () else ()
    | _ -> ())
  | _ -> ()

let writer_reply (cap ticks:nat) (wire:Byte.bytes) =
  Net.Output (Byte.take (min cap (Byte.length wire)) wire)
    (if cap < Byte.length wire || ticks <= 1 then Net.Failure else Net.Running)

module Quiet = Atlas.KeySchedule.ActiveAppQuiet

let reply_at (#n:nat) (codec:Prod.functions n) (ep:EP.local{Prod.selected n ep}) (cap:nat) =
  let EP.Server (Atlas.KeySchedule.ActiveServerClock.Tick ticks) = ep.pc in
  let m = ep.conn.cs_model in let h = m.model_handshake in let Some traffic = h.hs_keys.ks_server_handshake_traffic in
  let _,_,wire = codec m.model_record.record_write.alg traffic.traffic_secret h.hs_transcript in writer_reply cap ticks wire

let reply_exact (#n:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables n) (codec:Prod.functions n) (p:Net.point)
  (ep:EP.local{Prod.selected n ep}) (av cap:nat) :
  Lemma (let q = Prod.issue tab codec p ep av cap in Net.Output q.emitted q.outcome == reply_at codec ep cap) =
  let EP.Server (Atlas.KeySchedule.ActiveServerClock.Tick ticks) = ep.pc in
  let m = ep.conn.cs_model in let h = m.model_handshake in let Some traffic = h.hs_keys.ks_server_handshake_traffic in
  let tag,body,wire = codec m.model_record.record_write.alg traffic.traffic_secret h.hs_transcript in
  let after = Prod.sent ep.conn tag body wire in
  let q = Prod.issue tab codec p ep av cap in
  assert (after.cs_model.model_control == CS.ControlHandshaking CS.HsServerFinishedSent);
  if cap < Byte.length wire then assert (q.outcome == Net.Failure)
  else if ticks = 1 then assert (q.outcome == Net.Failure) else assert (q.outcome == Net.Running)

#push-options "--z3rlimit_factor 4"
let other_writer (#n:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables n) (codec:Prod.functions n)
  (point:Net.point) (b:Net.limits) (st:Chron.state EP.local) (tail:Net.kernel EP.local) (i:Net.sid)
  (x:C.x25519_public) (c:Net.cell EP.local{st.world.at i == Some c /\ c.side == Net.Server /\ c.live /\
    Prod.selected n c.local /\ peer c.local.conn.cs_model.model_handshake <> Some x})
  (offered cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0})
  (j:nat) (db:B.state{Joint.ledger_for (client_share x) st.past db}) (handler:E.handler Core.request Core.response B.state) :
  Lemma (let k = Prod.kernel tab codec point tail in let act = Net.Drive i offered cap in
    let h = (act,reply_at codec c.local cap)::st.world.public_log in
    let cmd:O.code Core.request Core.response (Net.history & Joint.monitor) =
      O.Ret (h,Joint.advance_ticket j (Joint.monitor_at j st.past) Joint.Idle) in
    exists (next:Chron.state EP.local). Chron.step b k st act == D.Return next /\ Joint.ledger_for (client_share x) next.past db /\
      E.run cmd handler db == D.Return (E.Normal ((next.world.public_log,Joint.monitor_at j next.past),db))) =
  let w = st.world in let k = Prod.kernel tab codec point tail in let act = Net.Drive i offered cap in
  let av = allowance offered (Byte.length c.pending) in let work = allowance b.per_drive w.work_left in
  let input = Byte.take av c.pending in let ep = c.local in let q = Prod.issue tab codec point ep av cap in
  let tick = Cut.Ran i c input cap work q in let next = Chron.driven k st i c av cap work act q in
  let EP.Server (Atlas.KeySchedule.ActiveServerClock.Tick ticks) = ep.pc in
  let m = ep.conn.cs_model in let h = m.model_handshake in let Some traffic = h.hs_keys.ks_server_handshake_traffic in
  let tag,body,wire = codec m.model_record.record_write.alg traffic.traffic_secret h.hs_transcript in
  let only (v:Net.agreement) : Lemma (client_share x v /\ Joint.emitted v tick ==> Test.real_rows v db) =
    untracked tab point x h (Byte.append h.hs_transcript body) v in
  FStar.Classical.forall_intro only; Ext.reflexive db; Joint.advance_for (client_share x) st.past tick db db;
  reply_exact tab codec point ep av cap;
  Chron.driven_step b k st i offered cap c;
  assert (k.drive c.side c.local w.rng input cap work == D.Return q);
  assert (Chron.step b k st act == D.Return next);
  let t:Quiet.counters = {next=w.next;ingress=w.input_left;egress=w.output_left;work=w.work_left;alive=Quiet.live w} in
  Quiet.drive_counters j b k st t i c offered cap q;
  assert (next.world.public_log == (act,Net.Output q.emitted q.outcome)::w.public_log);
  assert (Joint.event_of tick == Joint.Idle);
  assert (Joint.monitor_at j next.past == Joint.advance_ticket j (Joint.monitor_at j st.past) Joint.Idle)
#pop-options
