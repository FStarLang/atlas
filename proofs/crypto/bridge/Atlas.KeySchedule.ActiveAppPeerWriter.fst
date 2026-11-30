module Atlas.KeySchedule.ActiveAppPeerWriter

module Ag = Atlas.KeySchedule.ActiveAgreement
module HS = Atlas.KeySchedule.ActiveAppPeerHandshake
module Peer = Atlas.KeySchedule.ActiveAppPeerFlight
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module W = Atlas.KeySchedule.ActiveAppAfterReads
module Prod = Atlas.KeySchedule.ActiveProductionLaw
module S = Atlas.KeySchedule.ActiveSharedSchedule
module DB = TLS.Components
module B = TLS13.Bytes
module N = Atlas.KeySchedule.NoPSKExecution
module A = Atlas.KeySchedule.Adaptive
module Net = Atlas.KeySchedule.ActiveHandshake
module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module P = Atlas.KeySchedule.Plan
module M = Atlas.KeySchedule.Derivations
module X = Atlas.KeySchedule.Encoding
module DH = Atlas.KeySchedule.DH
module E = SSProve.Stopped
module D = SSProve.Distribution
module Ext = TLS.StateExtension

let nodes (server:Ag.local) (tag:TLS13.Wire.Generated.Finished.finished) =
  let msg = server.messages in N.make_nodes (DH.encode msg.client_public) (DH.encode msg.server_public)
    (X.from_bytes (Ag.hellos msg)) (X.from_bytes (Ag.finished msg tag))

let resident (server:Ag.local) (bit:bool) (s:DB.state) =
  let raw = Ag.hellos server.messages in let t = X.from_bytes raw in
  let r = N.make_nodes (DH.encode server.messages.client_public) (DH.encode server.messages.server_public) t t in
  S.key s (P.address r.master) == Some (HS.stored (M.atlas server.shared raw raw).master bit)

let framed (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:Atlas.KeySchedule.X25519.functions)
  (server:Ag.local) (before issued later:DB.state) :
  Lemma (requires Peer.readback p parse f before issued (DH.encode server.messages.client_public)
      (DH.encode server.messages.server_public) server.shared (Ag.hellos server.messages) /\ Ext.extends issued later)
    (ensures resident server (Some? (before.exponents (DH.encode server.messages.client_public))) later) =
  let x = DH.encode server.messages.client_public in let y = DH.encode server.messages.server_public in
  let raw = Ag.hellos server.messages in let t = X.from_bytes raw in let h = P.address (N.make_nodes x y t t).master in
  Ext.lookup issued later (TLS.Handles.name_of h) h (HS.stored (M.atlas server.shared raw raw).master (Some? (before.exponents x)))

let rows (point:Net.point) (server:Ag.local{Ag.server server}) (tag:TLS13.Wire.Generated.Finished.finished)
  (limit:nat{B.length (Ag.hellos server.messages) <= limit /\ B.length (Ag.finished server.messages tag) <= limit})
  (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees limit parse}) (dh:TLS.Core.dh)
  (bit:bool) (db:DB.state{S.valid p db /\ resident server bit db}) :
  GTot (u:DB.state{let r = nodes server tag in let v = Ag.observation point server tag in
    HS.run p parse dh db (A.application_commands r) == D.Return (E.Normal ((),u)) /\
    S.valid p u /\ Ext.extends db u /\ u.exponents == db.exponents /\ u.stores TLS.Types.DH == db.stores TLS.Types.DH /\
    S.key u (P.address r.client_application) == Some (HS.stored (X.encode v.app.client_app) bit) /\
    S.key u (P.address r.server_application) == Some (HS.stored (X.encode v.app.server_app) bit) /\
    (bit ==> Test.real_rows v u)}) =
  let msg = server.messages in let x = DH.encode msg.client_public in let y = DH.encode msg.server_public in
  let hello = X.from_bytes (Ag.hellos msg) in let fin = X.from_bytes (Ag.finished msg tag) in
  let r = nodes server tag in let old = N.make_nodes x y hello hello in
  assert (old.early == r.early /\ old.early_salt == r.early_salt /\ old.handshake == r.handshake /\
    old.handshake_salt == r.handshake_salt /\ old.master == r.master);
  Test.compatible limit parse msg tag; M.correspondence limit p server.shared (Ag.hellos msg) (Ag.finished msg tag);
  let m = M.no_psk p (X.encode server.shared) hello fin in
  let u = HS.application p parse dh x y hello fin r (HS.stored m.master bit) db in
  Pick.local_addresses point server tag; u

let writer (#limit:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables limit) (codec:Prod.functions limit)
  (point:Net.point) (ep:EP.local{Prod.selected limit ep}) (av cap:nat)
  (server:Ag.local{Ag.server server}) (sel:TLS13.Spec.StateMachine.server_handshake_selection)
  (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees limit parse}) (dh:TLS.Core.dh)
  (bit:bool) (db:DB.state{S.valid p db /\ resident server bit db}) :
  Lemma (requires (let h = ep.conn.cs_model.model_handshake in
    Atlas.KeySchedule.ActiveServer.local_receipt server ep.conn sel /\ h.hs_transcript == Ag.pre_finished server.messages /\
    (match h.hs_certificate_verify with | Some cv -> TLS13.Wire.Semantics.certificateVerify_scheme cv ==
      TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False) /\ Prod.coherent h))
    (ensures (let h = ep.conn.cs_model.model_handshake in let tag = Ag.tag server in
      let v = Ag.observation point server tag in let q = Prod.issue tab codec point ep av cap in
      let r = N.make_nodes (DH.encode server.messages.client_public) (DH.encode server.messages.server_public)
        (X.from_bytes (Prod.hello h)) (X.from_bytes (W.through codec ep)) in
      q.milestones == [Net.ProducedServerFinished v] /\
      (exists (u:DB.state). HS.run p parse dh db (A.application_commands r) == D.Return (E.Normal ((),u)) /\
        S.valid p u /\ Ext.extends db u /\ (bit ==> Test.real_rows v u)))) =
  W.writer tab codec point ep av cap server sel;
  let tag = Ag.tag server in let r = nodes server tag in let v = Ag.observation point server tag in
  let u = rows point server tag limit p parse dh bit db in
  introduce exists (s:DB.state). HS.run p parse dh db (A.application_commands r) == D.Return (E.Normal ((),s)) /\
    S.valid p s /\ Ext.extends db s /\ (bit ==> Test.real_rows v s) with u and ()

module T = Atlas.KeySchedule.ActiveChronology
module Joint = Atlas.KeySchedule.ActiveAppNominationJoint
module History = Atlas.KeySchedule.ActiveAppPeerHistory
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Projection = Atlas.KeySchedule.ActiveTraceProjection

let scheduled (#limit:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables limit) (codec:Prod.functions limit)
  (point:Net.point) (b:Net.limits) (st:T.state EP.local) (tail:Net.kernel EP.local) (id:Net.sid)
  (c:Net.cell EP.local{st.world.at id == Some c /\ c.live /\ c.side == Net.Server /\ Prod.selected limit c.local})
  (offered cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0})
  (server:Ag.local{Ag.server server}) (sel:TLS13.Spec.StateMachine.server_handshake_selection)
  (track:Net.agreement -> bool) (bit:bool{track (Ag.observation point server (Ag.tag server)) ==> bit})
  (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees limit parse}) (dh:TLS.Core.dh)
  (db:DB.state{S.valid p db /\ resident server bit db /\ Joint.ledger_for track st.past db}) :
  Lemma (requires (let h = c.local.conn.cs_model.model_handshake in
    Atlas.KeySchedule.ActiveServer.local_receipt server c.local.conn sel /\ h.hs_transcript == Ag.pre_finished server.messages /\
    (match h.hs_certificate_verify with | Some cv -> TLS13.Wire.Semantics.certificateVerify_scheme cv ==
      TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False) /\ Prod.coherent h))
    (ensures (let h = c.local.conn.cs_model.model_handshake in
      let r = N.make_nodes (DH.encode server.messages.client_public) (DH.encode server.messages.server_public)
        (X.from_bytes (Prod.hello h)) (X.from_bytes (W.through codec c.local)) in
      W.joint_step track p db (T.step b (Prod.kernel tab codec point tail) st (Net.Drive id offered cap))
        (HS.run p parse dh db (A.application_commands r)))) =
  let av = min offered (B.length c.pending) in let tag = Ag.tag server in
  let v = Ag.observation point server tag in let h = c.local.conn.cs_model.model_handshake in
  let r = N.make_nodes (DH.encode server.messages.client_public) (DH.encode server.messages.server_public)
    (X.from_bytes (Prod.hello h)) (X.from_bytes (W.through codec c.local)) in
  writer tab codec point c.local av cap server sel p parse dh bit db;
  let law = HS.run p parse dh db (A.application_commands r) in
  eliminate exists (u:DB.state). law == D.Return (E.Normal ((),u)) /\
    S.valid p u /\ Ext.extends db u /\ (bit ==> Test.real_rows v u) with (
      W.writer_step tab codec point b st tail id c offered cap v track p db u law)

let stamped (#limit:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables limit) (codec:Prod.functions limit)
  (point:Net.point) (b:Net.limits) (st:T.state EP.local) (tail:Net.kernel EP.local) (id:Net.sid)
  (c:Net.cell EP.local{st.world.at id == Some c /\ c.live /\ c.side == Net.Server /\ Prod.selected limit c.local})
  (offered cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0})
  (server:Ag.local{Ag.server server}) (sel:TLS13.Spec.StateMachine.server_handshake_selection) (bit:bool)
  (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees limit parse}) (dh:TLS.Core.dh)
  (db:DB.state{S.valid p db /\ resident server bit db /\ Atlas.KeySchedule.ActiveAppStartupLedger.ledger st db /\
    History.stamp (Projection.trace EP.project st.past) db server.messages.client_public
      (DH.encode server.messages.server_public) server.shared bit}) :
  Lemma (requires (let h = c.local.conn.cs_model.model_handshake in
    Atlas.KeySchedule.ActiveServer.local_receipt server c.local.conn sel /\ h.hs_transcript == Ag.pre_finished server.messages /\
    (match h.hs_certificate_verify with | Some cv -> TLS13.Wire.Semantics.certificateVerify_scheme cv ==
      TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False) /\ Prod.coherent h))
    (ensures (let h = c.local.conn.cs_model.model_handshake in
      let r = N.make_nodes (DH.encode server.messages.client_public) (DH.encode server.messages.server_public)
        (X.from_bytes (Prod.hello h)) (X.from_bytes (W.through codec c.local)) in
      W.joint_step (Origin.policy EP.project st) p db (T.step b (Prod.kernel tab codec point tail) st (Net.Drive id offered cap))
        (HS.run p parse dh db (A.application_commands r)))) =
  let w = Ag.observation point server (Ag.tag server) in
  assert (w.client_share == server.messages.client_public);
  eliminate forall (v:Net.agreement). v.client_share == server.messages.client_public /\
    Origin.tracked (Projection.trace EP.project st.past) v ==> bit with w;
  scheduled tab codec point b st tail id c offered cap server sel (Origin.policy EP.project st) bit p parse dh db
