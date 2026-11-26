module Atlas.KeySchedule.ActiveAppClientTicket

module A = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module I = Atlas.KeySchedule.ActiveInstallLaw
module P = Atlas.KeySchedule.ActiveProductionLaw
module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module Cut = Atlas.KeySchedule.ActiveCut
module T = Atlas.KeySchedule.ActiveChronology
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module S = TLS13.Spec.StateMachine
module Sem = TLS13.Wire.Semantics
module D = SSProve.Distribution

// Classify an authenticated Finished using only parser results and key
// availability bits. Neither traffic secret nor an agreement record is input.
let classify (point:option N.point) (ch:option TLS13.Wire.Generated.ClientHello.clientHello)
  (sh:option TLS13.Wire.Generated.ServerHello.serverHello)
  (cv:option TLS13.Wire.Generated.CertificateVerify.certificateVerify) (handshake_ready:bool) (through:B.bytes) =
  match point,ch,sh,cv with
  | Some p,Some ch,Some sh,Some cv ->
    (match S.client_hello_kex ch C.KexX25519,S.server_hello_kex sh,Sem.serverHello_cipher_suite sh with
    | Some client,Some (|g,server|),Some _ ->
      if handshake_ready && g = C.KexX25519 && Sem.certificateVerify_scheme cv = TLS13.Types.Ecdsa_secp256r1_sha256 &&
         Atlas.KeySchedule.Transcript.server_mode sh = Some (TLS.Check.WithoutPSK TLS.Types.SHA256)
      then J.InProfile p (Pick.transcript_addresses client server through) else J.Outside
    | _ -> J.Outside)
  | _ -> J.Outside

let marked (e:N.milestone N.Client) =
  match e with | N.VerifiedOutsideProfile _ -> J.Outside | N.VerifiedServerFinished v -> J.InProfile v.leaf_point (Pick.addresses v)

let label (#bound:nat) (decode:A.decoder bound)
  (h:S.handshake_state{match h.hs_validated_peer with | Some p -> B.length p.TLS13.X509.Spec.leaf_public_key <= bound | None -> True})
  (through:B.bytes) =
  let point = match h.hs_validated_peer with | None -> None | Some p -> decode p.leaf_public_key in
  classify point h.hs_client_hello h.hs_server_hello h.hs_certificate_verify (Some? h.hs_keys.ks_handshake_secret) through

let exact (#n #bound:nat) (tab:I.tables n) (decode:A.decoder bound)
  (h:S.handshake_state{P.bounded n h /\ Some? h.hs_keys.ks_master_secret /\
    (match h.hs_validated_peer with | Some p -> B.length p.TLS13.X509.Spec.leaf_public_key <= bound | None -> True)})
  (through:B.bytes{B.length through <= n}) :
  Lemma (marked (A.mark tab decode h through) == label decode h through) =
  match h.hs_validated_peer with | None -> () | Some p ->
    match decode p.leaf_public_key,h.hs_client_hello,h.hs_server_hello,h.hs_certificate_verify,h.hs_keys.ks_handshake_secret with
    | Some _,Some ch,Some sh,Some cv,Some hs ->
      (match S.client_hello_kex ch C.KexX25519,S.server_hello_kex sh,Sem.serverHello_cipher_suite sh with
      | Some _,Some (|g,share|),Some _ -> if g = C.KexX25519 then () else ()
      | _ -> ())
    | _ -> ()

let finished (i:N.sid) (intended:option N.point) (received expected:C.digest32) (v:J.verification) =
  if received = expected then J.Accept i intended v else J.Idle

let event (#n #bound:nat) (codec:P.functions n) (decode:A.decoder bound)
  (i:N.sid) (intended:option N.point) (ep:EP.local{A.selected n bound ep}) =
  let h = ep.conn.cs_model.model_handshake in
  let Some fin = h.hs_server_finished in let Some k = h.hs_keys.ks_server_handshake_traffic in
  let tag,body,_ = codec (S.negotiated_aead_alg h) k.traffic_secret h.hs_transcript in
  finished i intended fin tag (label decode h (B.append h.hs_transcript body))

let reply (e:J.event) = N.Output B.empty (if J.Accept? e then N.Running else N.Failure)

let observed (#n #bound:nat) (tab:I.tables n) (codec:P.functions n) (decode:A.decoder bound)
  (i:N.sid) (c:N.cell EP.local{c.side == N.Client /\ A.selected n bound c.local}) (input:B.bytes) (cap work:nat) :
  Lemma (let q = A.issue tab codec decode c.local (B.length input) cap in
    let e = event codec decode i c.intended c.local in
    J.event_of (Cut.Ran i c input cap work q) == e /\ N.Output q.emitted q.outcome == reply e) =
  let ep = c.local in let h = ep.conn.cs_model.model_handshake in
  let Some fin = h.hs_server_finished in let Some k = h.hs_keys.ks_server_handshake_traffic in
  let tag,body,_ = codec (S.negotiated_aead_alg h) k.traffic_secret h.hs_transcript in
  if fin = tag then (
    let through = B.append h.hs_transcript body in exact tab decode h through;
    match A.mark tab decode h through with | N.VerifiedOutsideProfile _ | N.VerifiedServerFinished _ -> ())

module O = SSProve.Oracle
module E = SSProve.Stopped
module Core = TLS.Core
module DB = TLS.Components
module Quiet = Atlas.KeySchedule.ActiveAppQuiet

let program (j:nat) (h:N.history) (m:J.monitor) (a:N.action) (e:J.event) :
  O.code Core.request Core.response (N.history & J.monitor) =
  O.Ret ((a,reply e)::h,J.advance_ticket j m e)

let paired (#n #bound:nat) (tab:I.tables n) (codec:P.functions n) (decode:A.decoder bound) (tail:N.kernel EP.local)
  (j:nat) (b:N.limits) (st:T.state EP.local{Quiet.synchronized b st}) (i:N.sid)
  (c:N.cell EP.local{st.world.at i == Some c /\ c.side == N.Client /\ c.live /\ A.selected n bound c.local})
  (offered cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0})
  (db:DB.state) (handler:E.handler Core.request Core.response DB.state) :
  Lemma (let act = N.Drive i offered cap in let k = A.kernel tab codec decode tail in
    let cmd = program j st.world.public_log (J.monitor_at j st.past) act (event codec decode i c.intended c.local) in
    let av = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
    let q = A.issue tab codec decode c.local av cap in
    exists (next:T.state EP.local). T.step b k st act == D.Return next /\
      next.past == Cut.Ran i c (B.take av c.pending) cap work q::st.past /\
      E.run cmd handler db == D.Return (E.Normal ((next.world.public_log,J.monitor_at j next.past),db))) =
  let w = st.world in let k = A.kernel tab codec decode tail in let act = N.Drive i offered cap in
  let av = min offered (B.length c.pending) in let work = min b.per_drive w.work_left in let input = B.take av c.pending in
  let q = A.issue tab codec decode c.local av cap in let tick = Cut.Ran i c input cap work q in
  let next = T.driven k st i c av cap work act q in
  observed tab codec decode i c input cap work;
  Quiet.drive_counters j b k st (Quiet.replay b w.public_log) i c offered cap q;
  T.driven_step b k st i offered cap c;
  assert (k.drive c.side c.local w.rng input cap work == D.Return q);
  assert (T.step b k st act == D.Return next)
