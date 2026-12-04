module Atlas.KeySchedule.ActivePairSigningCommit

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveChronology
module I = Atlas.KeySchedule.ActivePairInterleaving
module S = Atlas.KeySchedule.ActivePairFlightSuffix
module Commit = Atlas.KeySchedule.ActivePairInstallCommit
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Q = Atlas.KeySchedule.ActiveServerSignQuantum
module Signed = Atlas.KeySchedule.ActiveBufferedSigner
module Call = Atlas.KeySchedule.ActiveSigningCall
module G = Atlas.KeySchedule.ActiveServerSignStep
module Src = Atlas.KeySchedule.ActiveAuthBranches
module P = Atlas.KeySchedule.ActivePrefix
module B = TLS13.Bytes
module K = Atlas.KeySchedule.ActiveServerClock
module L = FStar.List.Tot
module Gen = Atlas.KeySchedule.ActiveSignGeneration
module Flight = Atlas.KeySchedule.ServerFlightReplay

#set-options "--z3rlimit 10"

let outcome (ticks:pos) (reply:Call.reply) =
  if ticks > 1 && Some? (snd reply) then N.Running else N.Failure

private let outcome_of (ticks:pos) (reply:Call.reply) (o:N.status) :
  Lemma (requires (None? (snd reply) /\ o == N.Failure) \/ (Some? (snd reply) /\ o == (if ticks = 1 then N.Failure else N.Running)))
    (ensures o == outcome ticks reply) = ()

private let clock (ticks:pos) (after:TLS13.Spec.StateMachine.connection_state{Flight.at_phase 3 after}) :
  Lemma (K.public_status (K.boundary (ticks-1) after) == (if ticks = 1 then N.Failure else N.Running)) =
  if ticks = 1 then () else ()

private let signature (t:B.bytes) (reply:Call.reply) (up:G.update{G.resume t reply == Some up}) :
  Lemma (Some? up.cv == Some? (snd reply)) =
  match reply with | _,None | _,Some _ -> ()

let commit (#s:Type0) (w:N.world s) (server:N.sid) (c:N.cell s) (offered:nat) (cap:nat{cap <= w.output_left})
  (work:nat{work <= w.work_left}) (blank:s) (ticks:pos) (t:B.bytes) (reply:Call.reply) =
  let attempts = [{N.transcript=t;result=snd reply}] in
  let signatures = match c.intended with | Some pt -> L.append w.signatures (N.tag_attempts server pt attempts) | None -> w.signatures in
  let updated = {w with signatures; rng=L.append w.rng [(32,fst reply)]} in
  Commit.output updated server c offered cap work (N.Output B.empty (outcome ticks reply)) blank

let observed (#s:Type0) (client server:N.sid) (b:N.limits) (k:N.kernel s) (st:C.state s)
  (u:N.world s{I.agrees (S.pair client server) st.world u}) (blank:s)
  (c:N.cell s{st.world.at server == Some c /\ c.side == N.Server /\ c.live})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (ticks:pos) (t:B.bytes) (reply:Call.reply)
  (q:N.quantum s N.Server (min offered (B.length c.pending)) cap) :
  Lemma (requires q.consumed == 0 /\ q.emitted == B.empty /\ q.milestones == [] /\
    q.attempts == [{N.transcript=t;result=snd reply}] /\ q.draws == [(32,fst reply)] /\ q.outcome == outcome ticks reply)
    (ensures (Some? (u.at server) /\ (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
      let w = (C.driven k st server c n cap work (N.Drive server offered cap) q).world in
      I.agrees (S.pair client server) w (commit u server (Some?.v (u.at server)) offered cap work blank ticks t reply)))) =
  let mask = S.pair client server in
  assert (I.slot true (Some c) (u.at server));
  let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
  let w = (C.driven k st server c n cap work (N.Drive server offered cap) q).world in
  let z = commit u server (Some?.v (u.at server)) offered cap work blank ticks t reply in
  (match c.intended with | Some _ | None -> assert (w.signatures == z.signatures));
  let one (i:N.sid) : Lemma (I.slot (mask i) (w.at i) (z.at i)) =
    if i <> server then assert (I.slot (mask i) (st.world.at i) (u.at i)) in
  FStar.Classical.forall_intro one

#push-options "--z3rlimit 40"
let signed (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (st:C.state E.local)
  (u:N.world E.local{I.agrees (S.pair client server) st.world u}) (blank:E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live /\ E.Server? c.local.pc})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (ticks:pos) (src:Src.source) (chain:B.bytes{Signed.ready c.local ticks src chain})
  (nonce:option Atlas.KeySchedule.Signing.nonce) :
  Lemma (let x = c.local in let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
    let t = x.conn.cs_model.model_handshake.hs_transcript in let reply = Call.observed src.signer (P.input_spec t) nonce in
    match Signed.resume x (Q.concrete x.conn ticks n cap) reply with | None -> False | Some q ->
      Some? (u.at server) /\ (let real = (C.driven k st server c n cap work (N.Drive server offered cap) q).world in
      I.agrees (S.pair client server) real (commit u server (Some?.v (u.at server)) offered cap work blank ticks t reply))) =
  let x = c.local in let n = min offered (B.length c.pending) in let t = x.conn.cs_model.model_handshake.hs_transcript in
  let r = Q.concrete x.conn ticks n cap in let reply = Call.observed src.signer (P.input_spec t) nonce in
  Signed.actual x ticks src chain n cap r nonce;
  let Some q = Signed.resume x r reply in
  let Some up = G.resume t reply in
  signature t reply up;
  let l = Gen.local x.conn up (Gen.draws nonce) in
  Gen.produces src.cred src.signer x.conn chain nonce ticks n cap;
  let Some (pc,base) = r reply in
  assert (base.local' == l.after /\ q.outcome == K.public_status pc);
  (if None? up.cv then (
    assert (pc == K.Stop TLS13.Impl.Server.Driver.BufferedWorkflow.HandshakeStepFailed);
    assert (q.outcome == N.Failure);
    outcome_of ticks reply q.outcome;
    observed client server b k st u blank c offered cap ticks t reply q)
   else (
    Flight.public_gate 2 x.conn 0;
    Gen.valid_local src.cred src.signer x.conn chain nonce;
    Flight.advance_phase 2 src.cred.identity src.cred.scalar l;
    assert (pc == K.boundary (ticks-1) l.after);
    clock ticks l.after;
    assert (q.outcome == (if ticks = 1 then N.Failure else N.Running));
    outcome_of ticks reply q.outcome;
    observed client server b k st u blank c offered cap ticks t reply q))

#pop-options
