module Atlas.KeySchedule.ActivePairWriterSign

module V = Atlas.KeySchedule.ActivePairWriterState
module W = Atlas.KeySchedule.ActivePairWriterSteps
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module S = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module SC = Atlas.KeySchedule.ActivePairSigningCommit
module T = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Src = Atlas.KeySchedule.ActiveAuthBranches
module Signed = Atlas.KeySchedule.ActiveBufferedSigner
module SQ = Atlas.KeySchedule.ActiveServerSignQuantum
module Call = Atlas.KeySchedule.ActiveSigningCall
module P = Atlas.KeySchedule.ActivePrefix
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module Sig = Atlas.KeySchedule.Signing
module CS = TLS13.Spec.StateMachine
module Sel = Atlas.KeySchedule.ActiveServerSelection
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module Flight = Atlas.KeySchedule.ServerFlight
module Install = Atlas.KeySchedule.ActiveServerInstallStep
module Write = Atlas.KeySchedule.ActiveServerFlightStep

#set-options "--z3rlimit 10"

let credential (id:B.bytes) (st:CS.connection_state) =
  let m = st.cs_model in
  CS.signature_scheme_offered m.model_config.config_signature_schemes (C.credential_signature_scheme id) /\
  (match m.model_handshake.hs_server_selection with | Some s ->
    s.server_selected_credential == id /\ s.server_selected_signature_scheme == C.credential_signature_scheme id
   | None -> False)

let selected (before:CS.connection_state) (id:B.bytes{Sel.enabled before id}) (material:B.bytes_of_len 128) :
  Lemma (match SH.produce before material with | None -> True | Some (after,_) -> credential id after) =
  let sel = Sel.select before id material in
  assert (SH.selection before material == Some sel);
  match SH.derive before material with | None -> () | Some derived ->
    assert (derived.cs_model.model_handshake.hs_server_selection == Some sel);
    assert (derived.cs_model.model_config == before.cs_model.model_config)

let ready (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret) (v:V.writer) (x:Signed.endpoint)
  (chain:Flight.chain) :
  Lemma (requires W.aligned src alg kc ks v x /\ v.phase == V.Sign /\ credential src.cred.identity x.conn /\
    (match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False))
    (ensures Signed.ready x v.ticks src chain) =
  assert (Atlas.KeySchedule.ServerFlightReplay.at_phase 2 x.conn);
  FStar.Seq.lemma_eq_refl B.empty B.empty

let installed (id:B.bytes) (st:CS.connection_state{Install.enabled st /\ credential id st}) :
  Lemma (credential id (Install.step st).after) =
  match Atlas.KeySchedule.ActiveServerInstall.event st with
  | None -> ()
  | Some ev -> (match ev.install_payload.install_epoch,ev.install_payload.install_direction with
    | CS.TrafficHandshake,CS.TrafficWrite | CS.TrafficHandshake,CS.TrafficRead
    | CS.TrafficApplication,CS.TrafficWrite | CS.TrafficApplication,CS.TrafficRead -> ())

let written (id:B.bytes) (p:Atlas.KeySchedule.ActiveFlightWrite.phase)
  (st:CS.connection_state{Write.enabled p st /\ credential id st}) :
  Lemma (credential id (Write.after p st)) =
  match p with | 0 -> () | 1 -> () | _ -> ()

let frame (#s:Type0) (client server:N.sid) (b:N.limits) (k:N.kernel s) (st:T.state s)
  (u:N.world s{I.agrees (S.pair client server) (Mon.erase st.world) u}) (blank:s)
  (c:N.cell s{st.world.at server == Some c /\ c.side == N.Server /\ c.live})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (ticks:pos) (t:B.bytes) (reply:Call.reply)
  (q:N.quantum s N.Server (min offered (B.length c.pending)) cap) :
  Lemma (requires q.consumed == 0 /\ q.emitted == B.empty /\ q.milestones == [] /\
    q.attempts == [{N.transcript=t;result=snd reply}] /\ q.draws == [(32,fst reply)] /\ q.outcome == SC.outcome ticks reply)
    (ensures (Some? (u.at server) /\ (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
      let real = (T.driven k st server c n cap work (N.Drive server offered cap) q).world in
      I.agrees (S.pair client server) (Mon.erase real)
        (SC.commit u server (Some?.v (u.at server)) offered cap work blank ticks t reply)))) =
  let mask = S.pair client server in
  assert (I.slot true (Some c) (u.at server));
  let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
  let real = (T.driven k st server c n cap work (N.Drive server offered cap) q).world in
  let z = SC.commit u server (Some?.v (u.at server)) offered cap work blank ticks t reply in
  (match c.intended with | Some _ | None -> assert (real.signatures == z.signatures));
  let one (i:N.sid) : Lemma (I.slot (mask i) ((Mon.erase real).at i) (z.at i)) =
    if i <> server then assert (I.slot (mask i) (st.world.at i) (u.at i)) in
  FStar.Classical.forall_intro one

let sampled (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local)
  (u:N.world E.local{I.agrees (S.pair client server) (Mon.erase st.world) u}) (blank:E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live /\ E.Server? c.local.pc})
  (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret)
  (v:V.writer{v.phase == V.Sign /\ W.aligned src alg kc ks v c.local /\ credential src.cred.identity c.local.conn})
  (chain:Flight.chain{match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False})
  (nonce:option Sig.nonce)
  (offered:nat) (cap:nat{cap <= st.world.output_left}) :
  Lemma (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
    let reply = Call.observed src.signer (P.input_spec v.transcript) nonce in
    match Signed.resume c.local (SQ.concrete c.local.conn v.ticks n cap) reply with | None -> False | Some q ->
    W.continues src alg kc ks q (V.sign_next v reply) /\ Some? (u.at server) /\
    (let real = (T.driven k st server c n cap work (N.Drive server offered cap) q).world in
     I.agrees (S.pair client server) (Mon.erase real)
       (SC.commit u server (Some?.v (u.at server)) offered cap work blank v.ticks v.transcript reply))) =
  let n = min offered (B.length c.pending) in let r = SQ.concrete c.local.conn v.ticks n cap in
  let reply = Call.observed src.signer (P.input_spec v.transcript) nonce in
  ready src alg kc ks v c.local chain;
  Signed.actual c.local v.ticks src chain n cap r nonce;
  W.sign src alg kc ks v c.local chain nonce n cap;
  let Some q = Signed.resume c.local r reply in
  frame client server b k st u blank c offered cap v.ticks v.transcript reply q

module D = SSProve.Distribution
module Cr = Atlas.KeySchedule.ActiveCredentialProgram
open FStar.Real

let exact (#s:Type0) (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local)
  (u:N.world E.local{I.agrees (S.pair client server) (Mon.erase st.world) u}) (blank:E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live /\ E.Server? c.local.pc})
  (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret)
  (v:V.writer{v.phase == V.Sign /\ V.ready v /\ W.aligned src alg kc ks v c.local /\ credential src.cred.identity c.local.conn})
  (chain:Flight.chain{match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False})
  (f:V.tools alg{f.signer == src.signer /\ (forall t. f.input t == P.input_spec t)})
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (schedule:V.progress -> N.world E.local -> s) (test:s -> Tot real)
  (score:Signed.result (min offered (B.length c.pending)) cap -> Tot real) :
  Lemma (requires (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
    forall (q:Signed.result n cap) post shadow.
      W.continues src alg kc ks q post /\
      I.agrees (S.pair client server)
        (Mon.erase (T.driven k st server c n cap work (N.Drive server offered cap) q).world) shadow ==>
      score q == test (schedule post shadow)))
    (ensures (Some? (u.at server) /\ Signed.ready c.local v.ticks src chain /\
      (let n = min offered (B.length c.pending) in let r = SQ.concrete c.local.conn v.ticks n cap in
       D.expect (V.signing b server blank f v u (Some?.v (u.at server)) offered cap schedule) test ==
       D.expect (Signed.native c.local v.ticks src chain n cap r f.input (f.policy st.world.rng 32)) score))) =
  ready src alg kc ks v c.local chain;
  assert (I.slot true (Some c) (u.at server));
  let cell = Some?.v (u.at server) in let n = min offered (B.length c.pending) in
  let work = min b.per_drive u.work_left in let fail = f.policy u.rng 32 in
  let draws = Cr.signing_draw P.signing_nonces fail in let r = SQ.concrete c.local.conn v.ticks n cap in
  let run = V.sign_branch b server blank f v u cell offered cap schedule in
  let value (nonce:option Sig.nonce) = test (run nonce) in
  let one (nonce:option Sig.nonce) : Lemma (
    match Signed.resume c.local r (Call.observed src.signer (f.input v.transcript) nonce) with
    | None -> False | Some q -> score q == value nonce) =
    sampled client server b k st u blank c src alg kc ks v chain nonce offered cap in
  FStar.Classical.forall_intro one;
  Signed.native_expect c.local v.ticks src chain n cap r f.input fail score value;
  V.signing_expect b server blank f v u cell offered cap schedule test value

module G = Atlas.KeySchedule.ActiveGhostScore

let generated (src:Src.source) (v:V.writer) (ep:Signed.endpoint) (#n #cap:nat)
  (q:Signed.result n cap) (post:V.progress) =
  exists (nonce:option Sig.nonce).
    let reply = Call.observed src.signer (P.input_spec v.transcript) nonce in
    Signed.resume ep (SQ.concrete ep.conn v.ticks n cap) reply == Some q /\ post == V.sign_next v reply

let upper (#s:Type0) (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local)
  (u:N.world E.local{I.agrees (S.pair client server) (Mon.erase st.world) u}) (blank:E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live /\ E.Server? c.local.pc})
  (src:Src.source) (alg:C.aead_alg) (kc ks:C.secret)
  (v:V.writer{v.phase == V.Sign /\ V.ready v /\ W.aligned src alg kc ks v c.local /\ credential src.cred.identity c.local.conn})
  (chain:Flight.chain{match src.cfg.config_server with | Some cfg -> cfg.server_certificate_chain == chain | None -> False})
  (f:V.tools alg{f.signer == src.signer /\ (forall t. f.input t == P.input_spec t)})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (schedule:V.progress -> N.world E.local -> s)
  (test:s -> Tot real) (score:Signed.result (min offered (B.length c.pending)) cap -> GTot real) :
  Lemma (requires (let n = min offered (B.length c.pending) in let work = min b.per_drive u.work_left in
    forall (q:Signed.result n cap) post shadow.
      generated src v c.local q post /\ W.continues src alg kc ks q post /\
      I.agrees (S.pair client server)
        (Mon.erase (T.driven k st server c n cap work (N.Drive server offered cap) q).world) shadow ==>
      score q <=. test (schedule post shadow)))
    (ensures (Some? (u.at server) /\ Signed.ready c.local v.ticks src chain /\
      (let n = min offered (B.length c.pending) in let r = SQ.concrete c.local.conn v.ticks n cap in
       G.expect (Signed.native c.local v.ticks src chain n cap r f.input (f.policy st.world.rng 32)) score <=.
       D.expect (V.signing b server blank f v u (Some?.v (u.at server)) offered cap schedule) test))) =
  ready src alg kc ks v c.local chain;
  assert (I.slot true (Some c) (u.at server));
  let cell = Some?.v (u.at server) in let n = min offered (B.length c.pending) in
  let fail = f.policy u.rng 32 in let r = SQ.concrete c.local.conn v.ticks n cap in
  let run = V.sign_branch b server blank f v u cell offered cap schedule in
  let value (nonce:option Sig.nonce) = test (run nonce) in
  let one (nonce:option Sig.nonce) : Lemma (
    match Signed.resume c.local r (Call.observed src.signer (f.input v.transcript) nonce) with
    | None -> False | Some q -> score q <=. value nonce) =
    sampled client server b k st u blank c src alg kc ks v chain nonce offered cap;
    let reply = Call.observed src.signer (P.input_spec v.transcript) nonce in
    let Some q = Signed.resume c.local r reply in
    introduce exists (seed:option Sig.nonce).
      let v' = Call.observed src.signer (P.input_spec v.transcript) seed in
      Signed.resume c.local r v' == Some q /\ V.sign_next v reply == V.sign_next v v'
    with nonce and () in
  FStar.Classical.forall_intro one;
  Signed.native_upper c.local v.ticks src chain n cap r f.input fail score value;
  V.signing_expect b server blank f v u cell offered cap schedule test value
