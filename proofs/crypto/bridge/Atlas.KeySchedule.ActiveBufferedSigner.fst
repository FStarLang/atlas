module Atlas.KeySchedule.ActiveBufferedSigner

open FStar.Real
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Q = Atlas.KeySchedule.ActiveServerSignQuantum
module G = Atlas.KeySchedule.ActiveSignGeneration
module Step = Atlas.KeySchedule.ActiveServerSignStep
module Call = Atlas.KeySchedule.ActiveSigningCall
module A = Atlas.KeySchedule.ActivePrefix
module Src = Atlas.KeySchedule.ActiveAuthBranches
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module I = Atlas.KeySchedule.ActiveCredentialProgram
module U = Atlas.KeySchedule.ActiveCredentialUnion
module P = Atlas.KeySchedule.ActiveCredentialProjection
module V = Atlas.KeySchedule.ClientSignature
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module O = SSProve.Oracle
module B = TLS13.Bytes
module H = TLS13.Impl.Server.HandshakeTrace
module ST = TLS13.Impl.Server.Types
module Clock = Atlas.KeySchedule.ActiveServerClock
module J = Atlas.KeySchedule.ActiveServerJournal
module M = Atlas.KeySchedule.ActiveServerMilestone
module Source = Atlas.KeySchedule.ActiveSigningSource
module Trace = Atlas.KeySchedule.ActiveTraceProjection
module Sign = Atlas.KeySchedule.Signing
module L = FStar.List.Tot
module Audit = Atlas.KeySchedule.ActiveSigningAudit
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module Binding = Atlas.KeySchedule.ActiveLiveSource

type endpoint = x:E.local{E.Server? x.pc}
type result (av cap:nat) = N.quantum E.local N.Server av cap
let resume (x:endpoint) (#av #cap:nat) (r:Q.replay av cap) (reply:Call.reply) : option (result av cap) =
  match r reply with | None -> None | Some p -> Some (E.retain_server x p)

let ready (x:endpoint) (fuel:pos) (src:Src.source) (chain:B.bytes) =
  x.pc == E.Server (Clock.Tick fuel) /\ E.synchronized x /\ x.conn.cs_model.model_config == src.cfg /\
  ST.server_end_to_end_invariant x.conn /\ Q.enabled x.conn /\
  ST.server_local_event_input_ready_with_credentials x.conn ST.LocalSignCertificateVerify B.empty chain src.cred.identity

let witnessed (x:endpoint) (src:Src.source) (#av #cap:nat) (q:result av cap) =
  E.synchronized q.local' /\ q.local'.ahead == x.ahead /\ q.local'.physical == x.physical /\
  ST.server_end_to_end_invariant q.local'.conn /\ q.outcome == E.status q.local'.pc /\
  q.consumed == 0 /\ q.emitted == B.empty /\ q.milestones == [] /\
  Source.acts src x.conn (Trace.quantum E.project q)

let actual (x:endpoint) (fuel:pos) (src:Src.source) (chain:B.bytes{ready x fuel src chain})
  (av cap:nat) (r:Q.replay av cap{forall reply. r reply == Q.quantum x.conn fuel av cap reply})
  (nonce:option Sign.nonce)
  : Lemma (let t = x.conn.cs_model.model_handshake.hs_transcript in
    let reply = Call.observed src.signer (A.input_spec t) nonce in
    match resume x r reply with | None -> False | Some q -> witnessed x src q /\
      q.draws == [(32,Some? nonce)] /\ q.attempts == [{N.transcript=t;result=snd reply}]) =
  G.produces src.cred src.signer x.conn chain nonce fuel av cap;
  let t = x.conn.cs_model.model_handshake.hs_transcript in
  let reply = Call.observed src.signer (A.input_spec t) nonce in
  let Some u = Step.resume t reply in
  let a = G.step x.conn u (G.draws nonce) in
  let Some (pc,q) = r reply in
  let rich = E.retain_server x (pc,q) in
  (match u.cv with | None | Some _ -> ());
  FStar.Seq.lemma_eq_elim B.empty FStar.Seq.empty;
  FStar.Seq.append_empty_r x.conn.cs_wire_log.raw_received;
  assert (q.local'.cs_wire_log.raw_received == x.conn.cs_wire_log.raw_received);
  assert (q.local' == a.after /\ E.synchronized rich.local');
  introduce exists (s:H.step). H.valid src.cred.identity src.cred.scalar s /\ s.before == x.conn /\ s.after == q.local' /\
    J.signing_attempts (J.quantum src.cred src.signer s) == q.attempts /\ M.milestones src.cred src.signer s == q.milestones /\
    (q.outcome == N.Running ==> H.continuing s.action /\ H.write_complete s.action /\ s.after.cs_model.model_config == src.cfg)
    with a and ()

let continue_ (#n:nat) (#c:pos) (x:endpoint) (#av #cap:nat) (r:Q.replay av cap)
  (budget:nat) (next:result av cap -> S.bounded n c budget) (reply:Call.reply) : S.bounded n c budget =
  match resume x r reply with | None -> O.Fail | Some q -> next q

let query (#n:nat) (#c:pos) (x:endpoint{B.length x.conn.cs_model.model_handshake.hs_transcript <= n})
  (slot:P.index c) (#av #cap:nat) (r:Q.replay av cap) (fail:D.weight) (budget:nat)
  (next:result av cap -> S.bounded n c budget) : p:S.bounded n c (budget+1){
    p == O.Call (I.Attempt slot x.conn.cs_model.model_handshake.hs_transcript fail) (continue_ x r budget next)} =
  O.Call (I.Attempt slot x.conn.cs_model.model_handshake.hs_transcript fail) (continue_ x r budget next)

private let from_draw (#n:nat) (x:endpoint{B.length x.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (src:Src.source) (chain:B.bytes{ready x fuel src chain})
  (av cap:nat) (r:Q.replay av cap{forall reply. r reply == Q.quantum x.conn fuel av cap reply})
  (input:A.cv_input n{forall t. input t == A.input_spec t}) (nonce:option Sign.nonce)
  : q:result av cap{witnessed x src q /\
    (let t = x.conn.cs_model.model_handshake.hs_transcript in let reply = Call.observed src.signer (input t) nonce in
     resume x r reply == Some q /\ q.attempts == [{N.transcript=t;result=snd reply}] /\ q.draws == [(32,Some? nonce)])} =
  actual x fuel src chain av cap r nonce;
  Some?.v (resume x r (Call.observed src.signer (input x.conn.cs_model.model_handshake.hs_transcript) nonce))

private let normalized_draw (fail:D.weight) : Lemma (D.mass (I.signing_draw A.signing_nonces fail) == 1.0R) =
  A.signing_nonces_normalized ();
  D.expect_map_as #Sign.nonce #(option Sign.nonce) A.signing_nonces (fun x -> Some x) (fun _ -> 1.0R) (fun _ -> 1.0R)

private let draw (#n:nat) (x:endpoint{B.length x.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (src:Src.source) (chain:B.bytes{ready x fuel src chain})
  (av cap:nat) (r:Q.replay av cap{forall reply. r reply == Q.quantum x.conn fuel av cap reply})
  (input:A.cv_input n{forall t. input t == A.input_spec t}) (nonce:option Sign.nonce) : result av cap =
  from_draw x fuel src chain av cap r input nonce

let signed_once (x:endpoint) (src:Src.source) (#av #cap:nat) (q:result av cap) =
  witnessed x src q /\ L.length q.attempts == 1 /\
  (L.hd q.attempts).transcript == x.conn.cs_model.model_handshake.hs_transcript

let native (#n:nat) (x:endpoint{B.length x.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (src:Src.source) (chain:B.bytes{ready x fuel src chain})
  (av cap:nat) (r:Q.replay av cap{forall reply. r reply == Q.quantum x.conn fuel av cap reply})
  (input:A.cv_input n{forall t. input t == A.input_spec t}) (fail:D.weight)
  : d:N.law (result av cap){D.supported d (signed_once x src) /\
    d == D.map (draw x fuel src chain av cap r input) (I.signing_draw A.signing_nonces fail)} =
  let run = draw x fuel src chain av cap r input in
  let draws = I.signing_draw A.signing_nonces fail in
  normalized_draw fail;
  D.expect_map_as draws run (fun _ -> 1.0R) (fun _ -> 1.0R);
  let valid = signed_once x src #av #cap in
  D.supported_all draws (fun nonce -> valid (run nonce));
  D.supported_map draws run valid;
  D.bind_ext draws (fun nonce -> D.Return (run nonce)) (fun nonce -> D.Return (draw x fuel src chain av cap r input nonce));
  D.map run draws

let native_map (#n:nat) (x:endpoint{B.length x.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (src:Src.source) (chain:B.bytes{ready x fuel src chain})
  (av cap:nat) (r:Q.replay av cap{forall reply. r reply == Q.quantum x.conn fuel av cap reply})
  (input:A.cv_input n{forall t. input t == A.input_spec t}) (fail:D.weight)
  (action:option Sign.nonce -> Tot (result av cap)) :
  Lemma (requires forall v. resume x r (Call.observed src.signer (input x.conn.cs_model.model_handshake.hs_transcript) v) == Some (action v))
    (ensures native x fuel src chain av cap r input fail == D.map action (I.signing_draw A.signing_nonces fail)) =
  let run = draw x fuel src chain av cap r input in
  let one (v:option Sign.nonce) : Lemma (run v == action v) =
    let q = from_draw x fuel src chain av cap r input v in
    assert (resume x r (Call.observed src.signer (input x.conn.cs_model.model_handshake.hs_transcript) v) == Some q) in
  FStar.Classical.forall_intro one;
  let draws = I.signing_draw A.signing_nonces fail in
  D.bind_ext draws (fun v -> D.Return (run v)) (fun v -> D.Return (action v));
  D.bind_ext draws (fun v -> D.Return (run v)) (fun v -> D.Return (draw x fuel src chain av cap r input v));
  assert (native x fuel src chain av cap r input fail == D.map (draw x fuel src chain av cap r input) draws);
  assert (D.map action draws == D.map run draws)

let native_expect (#n:nat) (x:endpoint{B.length x.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (src:Src.source) (chain:B.bytes{ready x fuel src chain})
  (av cap:nat) (r:Q.replay av cap{forall reply. r reply == Q.quantum x.conn fuel av cap reply})
  (input:A.cv_input n{forall t. input t == A.input_spec t}) (fail:D.weight)
  (score:result av cap -> Tot real) (value:option Sign.nonce -> Tot real) :
  Lemma (requires (forall nonce. let t = x.conn.cs_model.model_handshake.hs_transcript in
      match resume x r (Call.observed src.signer (input t) nonce) with
      | Some q -> score q == value nonce | None -> False))
    (ensures D.expect (native x fuel src chain av cap r input fail) score ==
      D.expect (I.signing_draw A.signing_nonces fail) value) =
  let run = draw x fuel src chain av cap r input in
  let draws = I.signing_draw A.signing_nonces fail in
  let d = native x fuel src chain av cap r input fail in
  D.bind_ext draws (fun nonce -> D.Return (run nonce))
    (fun nonce -> D.Return (draw x fuel src chain av cap r input nonce));
  assert (d == D.map run draws);
  let one (nonce:option Sign.nonce) : Lemma (score (run nonce) == value nonce) =
    let t = x.conn.cs_model.model_handshake.hs_transcript in
    let q = from_draw x fuel src chain av cap r input nonce in
    assert (resume x r (Call.observed src.signer (input t) nonce) == Some q) in
  FStar.Classical.forall_intro one;
  D.expect_map_as draws run score value

module Ghost = Atlas.KeySchedule.ActiveGhostScore

let native_upper (#n:nat) (x:endpoint{B.length x.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (src:Src.source) (chain:B.bytes{ready x fuel src chain})
  (av cap:nat) (r:Q.replay av cap{forall reply. r reply == Q.quantum x.conn fuel av cap reply})
  (input:A.cv_input n{forall t. input t == A.input_spec t}) (fail:D.weight)
  (score:result av cap -> GTot real) (value:option Sign.nonce -> Tot real) :
  Lemma (requires (forall nonce. let t = x.conn.cs_model.model_handshake.hs_transcript in
      match resume x r (Call.observed src.signer (input t) nonce) with
      | Some q -> score q <=. value nonce | None -> False))
    (ensures Ghost.expect (native x fuel src chain av cap r input fail) score <=.
      D.expect (I.signing_draw A.signing_nonces fail) value) =
  let run = draw x fuel src chain av cap r input in
  let draws = I.signing_draw A.signing_nonces fail in
  let next nonce = D.Return (run nonce) in
  let lhs nonce = Ghost.expect (next nonce) score in
  let one (nonce:option Sign.nonce) : Lemma (lhs nonce <=. value nonce +. 0.0R) =
    let q = from_draw x fuel src chain av cap r input nonce in
    assert (resume x r (Call.observed src.signer (input x.conn.cs_model.model_handshake.hs_transcript) nonce) == Some q) in
  FStar.Classical.forall_intro one;
  D.supported_all draws (fun nonce -> lhs nonce <=. value nonce +. 0.0R);
  Ghost.plus draws lhs value 0.0R;
  D.supported_all draws (fun nonce -> value nonce == value nonce);
  Ghost.agrees draws value value;
  Ghost.bind draws next score;
  assert (native x fuel src chain av cap r input fail ==
    D.map (draw x fuel src chain av cap r input) (I.signing_draw A.signing_nonces fail));
  D.bind_ext draws next (fun nonce -> D.Return (run nonce));
  assert (D.bind draws next == D.map run draws);
  D.bind_ext draws (fun nonce -> D.Return (run nonce))
    (fun nonce -> D.Return (draw x fuel src chain av cap r input nonce));
  assert (native x fuel src chain av cap r input fail == D.bind draws next);
  assert (Ghost.expect (D.bind draws next) score == Ghost.expect draws lhs);
  assert (Ghost.expect draws lhs <=. D.expect draws value)

let play_query (#n:nat) (#c:pos) (t:A.transcript n)
  (prov:U.provisioning c) (slot:P.index c) (input:A.cv_input n)
  (v:V.verifier) (fail:D.weight) (next:Call.reply -> I.program n c) (st:U.state n c)
  : Lemma (I.play prov input v (O.Call (I.Attempt slot t fail) next) st == D.bind (I.signing_draw A.signing_nonces fail)
      (fun nonce -> I.play prov input v (next (Call.observed (prov.signer slot) (input t) nonce))
        (U.put st slot {(st slot) with seen=t::(st slot).seen}))) =
  _ by (FStar.Tactics.norm [delta_only [`%I.play]; iota; zeta]; FStar.Tactics.smt ())

private let after_attempt (#a:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (input:A.cv_input n) (v:V.verifier)
  (slot:P.index c) (t:A.transcript n) (st:U.state n c) (next:a -> I.program n c) (test:U.state n c -> Tot real) (q:a) =
  D.expect (I.play prov input v (next q) (U.put st slot {(st slot) with seen=t::(st slot).seen})) test

let simulates (#n:nat) (#c:pos) (x:endpoint{B.length x.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (prov:U.provisioning c) (slot:P.index c) (src:Src.source{src.signer == prov.signer slot})
  (chain:B.bytes{ready x fuel src chain})
  (av cap:nat) (r:Q.replay av cap{forall reply. r reply == Q.quantum x.conn fuel av cap reply})
  (input:A.cv_input n{forall t. input t == A.input_spec t}) (v:V.verifier) (fail:D.weight) (budget:nat)
  (next:result av cap -> S.bounded n c budget) (st:U.state n c) (test:U.state n c -> Tot real)
  : Lemma (let t = x.conn.cs_model.model_handshake.hs_transcript in
    D.expect (I.play prov input v (query x slot r fail budget next) st) test ==
      D.expect (native x fuel src chain av cap r input fail) (after_attempt prov input v slot t st next test)) =
  let t = x.conn.cs_model.model_handshake.hs_transcript in
  let updated = U.put st slot {(st slot) with seen=t::(st slot).seen} in
  let score = after_attempt prov input v slot t st next test in
  let draws = I.signing_draw A.signing_nonces fail in
  let run = draw x fuel src chain av cap r input in
  let cont nonce = I.play prov input v
    (continue_ x r budget next (Call.observed (prov.signer slot) (input t) nonce)) updated in
  play_query t prov slot input v fail (continue_ x r budget next) st;
  D.bind_ext draws cont (fun nonce -> I.play prov input v
    (continue_ x r budget next (Call.observed (prov.signer slot) (input t) nonce))
    (U.put st slot {(st slot) with seen=t::(st slot).seen}));
  assert (I.play prov input v (query x slot r fail budget next) st == D.bind draws cont);
  let real = native x fuel src chain av cap r input fail in
  D.bind_ext draws (fun nonce -> D.Return (run nonce))
    (fun nonce -> D.Return (draw x fuel src chain av cap r input nonce));
  assert (real == D.map run draws);
  D.expect_bind draws cont test;
  D.expect_ext draws (fun nonce -> D.expect (cont nonce) test) (fun nonce -> score (run nonce));
  D.expect_map_as draws run score (fun nonce -> score (run nonce))

private let singleton (xs:list N.signing_attempt{L.length xs == 1})
  : Lemma (xs == [L.hd xs]) = match xs with | _::[] -> ()

let audited (#c:pos) (prov:U.provisioning c) (slot:P.index c) (i:N.sid)
  (cell:N.cell E.local{cell.side == N.Server /\ E.Server? cell.local.pc /\
    cell.intended == Some (prov.cred slot).verification_point /\
    B.length cell.local.conn.cs_model.model_handshake.hs_transcript <= Bounds.limit})
  (fuel:pos) (src:Src.source{src.signer == prov.signer slot}) (chain:B.bytes{ready cell.local fuel src chain})
  (av cap:nat) (r:Q.replay av cap{forall reply. r reply == Q.quantum cell.local.conn fuel av cap reply})
  (input:A.cv_input Bounds.limit{forall t. input t == A.input_spec t}) (v:V.verifier) (fail:D.weight) (budget:nat)
  (next:result av cap -> S.bounded Bounds.limit c budget) (st:U.state Bounds.limit c) (test:U.state Bounds.limit c -> Tot real)
  : Lemma (let x = cell.local in
    D.expect (I.play prov input v (query x slot r fail budget next) st) test ==
    D.expect (native x fuel src chain av cap r input fail)
      (fun q -> D.expect (I.play prov input v (next q) (Audit.signed prov i cell q st)) test)) =
  let x = cell.local in let t = x.conn.cs_model.model_handshake.hs_transcript in
  simulates x fuel prov slot src chain av cap r input v fail budget next st test;
  let d = native x fuel src chain av cap r input fail in
  let old = after_attempt prov input v slot t st next test in
  let score (q:result av cap) = D.expect (I.play prov input v (next q) (Audit.signed prov i cell q st)) test in
  let ok = signed_once x src #av #cap in
  let eq (q:result av cap) : Lemma (ok q ==> old q == score q) =
    if ok q then (singleton q.attempts; let a = L.hd q.attempts in Audit.one prov slot i cell q st t a.result) in
  FStar.Classical.forall_intro eq;
  D.supported_mono d ok (fun q -> old q == score q);
  D.expect_supported_ext d old score

let routed_query (#c:pos) (names:list (S.published c))
  (cell:N.cell E.local{cell.side == N.Server /\ E.Server? cell.local.pc /\ Some? (Binding.route names cell) /\
    B.length cell.local.conn.cs_model.model_handshake.hs_transcript <= Bounds.limit})
  (#av #cap:nat) (r:Q.replay av cap) (fail:D.weight) (budget:nat) (next:result av cap -> S.bounded Bounds.limit c budget)
  : S.bounded Bounds.limit c (budget+1) =
  query cell.local (Some?.v (Binding.route names cell)) r fail budget next
