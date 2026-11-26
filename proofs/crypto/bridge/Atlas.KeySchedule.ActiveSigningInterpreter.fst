module Atlas.KeySchedule.ActiveSigningInterpreter

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module BS = Atlas.KeySchedule.ActiveBufferedSigner
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module A = Atlas.KeySchedule.ActivePrefix
module Audit = Atlas.KeySchedule.ActiveSigningAudit
module U = Atlas.KeySchedule.ActiveCredentialUnion
module P = Atlas.KeySchedule.ActiveCredentialProjection
module I = Atlas.KeySchedule.ActiveCredentialProgram
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module T = Atlas.KeySchedule.ActiveTranscriptBounds
module V = Atlas.KeySchedule.ClientSignature
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Call = Atlas.KeySchedule.ActiveSigningCall
module B = TLS13.Bytes
module D = SSProve.Distribution

let audited (#c:pos) (s:U.provisioning c) (slot:P.index c) (i:N.sid)
  (cell:N.cell E.local{cell.side == N.Server /\ E.Server? cell.local.pc /\
    cell.intended == Some (s.cred slot).verification_point /\
    B.length cell.local.conn.cs_model.model_handshake.hs_transcript <= T.limit})
  (src:Auth.source{src.signer == s.signer slot}) (f:Sig.input T.limit)
  (ticks:pos) (av cap budget:nat) (fail:D.weight) (v:V.verifier)
  (next:BS.result av cap -> S.bounded T.limit c budget) (st:U.state T.limit c) (test:U.state T.limit c -> Tot real) :
  Lemma (D.expect (I.play s f v (BS.query cell.local slot (Sig.replay f cell.local.conn ticks av cap) fail budget next) st) test ==
    D.expect (Sig.law f src cell.local ticks av cap fail)
      (fun q -> D.expect (I.play s f v (next q) (Audit.signed s i cell q st)) test)) =
  let ep = cell.local in let t = ep.conn.cs_model.model_handshake.hs_transcript in
  let draws = I.signing_draw A.signing_nonces fail in let run = Sig.run f src ep ticks av cap in
  let r = Sig.replay f ep.conn ticks av cap in let k = BS.continue_ ep r budget next in
  let updated = U.put st slot {(st slot) with seen=t::(st slot).seen} in
  let cont nonce = I.play s f v (k (Call.observed (s.signer slot) (f t) nonce)) updated in
  let score (q:BS.result av cap) = D.expect (I.play s f v (next q) (Audit.signed s i cell q st)) test in
  BS.play_query t s slot f v fail k st;
  let p = BS.query ep slot r fail budget next in
  assert (p == SSProve.Oracle.Call (I.Attempt slot ep.conn.cs_model.model_handshake.hs_transcript fail)
    (BS.continue_ ep r budget next));
  D.bind_ext draws cont (fun nonce -> I.play s f v (k (Call.observed (s.signer slot) (f t) nonce))
    (U.put st slot {(st slot) with seen=t::(st slot).seen}));
  assert (I.play s f v (BS.query ep slot r fail budget next) st == D.bind draws cont);
  let one (nonce:option Atlas.KeySchedule.Signing.nonce) : Lemma (D.expect (cont nonce) test == score (run nonce)) =
    let reply = Call.observed src.signer (f t) nonce in
    let q = Sig.sample f src ep ticks av cap nonce in
    let Some u = Atlas.KeySchedule.ActiveServerSignStep.resume t reply in
    (match snd reply with | Some _ | None -> ());
    assert (q.attempts == [{N.transcript=t;result=snd reply}]);
    Audit.one s slot i cell q st t (snd reply) in
  FStar.Classical.forall_intro one;
  D.expect_bind draws cont test;
  D.bind_ext draws (fun nonce -> D.Return (run nonce))
    (fun nonce -> D.Return (Sig.run f src ep ticks av cap nonce));
  let d = Sig.law f src ep ticks av cap fail in
  assert (d == D.map (Sig.run f src ep ticks av cap) (I.signing_draw A.signing_nonces fail));
  D.expect_map_as draws run score (fun nonce -> D.expect (cont nonce) test)

module Flight = Atlas.KeySchedule.ActiveServerFlightLaw
module Alias = Atlas.KeySchedule.ActiveAliases
module Mon = Atlas.KeySchedule.ActiveOnlineReport
module Clock = Atlas.KeySchedule.ActiveServerClock
module RNG = Atlas.KeySchedule.RandomTrace
module L = FStar.List.Tot

let rec by_leaf (#c:pos) (names:list (S.published c)) (leaf:B.bytes) : Tot (option (P.index c)) (decreases names) =
  match names with | [] -> None | x::tl -> if x.leaf = leaf then Some x.slot else by_leaf tl leaf

let rec routes (#c:pos) (s:U.provisioning c) (bs:list (Alias.binding s)) (leaf:B.bytes) :
  Lemma (by_leaf (L.map (S.publish s) bs) leaf ==
    (match Flight.by_leaf bs leaf with | Some b -> Some b.slot | None -> None)) (decreases bs) =
  match bs with | [] -> () | b::tl -> if b.leaf <> leaf then routes s tl leaf

let drive (#c:pos) (names:list (S.published c)) (f:Sig.input T.limit) (policy:RNG.failure_policy)
  (tail:Mon.drive E.local c) : Mon.drive E.local c =
  fun i cell hist bytes cap work budget next ->
    let ep = cell.local in
    let fallback () = tail i cell hist bytes cap work budget next in
    (match cell.side as r returns
      ((N.quantum E.local r (B.length bytes) cap -> S.bounded T.limit c budget) -> S.bounded T.limit c (budget+work)) with
    | N.Client -> (fun _ -> fallback ())
    | N.Server -> (fun resume -> match ep.pc,ep.conn.cs_model.model_config.config_server with
      | E.Server (Clock.Tick ticks),Some cfg ->
        let leaf = cfg.TLS13.Spec.StateMachine.server_credential_identity in
        (match by_leaf names leaf with
         | Some j -> if Sig.selected_leaf T.limit leaf ep then (
           let r = Sig.replay f ep.conn ticks (B.length bytes) cap in
           let p = BS.query ep j r (policy hist 32) budget resume in
           SSProve.QueryBound.monotone p (budget+1) (budget+work); p) else fallback ()
         | None -> fallback ())
      | _,_ -> fallback ())) next

let selected_drive (#c:pos) (s:U.provisioning c) (bs:list (Alias.binding s)) (b:Alias.binding s)
  (i:N.sid) (cell:N.cell E.local{cell.side == N.Server /\ Flight.route bs cell.local == Some b /\
    cell.intended == Some (s.cred b.slot).verification_point /\
    Sig.selected T.limit (Flight.source s b cell.local.conn.cs_model.model_config) cell.local})
  (f:Sig.input T.limit) (policy:RNG.failure_policy) (tail:Mon.drive E.local c)
  (hist:N.rng_history) (bytes:B.bytes) (cap:nat) (work:pos) (budget:nat) (v:V.verifier)
  (next:BS.result (B.length bytes) cap -> S.bounded T.limit c budget)
  (st:U.state T.limit c) (test:U.state T.limit c -> Tot real) :
  Lemma (let ep = cell.local in let src = Flight.source s b ep.conn.cs_model.model_config in
    D.expect (I.play s f v (drive (L.map (S.publish s) bs) f policy tail i cell hist bytes cap work budget next) st) test ==
    D.expect (Sig.issue f src ep (B.length bytes) cap work (policy hist 32))
      (fun q -> D.expect (I.play s f v (next q) (Audit.signed s i cell q st)) test)) =
  let ep = cell.local in let av = B.length bytes in let names = L.map (S.publish s) bs in
  let src = Flight.source s b ep.conn.cs_model.model_config in
  let Some cfg = ep.conn.cs_model.model_config.config_server in let E.Server (Clock.Tick ticks) = ep.pc in
  let leaf = cfg.TLS13.Spec.StateMachine.server_credential_identity in
  routes s bs leaf;
  assert (by_leaf names leaf == Some b.slot /\ Sig.selected_leaf T.limit leaf ep);
  let r = Sig.replay f ep.conn ticks av cap in let fail = policy hist 32 in
  assert (drive names f policy tail i cell hist bytes cap work budget next == BS.query ep b.slot r fail budget next);
  let d = Sig.issue f src ep av cap work fail in
  assert (d == Sig.law f src ep ticks av cap fail);
  assert (D.expect (I.play s f v (drive names f policy tail i cell hist bytes cap work budget next) st) test ==
    D.expect d (fun q -> D.expect (I.play s f v (next q) (Audit.signed s i cell q st)) test)) by (
    FStar.Tactics.grewrite (quote (drive names f policy tail i cell hist bytes cap work budget next))
      (quote (BS.query ep b.slot r fail budget next)); FStar.Tactics.grewrite (quote d) (quote (Sig.law f src ep ticks av cap fail));
    FStar.Tactics.grewrite (quote r) (quote (Sig.replay f ep.conn ticks av cap));
    FStar.Tactics.grewrite (quote ep) (quote cell.local);
    FStar.Tactics.exact (quote (audited s b.slot i cell src f ticks av cap budget fail v next st test)));
  _ by (
    FStar.Tactics.norm [zeta];
    FStar.Tactics.grewrite (quote (L.map (S.publish s) bs)) (quote names);
    FStar.Tactics.grewrite (quote cell.local) (quote ep);
    FStar.Tactics.grewrite (quote (Flight.source s b ep.conn.cs_model.model_config)) (quote src);
    FStar.Tactics.grewrite (quote (policy hist 32)) (quote fail);
    FStar.Tactics.grewrite (quote (B.length bytes)) (quote av);
    FStar.Tactics.grewrite (quote (Sig.issue f src ep av cap work fail)) (quote d);
    FStar.Tactics.assumption ())
