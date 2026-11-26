module Atlas.KeySchedule.ActiveFlightInterpreter

open FStar.Real
module W = Atlas.KeySchedule.ActiveServerFlightLaw
module Write = Atlas.KeySchedule.ActiveWriteInterpreter
module Sign = Atlas.KeySchedule.ActiveSigningInterpreter
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module Prod = Atlas.KeySchedule.ActiveProductionLaw
module M = Atlas.KeySchedule.ActiveOnlineReport
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module A = Atlas.KeySchedule.ActiveSigningAudit
module P = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
module T = Atlas.KeySchedule.ActiveTranscriptBounds
module U = Atlas.KeySchedule.ActiveCredentialUnion
module I = Atlas.KeySchedule.ActiveCredentialProgram
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot
module Alias = Atlas.KeySchedule.ActiveAliases
module RNG = Atlas.KeySchedule.RandomTrace
module Live = Atlas.KeySchedule.ActiveLiveSource
module Domain = Atlas.KeySchedule.ActiveServerWriteProjection
module Src = Atlas.KeySchedule.ActiveSigningSource
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module CS = TLS13.Spec.StateMachine

private let rec lookup (#c:pos) (names:list (S.published c)) (leaf:B.bytes) : Tot (option N.point) (decreases names) =
  match names with | [] -> None | x::tl -> if x.leaf = leaf then Some x.point else lookup tl leaf

private let rec point (#c:pos) (s:U.provisioning c) (bs:list (Alias.binding s)) (leaf:B.bytes) :
  Lemma (lookup (L.map (S.publish s) bs) leaf ==
    (match W.by_leaf bs leaf with | None -> None | Some b -> Some (Alias.credential b).verification_point)) (decreases bs) =
  match bs with | [] -> () | b::tl -> if b.leaf <> leaf then point s tl leaf

let finished (#c:pos) (names:list (S.published c)) (f:W.tools T.limit) : Write.ordinary =
  fun r ep _ bytes cap _ ->
    match r as side returns (option (d:N.law (N.quantum E.local side (B.length bytes) cap){
      D.supported d (fun q -> q.attempts == [] \/ side == N.Client)})) with
    | N.Client -> None
    | N.Server ->
      match ep.conn.cs_model.model_config.config_server with | None -> None | Some cfg ->
      match lookup names cfg.CS.server_credential_identity with
      | Some p -> if Prod.selected T.limit ep then
          Some (D.Return (Prod.issue f.installs f.finished p ep (B.length bytes) cap)) else None
      | None -> None

let drive (#c:pos) (names:list (S.published c)) (f:W.tools T.limit) (policy:RNG.failure_policy) (rest:M.drive E.local c) =
  Write.drive (finished names f) (Sign.drive names f.signing policy (Write.drive (Write.writes f) rest))

private let signing (#c:pos) (s:U.provisioning c) (bs:list (Alias.binding s)) (f:Sig.input T.limit)
  (policy:RNG.failure_policy) (tail:N.kernel E.local) =
  let run (r:N.role) (ep:E.local) (h:N.rng_history) (bytes:B.bytes) (cap work:nat) =
    match W.route bs ep with | None -> tail.drive r ep h bytes cap work
    | Some b -> (Sig.kernel f (W.source s b ep.conn.cs_model.model_config) policy tail).drive r ep h bytes cap work in
  {tail with N.drive=run}

private let production (#c:pos) (s:U.provisioning c) (bs:list (Alias.binding s)) (f:W.tools T.limit)
  (policy:RNG.failure_policy) (tail:N.kernel E.local) :
  Lemma (Write.dispatches (finished (L.map (S.publish s) bs) f) (W.kernel s bs f policy tail)
    (signing s bs f.signing policy (W.writes f tail))) =
  let names = L.map (S.publish s) bs in let k = W.kernel s bs f policy tail in
  let next = signing s bs f.signing policy (W.writes f tail) in
  introduce forall (r:N.role) ep h bytes cap (w:pos). k.drive r ep h bytes cap w ==
    (match finished names f r ep h bytes cap w with | Some d -> d | None -> next.drive r ep h bytes cap w)
  with (match ep.conn.cs_model.model_config.config_server with
    | None -> (match r with | N.Client | N.Server -> ())
    | Some cfg -> point s bs cfg.CS.server_credential_identity;
      match r,W.by_leaf bs cfg.CS.server_credential_identity with | N.Client,_ | N.Server,None -> ()
      | N.Server,Some b ->
        let route = W.source s b ep.conn.cs_model.model_config in
        let sigs = Sig.kernel f.signing route policy (W.writes f tail) in
        let prod = Prod.kernel f.installs f.finished route.cred.verification_point sigs in
        assert (k.drive N.Server ep h bytes cap w == prod.drive N.Server ep h bytes cap w);
        if Prod.selected T.limit ep then () else ())

private let slot (#c:pos) (s:U.provisioning c) (bs:list (Alias.binding s))
  (v:N.kernel CS.connection_state{v.credentials == Alias.directory bs /\ Domain.configured v})
  (cell:N.cell E.local{cell.side == N.Server /\ Live.guard E.project v cell.side cell.intended cell.local}) :
  Lemma (match W.route bs cell.local with | None -> False | Some b -> cell.intended == Some (s.cred b.slot).verification_point) =
  eliminate exists (src:Auth.source). Src.installed v src /\ cell.intended == Some src.cred.verification_point /\
    (E.project cell.local).cs_model.model_config == src.cfg with (Domain.installed_route s bs v cell.local src)

module Binding = Atlas.KeySchedule.ActiveLiveBinding

private let raw_at (#c:pos) (guard:Binding.binding E.local) (s:U.provisioning c) (f:Sig.input T.limit) (v:V.verifier)
  (k:N.kernel E.local) (run:M.drive E.local c{M.raw_law guard s k f v (A.signed s) run})
  (i:N.sid) (cell:N.cell E.local{guard cell.side cell.intended cell.local})
  (h:N.rng_history) (bytes:B.bytes) (cap:nat) (w:pos) (budget:nat)
  (next:N.quantum E.local cell.side (B.length bytes) cap -> S.bounded T.limit c budget) (st:U.state T.limit c) (test:U.state T.limit c -> Tot real) :
  Lemma (D.expect (I.play s f v (run i cell h bytes cap w budget next) st) test ==
    D.expect (k.drive cell.side cell.local h bytes cap w) (fun q -> D.expect (I.play s f v (next q) (A.signed s i cell q st)) test)) =
  let all: squash (forall j (x:N.cell E.local) hist data cap (w:pos) budget
    (cont:N.quantum E.local x.side (B.length data) cap -> S.bounded T.limit c budget) (u:U.state T.limit c) t.
    guard x.side x.intended x.local ==>
    D.expect (I.play s f v (run j x hist data cap w budget cont) u) t ==
    D.expect (k.drive x.side x.local hist data cap w)
      (fun q -> D.expect (I.play s f v (cont q) (A.signed s j x q u)) t)) =
    _ by (FStar.Tactics.change (quote (squash (M.raw_law guard s k f v (A.signed s) run))); FStar.Tactics.smt ()) in
  eliminate forall j (x:N.cell E.local) hist data cap (w:pos) budget
    (cont:N.quantum E.local x.side (B.length data) cap -> S.bounded T.limit c budget) (u:U.state T.limit c) t.
    guard x.side x.intended x.local ==>
    D.expect (I.play s f v (run j x hist data cap w budget cont) u) t ==
    D.expect (k.drive x.side x.local hist data cap w)
      (fun q -> D.expect (I.play s f v (cont q) (A.signed s j x q u)) t)
    with i cell h bytes cap w budget next st test

private let signing_law (#c:pos) (s:U.provisioning c) (bs:list (Alias.binding s))
  (spec:N.kernel CS.connection_state{spec.credentials == Alias.directory bs /\ Domain.configured spec})
  (guard:Binding.binding E.local{forall r p x. guard r p x ==> Live.guard E.project spec r p x})
  (f:Sig.input T.limit) (policy:RNG.failure_policy) (v:V.verifier) (tail:N.kernel E.local)
  (rest:M.drive E.local c{M.raw_law guard s tail f v (A.signed s) rest}) :
  Lemma (M.raw_law guard s (signing s bs f policy tail) f v (A.signed s) (Sign.drive (L.map (S.publish s) bs) f policy rest)) =
  let k = signing s bs f policy tail in let names = L.map (S.publish s) bs in let run = Sign.drive names f policy rest in
  let all = introduce forall i (cell:N.cell E.local) h bytes cap (work:pos) budget
    (next:N.quantum E.local cell.side (B.length bytes) cap -> S.bounded T.limit c budget) (st:U.state T.limit c) test.
    guard cell.side cell.intended cell.local ==>
    D.expect (I.play s f v (run i cell h bytes cap work budget next) st) test ==
    D.expect (k.drive cell.side cell.local h bytes cap work)
      (fun q -> D.expect (I.play s f v (next q) (A.signed s i cell q st)) test)
  with introduce _ ==> _ with (
    raw_at guard s f v tail rest i cell h bytes cap work budget next st test;
    let ep = cell.local in let av = B.length bytes in
    match cell.side with
    | N.Client -> (match W.route bs ep with | None | Some _ -> ())
    | N.Server ->
      slot s bs spec cell; let Some b = W.route bs ep in let Some cfg = ep.conn.cs_model.model_config.config_server in
      let src = W.source s b ep.conn.cs_model.model_config in Sign.routes s bs cfg.CS.server_credential_identity;
      let routed = Sig.kernel f src policy tail in
      assert (k.drive N.Server ep h bytes cap work == routed.drive N.Server ep h bytes cap work);
      if Sig.selected T.limit src ep then (
        let d = Sig.issue f src ep av cap work (policy h 32) in
        assert (routed.drive N.Server ep h bytes cap work == d);
        let law = Sig.issue f (W.source s b cell.local.conn.cs_model.model_config) cell.local
          (B.length bytes) cap work (policy h 32) in
        assert (k.drive cell.side cell.local h bytes cap work == law);
        Sign.selected_drive s bs b i cell f policy rest h bytes cap work budget v next st test;
        assert (run i cell h bytes cap work budget next ==
          Sign.drive (L.map (S.publish s) bs) f policy rest i cell h bytes cap work budget next);
        let score (q:N.quantum E.local cell.side (B.length bytes) cap) =
          D.expect (I.play s f v (next q) (A.signed s i cell q st)) test in
        assert (D.expect (k.drive cell.side cell.local h bytes cap work) score == D.expect law score);
        let value (q:N.quantum E.local N.Server (B.length bytes) cap) =
          D.expect (I.play s f v (next q) (A.signed s i cell q st)) test in
        D.expect_ext law score value;
        D.expect_ext law value (fun q -> D.expect (I.play s f v (next q) (A.signed s i cell q st)) test);
        assert (D.expect (I.play s f v (run i cell h bytes cap work budget next) st) test ==
          D.expect law (fun q -> D.expect (I.play s f v (next q) (A.signed s i cell q st)) test)) by (
          FStar.Tactics.grewrite (quote (run i cell h bytes cap work budget next))
            (quote (Sign.drive (L.map (S.publish s) bs) f policy rest i cell h bytes cap work budget next));
          FStar.Tactics.grewrite (quote law) (quote (Sig.issue f (W.source s b cell.local.conn.cs_model.model_config)
            cell.local (B.length bytes) cap work (policy h 32)));
          FStar.Tactics.exact (quote (Sign.selected_drive s bs b i cell f policy rest h bytes cap work budget v next st test))))
      else (match ep.pc with | E.Client _ -> () | E.Server pc ->
        match pc with | Atlas.KeySchedule.ActiveServerClock.Tick _ | _ -> ())) in
  assert (M.raw_law guard s k f v (A.signed s) run) by (
    FStar.Tactics.norm [delta_only [`%M.raw_law]]; FStar.Tactics.exact (quote all))

let law (#c:pos) (s:U.provisioning c) (bs:list (Alias.binding s))
  (spec:N.kernel CS.connection_state{spec.credentials == Alias.directory bs /\ Domain.configured spec})
  (guard:Binding.binding E.local{forall r p x. guard r p x ==> Live.guard E.project spec r p x})
  (f:W.tools T.limit) (policy:RNG.failure_policy) (v:V.verifier) (tail:N.kernel E.local)
  (rest:M.drive E.local c{M.raw_law guard s tail f.signing v (A.signed s) rest}) :
  Lemma (M.raw_law guard s (W.kernel s bs f policy tail) f.signing v (A.signed s)
    (drive (L.map (S.publish s) bs) f policy rest)) =
  let names = L.map (S.publish s) bs in let writes = Write.writes f in let w = W.writes f tail in
  Write.write_law f tail; Write.lift guard s f.signing v writes tail w rest;
  let writer = Write.drive writes rest in signing_law s bs spec guard f.signing policy v w writer;
  production s bs f policy tail;
  Write.lift guard s f.signing v (finished names f) (signing s bs f.signing policy w) (W.kernel s bs f policy tail)
    (Sign.drive names f.signing policy writer)
