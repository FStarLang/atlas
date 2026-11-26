module Atlas.KeySchedule.ActiveFlightAudit

module W = Atlas.KeySchedule.ActiveServerFlightLaw
module I = Atlas.KeySchedule.ActiveFlightInterpreter
module A = Atlas.KeySchedule.ActiveSigningAudit
module T = Atlas.KeySchedule.ActiveTranscriptBounds
module R = Atlas.KeySchedule.ActiveNativeReport
module J = Atlas.KeySchedule.ActiveJointHistory
module Write = Atlas.KeySchedule.ActiveWriteInterpreter
module N = Atlas.KeySchedule.ActiveHandshake
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Call = Atlas.KeySchedule.ActiveSigningCall
module BS = Atlas.KeySchedule.ActiveBufferedSigner
module Program = Atlas.KeySchedule.ActiveCredentialProgram
module Prefix = Atlas.KeySchedule.ActivePrefix
module Clock = Atlas.KeySchedule.ActiveServerClock
module B = TLS13.Bytes
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module RNG = Atlas.KeySchedule.RandomTrace
module L = FStar.List.Tot
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module D = SSProve.Distribution

private let issue (f:Sig.input T.limit) (src:Auth.source) (i:N.sid)
  (cell:N.cell E.local{cell.side == N.Server /\ Sig.selected T.limit src cell.local}) (av cap:nat) (work:pos) (fail:D.weight) :
  Lemma (D.supported (Sig.issue f src cell.local av cap work fail) (fun q -> R.fits T.limit (J.batch i cell q))) =
  let ep = cell.local in let E.Server (Clock.Tick ticks) = ep.pc in
  let t = ep.conn.cs_model.model_handshake.hs_transcript in let ok (q:BS.result av cap) = R.fits T.limit (J.batch i cell q) in
  let base = Program.signing_draw Prefix.signing_nonces fail in let run = Sig.run f src ep ticks av cap in
  let one (v:option Atlas.KeySchedule.Signing.nonce) : Lemma (ok (run v)) =
    let q = Sig.sample f src ep ticks av cap v in let reply = Call.observed src.signer (f t) v in
    let Some u = Atlas.KeySchedule.ActiveServerSignStep.resume t reply in
    (match snd reply with | Some _ | None -> ());
    assert (q.attempts == [{N.transcript=t;result=snd reply}]);
    match cell.intended with | Some _ | None -> () in
  FStar.Classical.forall_intro one; D.supported_all base (fun v -> ok (run v)); D.supported_map base run ok;
  D.bind_ext base (fun v -> D.Return (run v)) (fun v -> D.Return (Sig.run f src ep ticks av cap v));
  let d = Sig.law f src ep ticks av cap fail in assert (d == D.map run base);
  let actual = Sig.issue f src cell.local av cap work fail in assert (actual == d)

let fits (#c:pos) (s:U.provisioning c) (bs:list (Alias.binding s)) (f:W.tools T.limit) (policy:RNG.failure_policy)
  (tail:N.kernel E.local{A.fits_kernel tail}) :
  Lemma (A.fits_kernel (W.kernel s bs f policy tail)) =
  Write.write_law f tail; Write.fits (Write.writes f) tail (W.writes f tail);
  let w = W.writes f tail in let k = W.kernel s bs f policy tail in
  let all = introduce forall i (cell:N.cell E.local) h bytes cap (work:pos).
    D.supported (k.drive cell.side cell.local h bytes cap work) (fun q -> R.fits T.limit (J.batch i cell q))
  with (
    assert (forall id (x:N.cell E.local) hist data c (v:pos).
      D.supported (w.drive x.side x.local hist data c v) (fun q -> R.fits T.limit (J.batch id x q))) by (
      FStar.Tactics.change (quote (squash (A.fits_kernel w))); FStar.Tactics.smt ());
    eliminate forall id (x:N.cell E.local) hist data c (v:pos).
      D.supported (w.drive x.side x.local hist data c v) (fun q -> R.fits T.limit (J.batch id x q)) with i cell h bytes cap work;
    match cell.side with
    | N.Client -> D.supported_all (k.drive N.Client cell.local h bytes cap work) (fun q -> R.fits T.limit (J.batch i cell q))
    | N.Server -> let ep = cell.local in let av = B.length bytes in
      match W.route bs ep with | None -> () | Some b ->
      let src = W.source s b ep.conn.cs_model.model_config in
      let sigs = Sig.kernel f.signing src policy w in
      let prod = Atlas.KeySchedule.ActiveProductionLaw.kernel f.installs f.finished src.cred.verification_point sigs in
      assert (k.drive N.Server ep h bytes cap work == prod.drive N.Server ep h bytes cap work);
      if Atlas.KeySchedule.ActiveProductionLaw.selected T.limit ep then (
        let q = Atlas.KeySchedule.ActiveProductionLaw.issue f.installs f.finished src.cred.verification_point ep av cap in
        assert (q.attempts == []); assert (prod.drive N.Server ep h bytes cap work == D.Return q);
        match cell.intended with | None | Some _ -> ())
      else if Sig.selected T.limit src ep then (
        issue f.signing src i cell (B.length bytes) cap work (policy h 32);
        let d = Sig.issue f.signing src cell.local (B.length bytes) cap work (policy h 32) in
        assert (prod.drive N.Server ep h bytes cap work == d);
        assert (k.drive cell.side cell.local h bytes cap work == d);
        let ok (q:N.quantum E.local N.Server (B.length bytes) cap) = R.fits T.limit (J.batch i cell q) in
        D.supported_mono d (fun q -> R.fits T.limit (J.batch i cell q)) ok;
        D.supported_mono (k.drive cell.side cell.local h bytes cap work) ok (fun q -> R.fits T.limit (J.batch i cell q)))
      else assert (prod.drive N.Server ep h bytes cap work == w.drive N.Server ep h bytes cap work)) in
  assert (A.fits_kernel k) by (FStar.Tactics.norm [delta_only [`%A.fits_kernel]]; FStar.Tactics.exact (quote all))
