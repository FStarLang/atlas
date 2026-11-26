module Atlas.KeySchedule.ActiveWriteInterpreter

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module M = Atlas.KeySchedule.ActiveOnlineReport
module A = Atlas.KeySchedule.ActiveSigningAudit
module I = Atlas.KeySchedule.ActiveCredentialProgram
module U = Atlas.KeySchedule.ActiveCredentialUnion
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module T = Atlas.KeySchedule.ActiveTranscriptBounds
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module V = Atlas.KeySchedule.ClientSignature
module Live = Atlas.KeySchedule.ActiveLiveBinding
module D = SSProve.Distribution
module B = TLS13.Bytes
module W = Atlas.KeySchedule.ActiveServerFlightLaw
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw
module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module Install = Atlas.KeySchedule.ActiveInstallLaw

type ordinary = r:N.role -> E.local -> N.rng_history -> bytes:B.bytes -> cap:nat -> work:pos ->
  Tot (option (d:N.law (N.quantum E.local r (B.length bytes) cap){
    D.supported d (fun q -> q.attempts == [] \/ r == N.Client)}))

let drive (#c:pos) (op:ordinary) (rest:M.drive E.local c) : M.drive E.local c =
  fun i cell h bytes cap work budget next ->
    match op cell.side cell.local h bytes cap work with
    | None -> rest i cell h bytes cap work budget next
    | Some d -> let p = A.ordinary d budget next in SSProve.QueryBound.monotone p budget (budget+work); p

let dispatches (op:ordinary) (k tail:N.kernel E.local) =
  forall r ep h bytes cap (work:pos). k.drive r ep h bytes cap work ==
    (match op r ep h bytes cap work with | Some d -> d | None -> tail.drive r ep h bytes cap work)

let lift (#c:pos) (guard:Live.binding E.local) (s:U.provisioning c) (f:Sig.input T.limit) (v:V.verifier)
  (op:ordinary) (tail:N.kernel E.local) (k:N.kernel E.local{dispatches op k tail})
  (rest:M.drive E.local c{M.raw_law guard s tail f v (A.signed s) rest}) :
  Lemma (M.raw_law guard s k f v (A.signed s) (drive op rest)) =
  let all = introduce forall i (cell:N.cell E.local) h bytes cap (work:pos) budget
    (next:N.quantum E.local cell.side (B.length bytes) cap -> S.bounded T.limit c budget) (st:U.state T.limit c) test.
    guard cell.side cell.intended cell.local ==>
    D.expect (I.play s f v (drive op rest i cell h bytes cap work budget next) st) test ==
    D.expect (k.drive cell.side cell.local h bytes cap work)
      (fun q -> D.expect (I.play s f v (next q) (A.signed s i cell q st)) test)
  with introduce _ ==> _ with (
    eliminate forall r ep hist data budget (w:pos). k.drive r ep hist data budget w ==
      (match op r ep hist data budget w with | Some d -> d | None -> tail.drive r ep hist data budget w)
      with cell.side cell.local h bytes cap work;
    match op cell.side cell.local h bytes cap work with
    | Some d -> A.ordinary_law s i cell d f v budget next st test
    | None ->
      assert (forall j (x:N.cell E.local) hist data cap (w:pos) budget
        (cont:N.quantum E.local x.side (B.length data) cap -> S.bounded T.limit c budget) (u:U.state T.limit c) t.
        guard x.side x.intended x.local ==>
        D.expect (I.play s f v (rest j x hist data cap w budget cont) u) t ==
        D.expect (tail.drive x.side x.local hist data cap w)
          (fun q -> D.expect (I.play s f v (cont q) (A.signed s j x q u)) t)) by (
          FStar.Tactics.change (quote (squash (M.raw_law guard s tail f v (A.signed s) rest))); FStar.Tactics.smt ());
      eliminate forall j (x:N.cell E.local) hist data cap (w:pos) budget
        (cont:N.quantum E.local x.side (B.length data) cap -> S.bounded T.limit c budget) (u:U.state T.limit c) t.
        guard x.side x.intended x.local ==>
        D.expect (I.play s f v (rest j x hist data cap w budget cont) u) t ==
        D.expect (tail.drive x.side x.local hist data cap w)
          (fun q -> D.expect (I.play s f v (cont q) (A.signed s j x q u)) t)
        with i cell h bytes cap work budget next st test) in
  assert (M.raw_law guard s k f v (A.signed s) (drive op rest)) by (
    FStar.Tactics.norm [delta_only [`%M.raw_law]]; FStar.Tactics.exact (quote all))

let writes (#n:nat) (f:W.tools n) : ordinary =
  fun r ep _ bytes cap _ ->
    let av = B.length bytes in
    match r as side returns (option (d:N.law (N.quantum E.local side (B.length bytes) cap){
      D.supported d (fun q -> q.attempts == [] \/ side == N.Client)})) with
    | N.Client -> None
    | N.Server ->
      if CV.selected ep then Some (D.Return (CV.issue f.verify ep av cap))
      else if Cert.selected ep then Some (D.Return (Cert.issue f.certificate ep av cap))
      else if EE.selected ep then Some (D.Return (EE.issue f.extensions ep av cap))
      else if Install.selected n ep then Some (D.Return (Install.issue f.installs ep av cap))
      else None

let write_law (#n:nat) (f:W.tools n) (tail:N.kernel E.local) :
  Lemma (dispatches (writes f) (W.writes f tail) tail) =
  let k = W.writes f tail in
  introduce forall (r:N.role) ep h bytes cap (work:pos). k.drive r ep h bytes cap work ==
    (match writes f r ep h bytes cap work with | Some d -> d | None -> tail.drive r ep h bytes cap work)
  with (match r with | N.Client -> () | N.Server ->
    if CV.selected ep then () else if Cert.selected ep then () else if EE.selected ep then ()
    else if Install.selected n ep then () else ())

module J = Atlas.KeySchedule.ActiveJointHistory
module R = Atlas.KeySchedule.ActiveNativeReport

let fits (op:ordinary) (tail:N.kernel E.local{A.fits_kernel tail}) (k:N.kernel E.local{dispatches op k tail}) :
  Lemma (A.fits_kernel k) =
  let all = introduce forall i (cell:N.cell E.local) h bytes cap (w:pos).
    D.supported (k.drive cell.side cell.local h bytes cap w) (fun q -> R.fits T.limit (J.batch i cell q))
  with (
    eliminate forall r ep hist data c (work:pos). k.drive r ep hist data c work ==
      (match op r ep hist data c work with | Some d -> d | None -> tail.drive r ep hist data c work)
      with cell.side cell.local h bytes cap w;
    match op cell.side cell.local h bytes cap w with
    | None -> assert (forall id (x:N.cell E.local) hist data c (work:pos).
        D.supported (tail.drive x.side x.local hist data c work) (fun q -> R.fits T.limit (J.batch id x q))) by (
        FStar.Tactics.change (quote (squash (A.fits_kernel tail))); FStar.Tactics.smt ());
      eliminate forall id (x:N.cell E.local) hist data c (work:pos).
        D.supported (tail.drive x.side x.local hist data c work) (fun q -> R.fits T.limit (J.batch id x q))
        with i cell h bytes cap w
    | Some d ->
      let one (q:N.quantum E.local cell.side (B.length bytes) cap) :
        Lemma ((q.attempts == [] \/ cell.side == N.Client) ==> R.fits T.limit (J.batch i cell q)) =
        match cell.side,cell.intended with | N.Server,Some _ | _,_ -> () in
      FStar.Classical.forall_intro one; D.supported_mono d (fun q -> q.attempts == [] \/ cell.side == N.Client)
        (fun q -> R.fits T.limit (J.batch i cell q))) in
  assert (A.fits_kernel k) by (FStar.Tactics.norm [delta_only [`%A.fits_kernel]]; FStar.Tactics.exact (quote all))
