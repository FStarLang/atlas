module Atlas.KeySchedule.ActiveSigningAudit

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveCut
module J = Atlas.KeySchedule.ActiveJointHistory
module AC = Atlas.KeySchedule.ActiveAuditCut
module R = Atlas.KeySchedule.ActiveNativeReport
module U = Atlas.KeySchedule.ActiveCredentialUnion
module P = Atlas.KeySchedule.ActiveCredentialProjection
module M = Atlas.KeySchedule.ActiveOnlineReport
module T = Atlas.KeySchedule.ActiveTranscriptBounds
module D = SSProve.Distribution
module B = TLS13.Bytes
module H = Atlas.KeySchedule.ActiveCredentialHistory
module Coins = Atlas.KeySchedule.ActiveRefreshProgram
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module I = Atlas.KeySchedule.ActiveCredentialProgram
module A = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
open FStar.Real

private let rec bounded (xs:list C.stamped) : b:bool{b <==> R.fits T.limit xs} =
  match xs with | [] -> true | (_,_,a)::tl -> B.length a.N.transcript <= T.limit && bounded tl

private let rec slot (#c:pos) (prov:U.provisioning c) (p:N.point) (n:nat{n <= c})
  : Tot (r:option (P.index c){match r with
    | Some j -> (prov.cred j).verification_point == p
    | None -> forall (j:P.index c). j < n ==> (prov.cred j).verification_point <> p}) (decreases n) =
  if n = 0 then None else if (prov.cred (n-1)).verification_point = p then Some (n-1)
  else slot prov p (n-1)

let signed (#s:Type0) (#c:pos) (prov:U.provisioning c) : M.signing_update s c =
  fun i cell #av #cap q st ->
    let xs = J.batch i cell q in
    if not (bounded xs) then (fun j -> {(st j) with bad=true})
    else match cell.side,cell.intended with
    | N.Server,Some p -> (match slot prov p c with
      | Some j -> H.signs st j i p q.attempts
      | None -> st)
    | _,_ -> st

private let rec other (i:N.sid) (p:N.point) (point:N.point{p <> point}) (xs:list N.signing_attempt)
  (acc:Atlas.KeySchedule.ActivePrefix.calls T.limit)
  : Lemma (requires R.fits T.limit (N.tag_attempts i p xs))
    (ensures R.seen T.limit point (N.tag_attempts i p xs) acc == acc) (decreases xs) =
  match xs with | [] -> () | _::tl -> other i p point tl acc

let step (#s:Type0) (#c:pos) (prov:U.provisioning c) (i:N.sid) (cell:N.cell s) (#av #cap:nat)
  (q:N.quantum s cell.side av cap) (st:U.state T.limit c)
  : Lemma (requires R.fits T.limit (J.batch i cell q))
    (ensures AC.changes prov i cell q st (signed prov i cell q st)) =
  match cell.side,cell.intended with
  | N.Server,Some p -> (match slot prov p c with
    | Some j -> FStar.Classical.forall_intro (fun (k:P.index c) -> H.batch prov st j k i q.attempts)
    | None -> FStar.Classical.forall_intro (fun (j:P.index c) -> other i p (prov.cred j).verification_point q.attempts (st j).seen))
  | _,_ -> ()

let idle (#s:Type0) (#c:pos) (prov:U.provisioning c) (i:N.sid) (cell:N.cell s) (#av #cap:nat)
  (q:N.quantum s cell.side av cap) (st:U.state T.limit c)
  : Lemma (requires q.attempts == [] \/ cell.side == N.Client)
    (ensures signed prov i cell q st == st) =
  match cell.side,cell.intended with
  | N.Server,Some p -> (match slot prov p c with | None | Some _ -> ())
  | _,_ -> ()

let one (#s:Type0) (#c:pos) (prov:U.provisioning c) (j:P.index c) (i:N.sid)
  (cell:N.cell s{cell.side == N.Server /\ cell.intended == Some (prov.cred j).verification_point})
  (#av #cap:nat) (q:N.quantum s cell.side av cap) (st:U.state T.limit c)
  (t:Atlas.KeySchedule.ActivePrefix.transcript T.limit) (out:option B.bytes)
  : Lemma (requires q.attempts == [{N.transcript=t;result=out}])
    (ensures signed prov i cell q st == U.put st j {(st j) with seen=t::(st j).seen}) =
  match slot prov (prov.cred j).verification_point c with | None -> false_elim () | Some k -> assert (k == j)

let fits_kernel (#s:Type0) (k:N.kernel s) =
  forall i (cell:N.cell s) hist bytes cap (fuel:pos).
    D.supported (k.drive cell.side cell.local hist bytes cap fuel) (fun q -> R.fits T.limit (J.batch i cell q))

let local (#s:Type0) (#c:pos) (prov:U.provisioning c) (k:N.kernel s)
  : Lemma (requires fits_kernel k)
    (ensures AC.local prov k (AC.raw (signed prov))) =
  introduce forall i (cell:N.cell s) first hist bytes cap (fuel:pos) (st:U.state T.limit c).
    D.supported (k.drive cell.side cell.local hist bytes cap fuel)
      (fun q -> AC.changes prov i cell q st (AC.raw (signed prov) i cell first q st))
  with (
    let d = k.drive cell.side cell.local hist bytes cap fuel in
    let fits (q:N.quantum s cell.side (B.length bytes) cap) = R.fits T.limit (J.batch i cell q) in
    let changes (q:N.quantum s cell.side (B.length bytes) cap) =
      AC.changes prov i cell q st (AC.raw (signed prov) i cell first q st) in
    eliminate forall id (x:N.cell s) h input budget (f:pos).
      D.supported (k.drive x.side x.local h input budget f) (fun q -> R.fits T.limit (J.batch id x q))
      with i cell hist bytes cap fuel;
    let one (q:N.quantum s cell.side (B.length bytes) cap) : Lemma (fits q ==> changes q) =
      if fits q then step prov i cell q st in
    FStar.Classical.forall_intro one;
    D.supported_mono d fits changes)

let ordinary (#a:Type0) (#c:pos) (d:N.law a) (budget:nat) (resume:a -> S.bounded T.limit c budget)
  : p:S.bounded T.limit c budget{p == Coins.coins d resume} =
  Coins.cost d resume budget; Coins.coins d resume

private let normalized (#a:Type0) (d:N.law a) : Lemma (D.mass #a d == 1.0R) = ()

let ordinary_law (#s:Type0) (#c:pos) (prov:U.provisioning c) (i:N.sid) (cell:N.cell s) (#av #cap:nat)
  (d:N.law (N.quantum s cell.side av cap){D.supported d (fun q -> q.attempts == [] \/ cell.side == N.Client)})
  (input:A.cv_input T.limit) (v:V.verifier) (budget:nat)
  (resume:N.quantum s cell.side av cap -> S.bounded T.limit c budget) (st:U.state T.limit c) (test:U.state T.limit c -> Tot real)
  : Lemma (D.expect (I.play prov input v (ordinary d budget resume) st) test ==
    D.expect d (fun q -> D.expect (I.play prov input v (resume q) (signed prov i cell q st)) test)) =
  let old q = D.expect (I.play prov input v (resume q) st) test in
  let score q = D.expect (I.play prov input v (resume q) (signed prov i cell q st)) test in
  let eq (q:N.quantum s cell.side av cap) : Lemma ((q.attempts == [] \/ cell.side == N.Client) ==> old q == score q) =
    if q.attempts == [] \/ cell.side == N.Client then idle prov i cell q st in
  FStar.Classical.forall_intro eq;
  D.supported_mono d (fun q -> q.attempts == [] \/ cell.side == N.Client) (fun q -> old q == score q);
  D.expect_supported_ext d old score;
  normalized d;
  Coins.score_with_abort prov input v st test d resume
