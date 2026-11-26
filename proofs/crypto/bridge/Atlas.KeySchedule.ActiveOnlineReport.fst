module Atlas.KeySchedule.ActiveOnlineReport

module S = Atlas.KeySchedule.ActiveCredentialScheduler
module R = Atlas.KeySchedule.ActiveCredentialReceipt
module P = Atlas.KeySchedule.ActiveCredentialProjection
module I = Atlas.KeySchedule.ActiveCredentialProgram
module A = Atlas.KeySchedule.ActivePrefix
module Cut = Atlas.KeySchedule.ActiveCut
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module V = Atlas.KeySchedule.ClientSignature
module J = Atlas.KeySchedule.ActiveClientJournal
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module Native = Atlas.KeySchedule.ActiveNativeReport
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module L = FStar.List.Tot
module Coupled = Atlas.KeySchedule.ActiveCredentialCoupling
module D = SSProve.Distribution
open FStar.Real

let rec slot (#c:pos) (names:list (S.published c)) (point:N.point)
  : Tot (option (P.index c)) (decreases names) =
  match names with | [] -> None | x::tl -> if x.point = point then Some x.slot else slot tl point

let rec routed (#c:pos) (s:U.provisioning c) (bs:list (Alias.binding s)) (b:Alias.binding s)
  : Lemma (requires L.memP b bs)
    (ensures slot (L.map (S.publish s) bs) (s.cred b.slot).verification_point == Some b.slot) (decreases bs) =
  match bs with | [] -> false_elim () | x::tl ->
    if (s.cred x.slot).verification_point = (s.cred b.slot).verification_point then ()
    else routed s tl b

type report (c:pos) = P.index c & A.candidate Bounds.limit

let observe (#s:Type0) (#c:pos) (#n #cap:nat) (names:list (S.published c))
  (project:s -> CS.connection_state) (r:R.reader) (cell:N.cell s) (first:bool)
  (q:N.quantum s cell.side n cap) : option (report c) =
  match first,cell.side,cell.intended with
  | true,N.Client,Some p -> (match Cut.accepts q.milestones,slot names p with
    | Some _,Some i -> (match R.candidate r (project q.local') with
      | None -> None | Some candidate -> Some (i,candidate))
    | _,_ -> None)
  | _,_,_ -> None

private let accept (#n:nat) (#c:pos) (i:P.index c) (candidate:A.candidate n) (budget:nat)
  (next:I.program n c{Q.bounded next budget}) : S.bounded n c (budget+1) =
  O.Call (I.Accept i candidate) (fun _ -> next)

let issue (#c:pos) (#budget:nat) (o:option (report c)) (next:S.bounded Bounds.limit c budget)
  : S.bounded Bounds.limit c (budget+1) =
  match o with | None -> Q.monotone next budget (budget+1); next
  | Some (i,candidate) -> accept #Bounds.limit #c i candidate budget next

type drive (s:Type0) (c:pos) = N.sid -> cell:N.cell s -> N.rng_history -> input:B.bytes ->
  cap:nat -> fuel:pos -> budget:nat ->
  (N.quantum s cell.side (B.length input) cap -> S.bounded Bounds.limit c budget) ->
  Tot (S.bounded Bounds.limit c (budget+fuel))

private let reported (#s:Type0) (#c:pos) (#av #cap:nat) (names:list (S.published c))
  (project:s -> CS.connection_state) (r:R.reader) (cell:N.cell s) (first:bool) (budget:nat)
  (next:N.quantum s cell.side av cap -> S.bounded Bounds.limit c budget) (q:N.quantum s cell.side av cap)
  : S.bounded Bounds.limit c (budget+1) = issue #c #budget (observe names project r cell first q) (next q)

let monitor (#s:Type0) (#c:pos) (names:list (S.published c))
  (project:s -> CS.connection_state) (r:R.reader) (run:drive s c) : S.drive_program s Bounds.limit c =
  fun i cell first hist input cap fuel budget next ->
    run i cell hist input cap fuel (budget+1) (reported names project r cell first budget next)

let apply_report (#c:pos) (prov:U.provisioning c) (input:A.cv_input Bounds.limit) (v:V.verifier)
  (st:U.state Bounds.limit c) (o:option (report c)) =
  match o with | None -> st | Some (i,cert) -> U.report_state input (U.public prov) v st i cert

private let issued (#c:pos) (prov:U.provisioning c) (input:A.cv_input Bounds.limit) (v:V.verifier)
  (o:option (report c)) (budget:nat) (next:S.bounded Bounds.limit c budget) (st:U.state Bounds.limit c)
  : Lemma (I.play prov input v (issue #c #budget o next) st ==
    I.play prov input v next (apply_report prov input v st o)) =
  match o with | None -> () | Some (i,cert) -> ()

type signing_update (s:Type0) (c:pos) = i:N.sid -> cell:N.cell s ->
  #available:nat -> #cap:nat -> N.quantum s cell.side available cap -> U.state Bounds.limit c -> U.state Bounds.limit c

let marked (#s:Type0) (#c:pos) (names:list (S.published c)) (project:s -> CS.connection_state) (r:R.reader)
  (prov:U.provisioning c) (input:A.cv_input Bounds.limit) (v:V.verifier) (signed:signing_update s c)
  : Coupled.update s Bounds.limit c =
  fun i cell first #av #cap q st -> apply_report prov input v (signed i cell q st) (observe names project r cell first q)

module Live = Atlas.KeySchedule.ActiveLiveBinding

let raw_law (#s:Type0) (#c:pos) (guard:Live.binding s) (prov:U.provisioning c) (k:N.kernel s) (input:A.cv_input Bounds.limit)
  (v:V.verifier) (signed:signing_update s c) (run:drive s c) =
  forall i (cell:N.cell s) hist bytes cap (fuel:pos) budget
    (resume:N.quantum s cell.side (B.length bytes) cap -> S.bounded Bounds.limit c budget) (st:U.state Bounds.limit c) test.
    guard cell.side cell.intended cell.local ==>
    D.expect (I.play prov input v (run i cell hist bytes cap fuel budget resume) st) test ==
    D.expect (k.drive cell.side cell.local hist bytes cap fuel)
      (fun q -> D.expect (I.play prov input v (resume q) (signed i cell q st)) test)

let composed (#s:Type0) (#c:pos) (guard:Live.binding s) (names:list (S.published c)) (project:s -> CS.connection_state) (r:R.reader)
  (prov:U.provisioning c) (k:N.kernel s) (input:A.cv_input Bounds.limit) (v:V.verifier)
  (signed:signing_update s c) (run:drive s c{raw_law guard prov k input v signed run})
  : Lemma (Coupled.guarded_law guard prov k input v (marked names project r prov input v signed) (monitor names project r run)) =
  introduce forall i (cell:N.cell s) first hist bytes cap (fuel:pos) budget
      (resume:N.quantum s cell.side (B.length bytes) cap -> S.bounded Bounds.limit c budget) (st:U.state Bounds.limit c) test.
    guard cell.side cell.intended cell.local ==>
    D.expect (I.play prov input v (monitor names project r run i cell first hist bytes cap fuel budget resume) st) test ==
    D.expect (k.drive cell.side cell.local hist bytes cap fuel)
      (fun q -> D.expect (I.play prov input v (resume q) (marked names project r prov input v signed i cell first q st)) test)
  with (if guard cell.side cell.intended cell.local then (
    let observe = observe names project r cell first in
    let next = reported names project r cell first budget resume in
    eliminate forall j (x:N.cell s) ds data cap (f:pos) cost
      (cont:N.quantum s x.side (B.length data) cap -> S.bounded Bounds.limit c cost) (u:U.state Bounds.limit c) t.
      guard x.side x.intended x.local ==>
      D.expect (I.play prov input v (run j x ds data cap f cost cont) u) t ==
      D.expect (k.drive x.side x.local ds data cap f)
        (fun q -> D.expect (I.play prov input v (cont q) (signed j x q u)) t)
      with i cell hist bytes cap fuel (budget+1) next st test;
    FStar.Classical.forall_intro (fun q -> issued prov input v (observe q) budget (resume q) (signed i cell q st));
    D.expect_ext (k.drive cell.side cell.local hist bytes cap fuel)
      (fun q -> D.expect (I.play prov input v (next q) (signed i cell q st)) test)
      (fun q -> D.expect (I.play prov input v (resume q) (marked names project r prov input v signed i cell first q st)) test)))

let first_report (#s:Type0) (#c:pos) (#n #cap:nat) (prov:U.provisioning c)
  (bs:list (Alias.binding prov)) (b:Alias.binding prov{L.memP b bs})
  (project:s -> CS.connection_state) (reader:R.reader{R.faithful reader})
  (cell:N.cell s{cell.side == N.Client /\ cell.intended == Some (prov.cred b.slot).verification_point})
  (q:N.quantum s N.Client n cap{Some? (Cut.accepts q.milestones)})
  (idx:nat) (m:CS.connection_model)
  (input:A.cv_input Bounds.limit{forall t. input t == A.input_spec t})
  (v:V.verifier{V.realizes (B.length b.leaf) 130 A.signature_limit v /\
    V.realizes (B.length (U.public prov b.slot)) 130 A.signature_limit v})
  (prior:list Atlas.KeySchedule.ActivePrefixTrace.stamped{Native.fits Bounds.limit prior})
  (st:U.state Bounds.limit c)
  : Lemma (requires (let after = project q.local' in J.exact after /\
    J.journal after == Some (after.cs_model,Some (idx,m)) /\
    Atlas.KeySchedule.ActiveClient.binds_name after.cs_model.model_config b.leaf) /\
    (st b.slot).seen == Native.seen Bounds.limit (prov.cred b.slot).verification_point prior [])
    (ensures (match observe (L.map (S.publish prov) bs) project reader cell true q with
      | None -> False
      | Some (i,candidate) -> i == b.slot /\ A.valid input (U.public prov i) v candidate /\
        ((U.report_state input (U.public prov) v st i candidate i).bad <==> (st i).bad \/
         (~(st i).exposed /\ ~(exists sid out. L.memP (sid,(prov.cred i).verification_point,
           ({N.transcript=fst candidate;result=out} <: N.signing_attempt)) prior))))) =
  let after = project q.local' in
  Bounds.client after idx m;
  let candidate = Alias.accepted prov b Bounds.limit input v after idx m prior st in
  let Some cv = m.model_handshake.hs_certificate_verify in
  R.accepted reader after idx m (fst candidate) cv;
  routed prov bs b
