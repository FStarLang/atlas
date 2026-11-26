module Atlas.KeySchedule.ActiveAuditCut

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module C = Atlas.KeySchedule.ActiveCredentialCoupling
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Mon = Atlas.KeySchedule.ActiveOnlineReport
module Audit = Atlas.KeySchedule.ActiveAuditReplay
module J = Atlas.KeySchedule.ActiveJointHistory
module Hist = Atlas.KeySchedule.ActiveCredentialHistory
module R = Atlas.KeySchedule.ActiveNativeReport
module P = Atlas.KeySchedule.ActiveCredentialProjection
module L = FStar.List.Tot
module B = TLS13.Bytes
module D = SSProve.Distribution
module CS = TLS13.Spec.StateMachine
module X = Atlas.KeySchedule.ActiveTraceProjection
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module V = Atlas.KeySchedule.ClientSignature
module A = Atlas.KeySchedule.ActivePrefix
module Reader = Atlas.KeySchedule.ActiveCredentialReceipt
module F = Atlas.KeySchedule.ActiveFirstReport
module CR = Atlas.KeySchedule.ActiveCollisionReport
module Sig = Atlas.KeySchedule.ActiveSignatureCharge
module CV = TLS13.Wire.Generated.CertificateVerify
module CJ = Atlas.KeySchedule.ActiveClientJournal

let changes (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c)
  (i:N.sid) (cell:N.cell s) (#av #cap:nat) (q:N.quantum s cell.side av cap) (st next:U.state n c) =
  J.delta prov i cell q st next /\ (forall (j:P.index c). (st j).bad ==> (next j).bad)

unfold let local (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s) (mark:C.update s n c) =
  forall i (cell:N.cell s) first hist bytes cap (fuel:pos) (st:U.state n c).
    D.supported (k.drive cell.side cell.local hist bytes cap fuel)
      (fun q -> changes prov i cell q st (mark i cell first q st))

let branch (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (k:N.kernel s)
  (mark:C.update s n c{local prov k mark}) (i:N.sid) (cell:N.cell s) (first:bool)
  (hist:N.rng_history) (bytes:B.bytes) (cap:nat) (fuel:pos) (st:U.state n c)
  (q:N.quantum s cell.side (B.length bytes) cap{Cut.branch (k.drive cell.side cell.local hist bytes cap fuel) q})
  : Lemma (changes prov i cell q st (mark i cell first q st)) =
  eliminate forall id (x:N.cell s) f ds data budget (count:pos) (u:U.state n c).
    D.supported (k.drive x.side x.local ds data budget count)
      (fun q -> changes prov id x q u (mark id x f q u))
    with i cell first hist bytes cap fuel st;
  Cut.on_branch (k.drive cell.side cell.local hist bytes cap fuel) q
    (fun q -> changes prov i cell q st (mark i cell first q st))

private let rec point (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov)) (pt:N.point)
  : Lemma (match Mon.slot (L.map (S.publish prov) bs) pt with
    | None -> True | Some j -> (prov.cred j).verification_point == pt) (decreases bs) =
  match bs with | [] -> () | x::tl -> if (prov.cred x.slot).verification_point <> pt then point prov tl pt

let rec prefix (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (b:Alias.binding prov{L.memP b bs}) (k:N.kernel s) (mark:C.update s n c{local prov k mark})
  (ts:list (Cut.tick s){Cut.valid k ts}) : Lemma
  (let p = (prov.cred b.slot).verification_point in let names = L.map (S.publish prov) bs in
   let st = Audit.audit names mark ts in R.fits n (Cut.ledger ts) /\
   (st b.slot).seen == R.seen n p (Cut.ledger ts) [] /\ (st b.slot).exposed == L.mem p (Cut.leaks ts))
  (decreases ts) =
  match ts with | [] -> () | h::prior ->
    prefix prov bs b k mark prior;
    let names = L.map (S.publish prov) bs in let st = Audit.audit names mark prior in
    let pt = (prov.cred b.slot).verification_point in
    match h with
    | Cut.Quiet None -> ()
    | Cut.Quiet (Some p) -> if p = pt then Mon.routed prov bs b else point prov bs p
    | Cut.Ran i cell bytes cap fuel q ->
      branch prov k mark i cell (None? (Cut.first i prior)) (Cut.rng prior) bytes cap fuel st q;
      let xs = J.batch i cell q in
      J.fits_append n (Cut.ledger prior) xs;
      Hist.append n pt (Cut.ledger prior) xs [];
      match cell.side,cell.intended with | N.Server,Some _ -> () | _,_ -> ()

let later (#s:Type0) (#n:nat) (#c:pos) (prov:U.provisioning c) (names:list (S.published c))
  (k:N.kernel s) (mark:C.update s n c{local prov k mark}) (h:Cut.tick s) (ts:list (Cut.tick s){Cut.valid k (h::ts)})
  (j:P.index c) : Lemma ((Audit.audit names mark ts j).bad ==> (Audit.audit names mark (h::ts) j).bad) =
  match h with
  | Cut.Quiet None -> ()
  | Cut.Quiet (Some p) -> (match Mon.slot names p with | None | Some _ -> ())
  | Cut.Ran i cell bytes cap fuel q ->
    branch prov k mark i cell (None? (Cut.first i ts)) (Cut.rng ts) bytes cap fuel (Audit.audit names mark ts) q

let raw (#s:Type0) (#c:pos) (signed:Mon.signing_update s c) : C.update s Bounds.limit c =
  fun i cell _ #av #cap q st -> signed i cell q st

noeq type monitor (s:Type0) (c:pos) (prov:U.provisioning c) = {
  project:s -> CS.connection_state;
  reader:r:Reader.reader{Reader.faithful r};
  input:f:A.cv_input Bounds.limit{forall t. f t == A.input_spec t};
  verify:V.verifier;
  signed:Mon.signing_update s c
}

let marked (#s:Type0) (#c:pos) (#prov:U.provisioning c) (bs:list (Alias.binding prov)) (m:monitor s c prov)
  : C.update s Bounds.limit c =
  Mon.marked (L.map (S.publish prov) bs) m.project m.reader prov m.input m.verify m.signed

let monitored (#s:Type0) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov)) (k:N.kernel s)
  (m:monitor s c prov{local prov k (raw m.signed)}) : Lemma (local prov k (marked bs m)) =
  introduce forall i (cell:N.cell s) first hist bytes cap (fuel:pos) (st:U.state Bounds.limit c).
    D.supported (k.drive cell.side cell.local hist bytes cap fuel)
      (fun q -> changes prov i cell q st (marked bs m i cell first q st))
  with (
    let d = k.drive cell.side cell.local hist bytes cap fuel in Cut.branches d;
    let one (q:N.quantum s cell.side (B.length bytes) cap) : Lemma (Cut.branch d q ==>
      changes prov i cell q st (marked bs m i cell first q st)) =
      if Cut.branch d q then (
        branch prov k (raw m.signed) i cell first hist bytes cap fuel st q;
        match Mon.observe (L.map (S.publish prov) bs) m.project m.reader cell first q with
        | None | Some (_,_) -> ()) in
    FStar.Classical.forall_intro one;
    D.supported_mono d (Cut.branch d) (fun q -> changes prov i cell q st (marked bs m i cell first q st)))

let rec charge (#s:Type0) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (b:Alias.binding prov{L.memP b bs}) (k:N.kernel s) (m:monitor s c prov{local prov k (raw m.signed)})
  (h:CR.hash) (ts:list (Cut.tick s){Cut.valid k ts}) (id:N.sid) (r:Cut.cut s{Cut.first id ts == Some r})
  (t:B.bytes) (cv:CV.certificateVerify)
  : Lemma (requires (let view = X.cut m.project r in let p = (prov.cred b.slot).verification_point in
    F.at_cut h view == F.Signature p t cv /\ r.intended == Some p /\ Cut.fresh r /\ CJ.exact view.after /\
    Atlas.KeySchedule.ActiveClient.binds_name view.after.cs_model.model_config b.leaf /\
    V.realizes (B.length b.leaf) 130 A.signature_limit m.verify /\
    V.realizes (B.length (U.public prov b.slot)) 130 A.signature_limit m.verify))
    (ensures (Audit.audit (L.map (S.publish prov) bs) (marked bs m) ts b.slot).bad)
    (decreases ts) =
  monitored prov bs k m;
  let names = L.map (S.publish prov) bs in
  let mark : u:C.update s Bounds.limit c{local prov k u} = marked bs m in
  match ts with | [] -> false_elim () | tick::prior ->
    (match tick with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ());
    match Cut.first id prior with
    | Some old -> charge prov bs b k m h prior id old t cv; later prov names k mark tick prior b.slot
    | None ->
      (match tick with
       | Cut.Quiet _ -> false_elim ()
       | Cut.Ran i cell bytes cap fuel q ->
         (match cell.side with | N.Server -> false_elim () | N.Client ->
           let st = Audit.audit names mark prior in
           prefix prov bs b k mark prior;
           (match Cut.accepts q.milestones with | None -> false_elim () | Some (_,_) -> ());
           assert (i == id /\ r.prior == prior /\ r.after == q.local' /\ cell.intended == r.intended);
           X.logs m.project prior;
           branch prov k (raw m.signed) i cell true (Cut.rng prior) bytes cap fuel st q;
           Sig.charge prov bs b m.project m.reader cell q (X.cut m.project r) h t cv m.input m.verify
             (m.signed i cell q st)))
