module Atlas.KeySchedule.ActiveSignatureCharge

module Rep = Atlas.KeySchedule.ActiveFirstReport
module Mon = Atlas.KeySchedule.ActiveOnlineReport
module CR = Atlas.KeySchedule.ActiveCollisionReport
module Cut = Atlas.KeySchedule.ActiveCut
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module J = Atlas.KeySchedule.ActiveClientJournal
module CP = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module CV = TLS13.Wire.Generated.CertificateVerify
module B = TLS13.Bytes
module L = FStar.List.Tot
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module A = Atlas.KeySchedule.ActivePrefix
module R = Atlas.KeySchedule.ActiveCredentialReceipt
module V = Atlas.KeySchedule.ClientSignature
module Native = Atlas.KeySchedule.ActiveNativeReport
module I = Atlas.KeySchedule.ActiveCredentialProgram
module P = Atlas.KeySchedule.ActiveCredentialProjection
module O = SSProve.Oracle
module D = SSProve.Distribution
module Call = Atlas.KeySchedule.ActiveSigningCall

private let signature (h:CR.hash) (r:Cut.cut CS.connection_state) (p:N.point) (t:B.bytes) (cv:CV.certificateVerify)
  : Lemma (requires Rep.at_cut h r == Rep.Signature p t cv)
    (ensures r.intended == Some p /\ Auth.unseen (Cut.ledger r.prior) p t /\
      (match J.journal r.after with
       | Some (_,Some (_,m)) -> CP.transcript_checkpoint_bytes Id.TH_before_CV m.model_handshake == Some t /\
         m.model_handshake.hs_certificate_verify == Some cv
       | _ -> False)) =
  match r.intended,J.journal r.after with
  | Some point,Some (_,Some (_,m)) ->
    let hs = m.CS.model_handshake in
    (match CP.transcript_checkpoint_bytes Id.TH_before_CV hs,hs.hs_certificate_verify with
     | Some msg,Some _ ->
       (match CR.report h r.prior msg (CP.transcript_checkpoint_bytes Id.TH_before_SF hs) with
        | None -> (match Auth.lookup (Cut.ledger r.prior) point msg with | None -> () | Some _ -> false_elim ())
        | Some _ -> false_elim ())
     | _ -> false_elim ())
  | _ -> false_elim ()

let charge (#s:Type0) (#c:pos) (#n #cap:nat) (prov:U.provisioning c)
  (bs:list (Alias.binding prov)) (b:Alias.binding prov{L.memP b bs})
  (project:s -> CS.connection_state) (reader:R.reader{R.faithful reader})
  (cell:N.cell s{cell.side == N.Client /\ cell.intended == Some (prov.cred b.slot).verification_point})
  (q:N.quantum s N.Client n cap{Some? (Cut.accepts q.milestones)})
  (r:Cut.cut CS.connection_state{r.after == project q.local' /\ r.intended == cell.intended /\ Cut.fresh r})
  (h:CR.hash) (t:B.bytes) (cv:CV.certificateVerify)
  (input:A.cv_input Bounds.limit{forall tr. input tr == A.input_spec tr})
  (v:V.verifier{V.realizes (B.length b.leaf) 130 A.signature_limit v /\
    V.realizes (B.length (U.public prov b.slot)) 130 A.signature_limit v})
  (st:U.state Bounds.limit c)
  : Lemma (requires (let p = (prov.cred b.slot).verification_point in
      let prior = Cut.ledger r.prior in Rep.at_cut h r == Rep.Signature p t cv /\
      Native.fits Bounds.limit prior /\ J.exact r.after /\
      Atlas.KeySchedule.ActiveClient.binds_name r.after.cs_model.model_config b.leaf /\
      (st b.slot).seen == Native.seen Bounds.limit p prior [] /\
      (st b.slot).exposed == L.mem p (Cut.leaks r.prior)))
    (ensures (let o = Mon.observe (L.map (S.publish prov) bs) project reader cell true q in
      (Mon.apply_report prov input v st o b.slot).bad)) =
  let p = (prov.cred b.slot).verification_point in
  signature h r p t cv;
  let Some (_,Some (idx,m)) = J.journal r.after in
  Bounds.client r.after idx m;
  Bounds.checkpoint m.model_handshake Id.TH_before_CV;
  R.accepted reader r.after idx m t cv;
  Mon.first_report prov bs b project reader cell q idx m input v (Cut.ledger r.prior) st;
  Mon.routed prov bs b

let flagged (#n:nat) (#c:pos) (i:P.index c) (u:U.state n c) : prop = (u i).bad

private let continue_attempt (#n:nat) (#c:pos) (prov:U.provisioning c) (input:A.cv_input n)
  (v:V.verifier) (j:P.index c) (t:A.transcript n) (k:Call.reply -> I.program n c)
  (next:U.state n c) nonce = I.play prov input v (k (Call.observed (prov.signer j) (input t) nonce)) next

private let attempt (#n:nat) (#c:pos) (prov:U.provisioning c) (input:A.cv_input n)
  (v:V.verifier) (j:P.index c) (t:A.transcript n) (w:D.weight) (k:Call.reply -> I.program n c)
  (st:U.state n c) : Lemma (
    I.play prov input v (O.Call (I.Attempt j t w) k) st ==
    D.bind (I.signing_draw A.signing_nonces w) (continue_attempt prov input v j t k
      (U.put st j {(st j) with seen=t::(st j).seen}))) =
  _ by (FStar.Tactics.norm [delta_only [`%I.play; `%continue_attempt]; iota; zeta]; FStar.Tactics.smt ())

let rec persists (#n:nat) (#c:pos) (prov:U.provisioning c) (input:A.cv_input n) (v:V.verifier)
  (i:P.index c) (program:I.program n c) (st:U.state n c{(st i).bad})
  : Lemma (D.supported (I.play prov input v program st) (flagged #n i))
    (decreases program) =
  match program with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> persists prov input v i l st; persists prov input v i r st
  | O.Call (I.Accept j cert) k ->
    persists prov input v i (k ()) (U.report_state input (U.public prov) v st j cert)
  | O.Call (I.Leak j) k ->
    persists prov input v i (k (U.key prov j)) (U.put st j {(st j) with exposed=true})
  | O.Call (I.Attempt j t w) k ->
    let next = U.put st j {(st j) with seen=t::(st j).seen} in
    let reply nonce = Call.observed (prov.signer j) (input t) nonce in
    let cont = continue_attempt prov input v j t k next in
    let d = I.signing_draw A.signing_nonces w in
    let bad = flagged #n i in
    let one nonce : Lemma (D.supported (cont nonce) bad) =
      persists prov input v i (k (reply nonce)) next in
    FStar.Classical.forall_intro one;
    D.supported_all d (fun nonce -> D.supported (cont nonce) bad);
    D.supported_bind d cont bad;
    attempt prov input v j t w k st
