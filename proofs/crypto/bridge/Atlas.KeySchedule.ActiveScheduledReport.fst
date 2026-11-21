module Atlas.KeySchedule.ActiveScheduledReport

module Cut = Atlas.KeySchedule.ActiveCut
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module U = Atlas.KeySchedule.ActiveCredentialUnion
module P = Atlas.KeySchedule.ActiveCredentialProjection
module Aliases = Atlas.KeySchedule.ActiveAliases
module R = Atlas.KeySchedule.ActiveNativeReport
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module Milestone = Atlas.KeySchedule.ActiveClientMilestone
module A = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module H = TLS13.Impl.Client.HandshakeTrace
module L = FStar.List.Tot

let accepted (st:CS.connection_state) : prop =
  J.exact st /\ (exists index m. J.journal st == Some (st.cs_model,Some (index,m)))

let native (s:H.step{J.exact s.before /\ J.exact s.after}) : Lemma (
  Some? (Cut.accepts (Q.new_milestones s)) ==> accepted s.after) =
  match J.journal s.before,J.journal s.after with
  | Some (_,None),Some (_,Some _) -> ()
  | _,_ -> ()

let client_reads (k:N.kernel CS.connection_state) : prop =
  forall st history input cap fuel.
    D.supported (k.drive N.Client st history input cap fuel)
      (fun q -> Some? (Cut.accepts q.milestones) ==> accepted q.local')

private let rec past_valid (#s:Type0) (k:N.kernel s) (future ts:list (Cut.tick s))
  : Lemma (requires Cut.valid k (L.append future ts)) (ensures Cut.valid k ts) (decreases future) =
  match future with | [] -> () | h::tl -> (match h with
    | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> past_valid k tl ts)

let first_native (k:N.kernel CS.connection_state{client_reads k})
  (ts:list (Cut.tick CS.connection_state){Cut.valid k ts}) (i:N.sid) (r:Cut.cut CS.connection_state)
  : Lemma (requires Cut.first i ts == Some r)
    (ensures accepted r.after /\ Cut.valid k r.prior /\ Cut.first i r.prior == None) =
  Cut.original i ts r;
  eliminate exists future h. ts == L.append future (h::r.prior) /\
    Cut.first i r.prior == None /\ Cut.here i h r.prior == Some r
  with (
    past_valid k future (h::r.prior);
    match h with
    | Cut.Ran j c input cap fuel q -> (match c.side with
      | N.Client ->
        let history = Cut.rng r.prior in
        let law = k.drive N.Client c.local history input cap fuel in
        eliminate forall st ds bytes cap fuel.
          D.supported (k.drive N.Client st ds bytes cap fuel)
            (fun v -> Some? (Cut.accepts v.milestones) ==> accepted v.local')
          with c.local history input cap fuel;
        Cut.on_branch law q (fun v -> Some? (Cut.accepts v.milestones) ==> accepted v.local');
        (match Cut.accepts q.milestones with | None -> false_elim () | Some _ -> ())
      | N.Server -> false_elim ())
    | Cut.Quiet _ -> false_elim ())

let slots (#count:pos) (s:U.provisioning count) (n:nat) (ts:list (Cut.tick CS.connection_state){R.fits n (Cut.ledger ts)})
  (previous_bad:P.index count -> bool) : U.state n count =
  fun j -> let p = (s.cred j).verification_point in
    {U.seen=R.seen n p (Cut.ledger ts) []; exposed=L.mem p (Cut.leaks ts); bad=previous_bad j}

let report (#count:pos) (s:U.provisioning count) (binding:Aliases.binding s) (n:nat)
  (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{V.realizes (B.length binding.leaf) 130 A.signature_limit v /\
    V.realizes (B.length (U.public s binding.slot)) 130 A.signature_limit v})
  (k:N.kernel CS.connection_state{client_reads k}) (ts:list (Cut.tick CS.connection_state){Cut.valid k ts})
  (i:N.sid) (r:Cut.cut CS.connection_state{Cut.first i ts == Some r /\ R.fits n (Cut.ledger r.prior)})
  (previous_bad:P.index count -> bool)
  : Ghost (A.candidate n)
    (requires r.intended == Some (s.cred binding.slot).verification_point /\
      Atlas.KeySchedule.ActiveClient.binds_name r.after.cs_model.model_config binding.leaf /\
      (forall index m. J.journal r.after == Some (r.after.cs_model,Some (index,m)) ==>
        B.length m.CS.model_handshake.CS.hs_transcript <= n))
    (ensures fun candidate ->
      A.valid input (U.public s binding.slot) v candidate /\
      (exists index m cv. J.journal r.after == Some (r.after.cs_model,Some (index,m)) /\
        TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes
          TLS13.Spec.StateMachine.KeyIdentifiers.TH_before_CV m.CS.model_handshake == Some (fst candidate) /\
        m.CS.model_handshake.CS.hs_certificate_verify == Some cv /\
        TLS13.Wire.Semantics.certificateVerify_signature_bytes cv == snd candidate) /\
      (let st = slots s n r.prior previous_bad in
       let next = U.report_state input (U.public s) v st binding.slot candidate in
       (forall (j:P.index count). j <> binding.slot ==> next j == st j) /\
       ((next binding.slot).bad <==> previous_bad binding.slot \/
         (Cut.fresh r /\ ~(exists sid out. L.memP (sid,(s.cred binding.slot).verification_point,
           ({N.transcript=fst candidate;result=out} <: N.signing_attempt)) (Cut.ledger r.prior)))))) =
  first_native k ts i r;
  let index,m = FStar.IndefiniteDescription.indefinite_description_ghost (nat & CS.connection_model)
    (fun (idx,m) -> J.journal r.after == Some (r.after.cs_model,Some (idx,m))) in
  Aliases.accepted s binding n input v r.after index m (Cut.ledger r.prior) (slots s n r.prior previous_bad)
