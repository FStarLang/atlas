module Atlas.KeySchedule.ActiveCollisionGame

open FStar.Real
module B = TLS13.Bytes
module N = Atlas.KeySchedule.ActiveHandshake
module D = SSProve.Distribution
module T = Atlas.KeySchedule.ActiveChronology
module R = Atlas.KeySchedule.ActiveRichAuthentication
module P = Atlas.KeySchedule.ActiveTraceProjection
module F = Atlas.KeySchedule.ActiveFirstReport
module CR = Atlas.KeySchedule.ActiveCollisionReport
module C = Atlas.KeySchedule.ActiveCut
module G = Atlas.KeySchedule.ActiveCutGuess
module E = Atlas.KeySchedule.ActiveAuthFailure
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module Prefix = Atlas.KeySchedule.ActiveReceiptPrefix
module J = Atlas.KeySchedule.ActiveClientJournal
module CP = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module CS = TLS13.Spec.StateMachine
module S = Atlas.KeySchedule.ActiveSigningSource
module H = TLS13.Crypto.Spec

type pair = CR.input & CR.input
let valid (h:CR.hash) (v:option pair) =
  match v with | None -> false | Some (x,y) -> x <> y && h x = h y

// No journal replay in the adversary. The accepting client may have taken
// more steps in this drive, so try prefixes, not just the final transcript.
let rec search (h:CR.hash) (ts:list FC.tick) (wire:B.bytes) (n:nat{n <= B.length wire /\ n <= Bounds.limit})
  : Tot (v:option pair{Some? v ==> valid h v}) (decreases n) =
  match CR.probe h ts (B.take n wire) with
  | Some p -> Some p
  | None -> if n = 0 then None else search h ts wire (n-1)

private let rec finds (h:CR.hash) (ts:list FC.tick) (wire:B.bytes) (n:nat{n <= B.length wire /\ n <= Bounds.limit})
  (y:CR.input{Prefix.prefix y wire /\ B.length y <= n /\ Some? (CR.probe h ts y)})
  : Lemma (valid h (search h ts wire n)) (decreases n) =
  match CR.probe h ts (B.take n wire) with
  | Some _ -> ()
  | None -> if n = B.length y then (
      eliminate exists tail. wire == B.append y tail with (FStar.Seq.Properties.append_slices y tail;
        FStar.Seq.lemma_eq_elim y (B.take n wire); false_elim ()))
    else finds h ts wire (n-1) y

let at_cut (h:CR.hash) (r:C.cut CS.connection_state) =
  let wire = r.after.cs_model.model_handshake.hs_transcript in
  search h r.prior wire (min (B.length wire) Bounds.limit)

private let covers (h:CR.hash) (r:C.cut CS.connection_state) (i:nat) (m:CS.connection_model)
  (t:B.bytes) (cv:TLS13.Wire.Generated.CertificateVerify.certificateVerify)
  : Lemma (requires J.exact r.after /\ E.model_at r t cv i m /\ F.Collision? (F.at_cut h r))
    (ensures valid h (at_cut h r)) =
  let sf = CP.transcript_checkpoint_bytes Id.TH_before_SF m.model_handshake in
  match r.intended,CR.report h r.prior t sf with
  | Some _,Some (x,y) ->
    if y = t then Prefix.accepted r.after i m Id.TH_before_CV t
    else Prefix.accepted r.after i m Id.TH_before_SF y;
    CR.detects h r.prior x y;
    let wire = r.after.cs_model.model_handshake.hs_transcript in
    finds h r.prior wire (min (B.length wire) Bounds.limit) y
  | None,_ -> false_elim ()
  | Some p,None ->
    (match Atlas.KeySchedule.ActiveAuthBranches.lookup (C.ledger r.prior) p t with
     | None -> false_elim ()
     | Some _ -> match sf,m.model_handshake.hs_server_finished with | Some _,Some _ -> false_elim () | _,_ -> false_elim ())

let extract (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash) (st:T.state s) : option pair =
  match G.first_bad st.past with
  | None -> None
  | Some (_,i) -> match C.first i st.past with | None -> None | Some r -> at_cut h (P.cut p r)

let first (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash) (st:T.state s)
  : Lemma (requires R.first_failure p st /\ F.Collision? (F.report p h st))
    (ensures valid h (extract p h st)) =
  match G.first_bad st.past with
  | None -> false_elim ()
  | Some (_,i) -> match C.first i st.past with
    | None -> false_elim ()
    | Some r ->
      let cut = P.cut p r in
      eliminate exists (c:N.credential) xs t cv why. r.intended == Some (c.verification_point <: N.point) /\
        FC.exact (P.trace p r.prior) xs /\ E.evidence cut xs c t cv why with (
        eliminate exists j m. E.model_at cut t cv j m /\ E.explains cut xs c.verification_point m t why
          with (covers h cut j m t cv))

let game (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash) (d:D.dist (T.state s)) =
  D.map (extract p h) d

private let hit (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash) (st:T.state s) =
  valid h (extract p h st)

private let weighted (w:D.weight) (a b x y:real)
  : Lemma (requires a <=. x /\ b <=. y)
    (ensures (let k = D.weight_value w in k *. a +. (1.0R -. k) *. b <=. k *. x +. (1.0R -. k) *. y)) = ()

private let rec charge (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash) (d:D.dist (T.state s))
  : Lemma (requires D.supported d (R.first_failure p))
    (ensures D.probability (F.observe (F.report p h) d) F.Collision? <=.
      D.probability d (hit p h)) (decreases d) =
  match d with
  | D.Abort -> ()
  | D.Return st ->
    if F.Collision? (F.report p h st) then first p h st
    else (match extract p h st with | None | Some _ -> ())
  | D.Choice l r -> charge p h l; charge p h r
  | D.Weighted w l r ->
    charge p h l; charge p h r;
    weighted w (D.probability (F.observe (F.report p h) l) F.Collision?)
      (D.probability (F.observe (F.report p h) r) F.Collision?) (D.probability l (hit p h)) (D.probability r (hit p h))

let from_reports (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash) (d:D.dist (T.state s)) :
  Lemma (requires D.supported d (F.faithful p h))
    (ensures D.probability (F.observe (F.report p h) d) F.Collision? <=. D.probability (game p h d) (valid h)) =
  D.supported_mono d (F.faithful p h) (R.first_failure p);
  charge p h d;
  D.expect_map_as d (extract p h) (D.indicator (valid h)) (D.indicator (hit p h))

let security (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash{CR.realizes h}) (b:N.limits)
  (v:N.kernel CS.connection_state{S.initializes v /\ Atlas.KeySchedule.ActiveServerProvisioning.initializes v /\
    Atlas.KeySchedule.ActiveClientProvisioning.trust v /\ (forall name. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client name))})
  (k:N.kernel s{P.setup p k v /\ P.implements k p (S.contract v) /\ P.implements k p Atlas.KeySchedule.ActiveClientSession.contract})
  (a:N.strategy)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let d = T.experiment b k a in let reports = F.observe (F.report p h) d in
      N.auth_probability b k a <=. D.probability reports F.Signature? +.
        D.probability (game p h d) (valid h) +. D.probability reports F.Finished?)) =
  let d = T.experiment b k a in
  F.authentication p h b v k a; from_reports p h d

let sampled (#s #t:Type0) (p:s -> CS.connection_state) (h:CR.hash{CR.realizes h}) (b:N.limits)
  (setup:N.law (N.setup s){D.supported setup (F.ready p)}) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let d = D.bind setup (F.trace_at b coins f) in let reports = F.observe (F.report p h) d in
      D.probability (N.experiments b setup coins f N.Authentication) F.yes <=.
        D.probability reports F.Signature? +. D.probability (game p h d) (valid h) +. D.probability reports F.Finished?)) =
  F.sampled p h b setup coins f;
  let d = D.bind setup (F.trace_at b coins f) in
  from_reports p h d
