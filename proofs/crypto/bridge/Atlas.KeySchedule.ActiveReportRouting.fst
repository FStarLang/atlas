module Atlas.KeySchedule.ActiveReportRouting

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module SR = Atlas.KeySchedule.ActiveScheduledReport
module P = Atlas.KeySchedule.ActiveCredentialProjection
module U = Atlas.KeySchedule.ActiveCredentialUnion
module H = Atlas.KeySchedule.ActiveCredentialHistory
module A = Atlas.KeySchedule.ActivePrefix
module R = Atlas.KeySchedule.ActiveNativeReport
module Alias = Atlas.KeySchedule.ActiveAliases
module CJ = Atlas.KeySchedule.ActiveClientJournal
module Client = Atlas.KeySchedule.ActiveClient
module CS = TLS13.Spec.StateMachine
module V = Atlas.KeySchedule.ClientSignature
module B = TLS13.Bytes
module ID = FStar.IndefiniteDescription

unfold let tick = Cut.tick CS.connection_state
unfold let history (#c:pos) (s:U.provisioning c) (n:nat) =
  list (h:Cut.tick CS.connection_state & r:H.route n c{H.routed s h r})

let known (#c:pos) (s:U.provisioning c) (p:N.point) =
  exists (i:P.index c). (s.cred i).verification_point == p

private let slot (#c:pos) (s:U.provisioning c) (p:N.point{known s p})
  : GTot (i:P.index c{(s.cred i).verification_point == p}) =
  ID.indefinite_description_ghost (P.index c) (fun i -> (s.cred i).verification_point == p)

let target (h:tick) (prior:list tick) : option (N.sid & Cut.cut CS.connection_state) =
  match h with
  | Cut.Quiet _ -> None
  | Cut.Ran id _ _ _ _ _ ->
    if Some? (Cut.first id prior) then None else
    match Cut.here id h prior with
    | Some r -> if Some? r.intended then Some (id,r) else None
    | None -> None

let point (h:tick) : option N.point =
  match h with | Cut.Quiet p -> p | Cut.Ran _ cell _ _ _ _ -> cell.intended

let rec bounded (n:nat) (xs:list tick) : prop =
  match xs with | [] -> True | _::tl -> R.fits n (Cut.ledger xs) /\ bounded n tl

let rec local_facts (#c:pos) (s:U.provisioning c) (n:nat) (xs:list tick) : prop =
  match xs with | [] -> True | h::prior ->
    local_facts s n prior /\
    (match point h with | None -> True | Some p -> known s p) /\
    (match target h prior with
     | None -> True
     | Some (_,r) ->
       (exists (b:Alias.binding s). r.intended == Some (s.cred b.slot).verification_point /\
         Client.binds_name r.after.cs_model.model_config b.leaf) /\
       (forall index m. CJ.journal r.after == Some (r.after.cs_model,Some (index,m)) ==>
         B.length m.CS.model_handshake.CS.hs_transcript <= n))

module Start = Atlas.KeySchedule.ActiveSessionStart

let configured (#c:pos) (s:U.provisioning c) (k:N.kernel CS.connection_state) =
  forall p. Start.registered k p ==> known s p

let rec client_facts (#c:pos) (s:U.provisioning c) (n:nat) (xs:list tick) : prop =
  match xs with | [] -> True | h::prior ->
    client_facts s n prior /\
    (match target h prior with | None -> True | Some (_,r) ->
       (exists (b:Alias.binding s). r.intended == Some (s.cred b.slot).verification_point /\
         Client.binds_name r.after.cs_model.model_config b.leaf) /\
       (forall index m. CJ.journal r.after == Some (r.after.cs_model,Some (index,m)) ==>
         B.length m.CS.model_handshake.CS.hs_transcript <= n))

private let rec local_registered (#c:pos) (s:U.provisioning c) (n:nat) (k:N.kernel CS.connection_state)
  (xs:list tick) : Lemma (requires configured s k /\ Start.points k xs /\ client_facts s n xs)
    (ensures local_facts s n xs) (decreases xs) =
  match xs with
  | [] -> ()
  | h::prior -> (match h with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ());
    local_registered s n k prior;
    match point h with | None -> () | Some p ->
      (match h with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> assert (Start.registered k p))

let actual (n:nat) (r:Cut.cut CS.connection_state) (cert:A.candidate n) : prop =
  exists index m cv. CJ.journal r.after == Some (r.after.cs_model,Some (index,m)) /\
    TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes
      TLS13.Spec.StateMachine.KeyIdentifiers.TH_before_CV m.CS.model_handshake == Some (fst cert) /\
    m.CS.model_handshake.CS.hs_certificate_verify == Some cv /\
    TLS13.Wire.Semantics.certificateVerify_signature_bytes cv == snd cert

let rec complete (#c:pos) (s:U.provisioning c) (n:nat) (input:A.cv_input n) (v:V.verifier) (xs:history s n) : prop =
  match xs with | [] -> True | (| h,op |)::tl ->
    complete s n input v tl /\
    (match target h (H.ticks s tl),op with
     | Some (_,r),H.Reported i cert -> r.Cut.intended == Some (s.cred i).verification_point /\ actual n r cert /\
       A.valid input (U.public s i) v cert
     | None,H.Reported _ _ -> False
     | None,_ -> True
     | _,_ -> False)

private let cons (#c:pos) (s:U.provisioning c) (n:nat) (h:tick) (op:H.route n c{H.routed s h op})
  (tl:history s n) : x:history s n{x == (| h,op |)::tl /\ H.ticks #n #c s x == h::H.ticks #n #c s tl} =
  assert_norm (H.ticks #n #c s ((| h,op |)::tl) == h::H.ticks #n #c s tl);
  (| h,op |)::tl

let rec route (#c:pos) (s:U.provisioning c) (n:nat) (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{forall (b:Alias.binding s). V.realizes (B.length b.leaf) 130 A.signature_limit v /\
    V.realizes (B.length (U.public s b.slot)) 130 A.signature_limit v})
  (k:N.kernel CS.connection_state{SR.client_reads k}) (xs:list tick)
  : Ghost (history s n)
    (requires Cut.valid k xs /\ local_facts s n xs /\ bounded n xs)
    (ensures fun result -> H.ticks #n #c s result == xs /\ complete s n input v result)
    (decreases xs) =
  match xs with
  | [] -> assert_norm (H.ticks #n #c s [] == []); []
  | h::prior ->
    (match h with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ());
    let tl = route s n input v k prior in
    match h with
    | Cut.Quiet None -> cons s n h H.Idle tl
    | Cut.Quiet (Some p) -> cons s n h (H.Disclosed (slot s p)) tl
    | Cut.Ran id cell _ _ _ q ->
      match cell.side,cell.intended with
      | N.Server,Some p -> cons s n h (H.Signed (slot s p)) tl
      | N.Client,None -> cons s n h H.Idle tl
      | N.Client,Some p ->
        match target h prior with
        | None -> cons s n h H.Idle tl
        | Some (i,r) ->
          assert (i == id /\ Cut.first id prior == None /\ Cut.here id h prior == Some r);
          assert (Cut.first id xs == Some r /\ r.prior == prior /\ r.intended == Some p);
          let b = ID.indefinite_description_ghost (Alias.binding s) (fun b ->
            r.intended == Some (s.cred b.slot).verification_point /\ Client.binds_name r.after.cs_model.model_config b.leaf) in
          let cert = SR.report s b n input v k xs id r (fun _ -> false) in
          cons s n h (H.Reported b.slot cert) tl

module L = FStar.List.Tot

let queried (p:N.point) (t:B.bytes) (prior:list tick) : prop =
  exists sid out. L.memP (sid,p,({N.transcript=t;result=out} <: N.signing_attempt)) (Cut.ledger prior)

private let before (#c:pos) (s:U.provisioning c) (n:nat) (input:A.cv_input n) (v:V.verifier)
  (xs:history s n) (h:tick) (op:H.route n c{H.routed s h op})
  : Lemma (requires bounded n (h::H.ticks s xs))
    (ensures (
      let prior = H.ticks s xs in
      R.fits n (Cut.ledger prior) /\
      (match h,op with | Cut.Ran id _ _ _ _ q,H.Signed i -> R.fits n (N.tag_attempts id (s.cred i).verification_point q.attempts)
       | _,_ -> True))) =
  let prior = H.ticks s xs in
  (match prior with | [] | _::_ -> ());
  match h,op with
  | Cut.Ran id cell bytes cap fuel q,H.Signed i -> H.server s n prior i i id cell bytes cap fuel q (fun _ -> false)
  | _,_ -> ()

// A sampled authentication failure either raised a credential report, or
// some offending cut already had a signing attempt on its exact transcript.
// A different signature on a previously queried transcript is not forgery.
let rec split (#c:pos) (s:U.provisioning c) (n:nat) (input:A.cv_input n) (v:V.verifier)
  (xs:history s n) (sid:N.sid) (r:Cut.cut CS.connection_state)
  : Lemma (requires (
      let ts = H.ticks s xs in bounded n ts /\ R.fits n (Cut.ledger ts) /\
      complete s n input v xs /\ Cut.first sid ts == Some r /\ Cut.violation r))
    (ensures (
      let st = H.replay s input v xs in
      exists (i:P.index c) cert. r.intended == Some (s.cred i).verification_point /\
        actual n r cert /\ A.valid input (U.public s i) v cert /\
        ((st i).bad \/ queried (s.cred i).verification_point (fst cert) r.prior)))
    (decreases xs) =
  match xs with
  | [] -> false_elim ()
  | (| h,op |)::tl ->
    let prior = H.ticks s tl in
    before s n input v tl h op;
    let st = H.replay s input v tl in
    let next = H.update s input v st h op in
    assert (H.replay s input v xs == next);
    match Cut.first sid prior with
    | Some old ->
      split s n input v tl sid old;
      eliminate exists (i:P.index c) cert. old.intended == Some (s.cred i).verification_point /\
        actual n old cert /\ A.valid input (U.public s i) v cert /\
        ((st i).bad \/ queried (s.cred i).verification_point (fst cert) old.prior)
      with (
        (match h,op with
         | Cut.Ran id _ _ _ _ q,H.Signed j -> H.batch s st j i id q.attempts
         | _,H.Reported j _ -> if i = j then () else ()
         | _,H.Disclosed j -> if i = j then () else ()
         | _,_ -> ());
        introduce exists (j:P.index c) x. r.intended == Some (s.cred j).verification_point /\
          actual n r x /\ A.valid input (U.public s j) v x /\
          ((next j).bad \/ queried (s.cred j).verification_point (fst x) r.prior)
        with i cert and ())
    | None ->
      (match h with
       | Cut.Quiet _ -> false_elim ()
       | Cut.Ran id cell _ _ _ q ->
         assert (Cut.here sid h prior == Some r);
         (match cell.side with | N.Server -> false_elim () | N.Client ->
           match Cut.accepts q.milestones with | None -> false_elim () | Some _ ->
             assert (r.prior == prior /\ target h prior == Some (sid,r))));
      (match op with
       | H.Reported i cert ->
         let p = (s.cred i).verification_point in
         assert (st i == SR.slots s n prior (fun j -> (st j).bad) i);
         R.member n p (fst cert) (Cut.ledger prior) [];
         introduce exists (j:P.index c) x. r.intended == Some (s.cred j).verification_point /\
           actual n r x /\ A.valid input (U.public s j) v x /\
           ((next j).bad \/ queried (s.cred j).verification_point (fst x) r.prior)
         with i cert and ()
       | _ -> false_elim ())

module Chron = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution

let covers (#c:pos) (s:U.provisioning c) (n:nat) (input:A.cv_input n) (v:V.verifier)
  (ts:list tick) (xs:history s n) =
  H.ticks s xs == ts /\ complete s n input v xs /\ R.fits n (Cut.ledger (H.ticks s xs)) /\
  (let st = H.replay s input v xs in
   forall sid (r:Cut.cut CS.connection_state). Cut.first sid ts == Some r /\ Cut.violation r ==>
     (exists (i:P.index c) cert. r.intended == Some (s.cred i).verification_point /\ actual n r cert /\
       A.valid input (U.public s i) v cert /\ ((st i).bad \/ queried (s.cred i).verification_point (fst cert) r.prior)))

let explained (#c:pos) (s:U.provisioning c) (n:nat) (input:A.cv_input n) (v:V.verifier)
  (state:Chron.state CS.connection_state) =
  let ts = state.past in local_facts s n ts /\ bounded n ts ==> (exists xs. covers s n input v ts xs)

let sampled (#c:pos) (s:U.provisioning c) (n:nat) (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{forall (b:Alias.binding s). V.realizes (B.length b.leaf) 130 A.signature_limit v /\
    V.realizes (B.length (U.public s b.slot)) 130 A.signature_limit v})
  (k:N.kernel CS.connection_state{SR.client_reads k}) (limits:N.limits) (adversary:N.strategy)
  : Lemma (
    D.supported (Chron.experiment limits k adversary) (explained s n input v)) =
  let d = Chron.experiment limits k adversary in
  let property = explained s n input v in
  let one (state:Chron.state CS.connection_state) : Lemma (Cut.valid k state.past ==> property state) =
    let ts = state.past in
    if Cut.valid k ts /\ local_facts s n ts /\ bounded n ts then (
      let xs = route s n input v k ts in
      (match ts with | [] | _::_ -> ());
      let st = H.replay s input v xs in
      let each (sid:N.sid) (r:Cut.cut CS.connection_state) : Lemma (Cut.first sid ts == Some r /\ Cut.violation r ==>
        (exists (i:P.index c) cert. r.Cut.intended == Some (s.cred i).verification_point /\
         actual n r cert /\ A.valid input (U.public s i) v cert /\
         ((st i).bad \/ queried (s.cred i).verification_point (fst cert) r.prior))) =
        if Cut.first sid ts == Some r /\ Cut.violation r then split s n input v xs sid r in
      FStar.Classical.forall_intro_2 each;
      introduce exists ys. covers s n input v ts ys with xs and ()) in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun state -> Cut.valid k state.past) property

let sampled_directory (#c:pos) (s:U.provisioning c) (n:nat) (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{forall (b:Alias.binding s). V.realizes (B.length b.leaf) 130 A.signature_limit v /\
    V.realizes (B.length (U.public s b.slot)) 130 A.signature_limit v})
  (k:N.kernel CS.connection_state{SR.client_reads k /\ configured s k}) (limits:N.limits) (adversary:N.strategy)
  : Lemma (D.supported (Chron.experiment limits k adversary) (fun st ->
    client_facts s n st.past /\ bounded n st.past ==> (exists xs. covers s n input v st.past xs))) =
  let d = Chron.experiment limits k adversary in
  sampled s n input v k limits adversary;
  let ok (st:Chron.state CS.connection_state) = client_facts s n st.past /\ bounded n st.past ==>
    (exists xs. covers s n input v st.past xs) in
  let one (st:Chron.state CS.connection_state) : Lemma (
    Chron.invariant k st /\ explained s n input v st ==> ok st) =
    if Chron.invariant k st /\ client_facts s n st.past then (
      Start.directory k st.past; local_registered s n k st.past) in
  FStar.Classical.forall_intro one;
  D.supported_conj d (Chron.invariant k) (explained s n input v);
  D.supported_mono d (fun st -> Chron.invariant k st /\ explained s n input v st) ok
