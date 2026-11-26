module Atlas.KeySchedule.ActiveSignatureGame

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Cut = Atlas.KeySchedule.ActiveCut
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module C = Atlas.KeySchedule.ActiveCredentialCoupling
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Audit = Atlas.KeySchedule.ActiveAuditReplay
module AC = Atlas.KeySchedule.ActiveAuditCut
module Mon = Atlas.KeySchedule.ActiveOnlineReport
module F = Atlas.KeySchedule.ActiveFirstReport
module CR = Atlas.KeySchedule.ActiveCollisionReport
module Collision = Atlas.KeySchedule.ActiveCollisionGame
module P = Atlas.KeySchedule.ActiveCredentialProjection
module I = Atlas.KeySchedule.ActiveCredentialProgram
module Guess = Atlas.KeySchedule.ActiveCutGuess
module Source = Atlas.KeySchedule.ActiveSigningSource
module CP = Atlas.KeySchedule.ActiveClientProvisioning
module Client = Atlas.KeySchedule.ActiveClientSession
module Server = Atlas.KeySchedule.ActiveServerProvisioning
module X = Atlas.KeySchedule.ActiveTraceProjection
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module L = FStar.List.Tot
module D = SSProve.Distribution
module V = Atlas.KeySchedule.ClientSignature
module A = Atlas.KeySchedule.ActivePrefix

private let rec any (#n:nat) (#c:pos) (u:U.state n c) (j:P.index c{(u j).bad})
  (count:nat{j < count /\ count <= c}) : Lemma (U.any count u) (decreases count) =
  if j < count-1 then any u j (count-1)

let verifiers (#s:Type0) (#c:pos) (#prov:U.provisioning c) (bs:list (Alias.binding prov)) (m:AC.monitor s c prov) =
  (forall (j:P.index c). V.realizes (B.length (U.public prov j)) 130 A.signature_limit m.verify) /\
  (forall (b:Alias.binding prov). L.memP b bs ==> V.realizes (B.length b.leaf) 130 A.signature_limit m.verify)

private let larger (x y:nat) = if x < y then y else x

private let rec slot_limit (#c:pos) (leaf:P.index c -> B.bytes) (n:nat{n <= c})
  : Tot (k:nat{forall (i:P.index c). i < n ==> B.length (leaf i) <= k}) (decreases n) =
  if n = 0 then 0 else larger (B.length (leaf (n-1))) (slot_limit leaf (n-1))

private let rec alias_limit (#c:pos) (#prov:U.provisioning c) (bs:list (Alias.binding prov))
  : Tot (k:nat{forall (b:Alias.binding prov). L.memP b bs ==> B.length b.leaf <= k}) (decreases bs) =
  match bs with | [] -> 0 | b::tl -> larger (B.length b.leaf) (alias_limit tl)

let verifier_limit (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov)) =
  larger (slot_limit (U.public prov) c) (alias_limit bs)

let bounded_verifiers (#s:Type0) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (k:nat{verifier_limit prov bs <= k}) (m:AC.monitor s c prov{V.realizes k 130 A.signature_limit m.verify})
  : Lemma (verifiers bs m) =
  let restrict (n:nat{n <= k}) : Lemma (V.realizes n 130 A.signature_limit m.verify) = () in
  FStar.Classical.forall_intro (fun (i:P.index c) -> restrict (B.length (U.public prov i)));
  let one (b:Alias.binding prov) : Lemma (L.memP b bs ==> V.realizes (B.length b.leaf) 130 A.signature_limit m.verify) =
    if L.memP b bs then restrict (B.length b.leaf) in
  FStar.Classical.forall_intro one

private let prepared (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash) (v:N.kernel CS.connection_state)
  (k:N.kernel s) (x:T.state s) =
  let ts = X.trace p x.past in Cut.valid k x.past /\ F.faithful p h x /\
  X.steps Client.contract ts /\ Chain.chain ts /\ Start.firsts v ts

let pointwise (#s:Type0) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (k:N.kernel s{k.credentials == Alias.directory bs})
  (m:AC.monitor s c prov{AC.local prov k (AC.raw m.signed) /\ verifiers bs m})
  (v:N.kernel CS.connection_state{CP.trust v /\ X.setup m.project k v}) (h:CR.hash)
  (x:T.state s{prepared m.project h v k x})
  : Lemma (F.Signature? (F.report m.project h x) ==>
    Audit.reported (L.map (S.publish prov) bs) (AC.marked bs m) x) =
  match Guess.first_bad x.past with | None -> () | Some (_,id) ->
    match Cut.first id x.past with | None -> () | Some r ->
      let view = X.cut m.project r in let ts = X.trace m.project x.past in
      match F.at_cut h view with
      | F.Signature p t cv ->
        X.first m.project id x.past;
        CP.trace_steps v ts;
        assert (CP.receipt v ts id);
        assert (r.intended == Some p /\ Cut.fresh r /\ Atlas.KeySchedule.ActiveClientJournal.exact view.after);
        assert (CP.origin v p view.after.cs_model.model_config);
        eliminate exists name cred. N.lookup name v.credentials == Some cred /\ cred.N.verification_point == p /\
            (v.init_client name).cs_model.model_config == view.after.cs_model.model_config with (
          let b = Alias.registered prov bs name cred in
          eliminate forall nm cr. N.lookup nm v.credentials == Some cr ==>
            Atlas.KeySchedule.ActiveClient.binds_name (v.init_client nm).cs_model.model_config cr.N.identity
            with name cred;
          AC.charge prov bs b k m h x.past id r t cv;
          any (Audit.audit (L.map (S.publish prov) bs) (AC.marked bs m) x.past) b.slot c)
      | _ -> ()

private let rec probability (#s:Type0) (p:s -> CS.connection_state) (h:CR.hash)
  (flag:T.state s -> bool) (d:D.dist (T.state s))
  : Lemma (requires D.supported d (fun x -> F.Signature? (F.report p h x) ==> flag x))
    (ensures D.probability (F.observe (F.report p h) d) F.Signature? <=. D.probability d flag)
    (decreases d) =
  match d with
  | D.Abort -> ()
  | D.Return x -> if F.Signature? (F.report p h x) then () else (match flag x with | true | false -> ())
  | D.Choice l r -> probability p h flag l; probability p h flag r
  | D.Weighted w l r -> probability p h flag l; probability p h flag r;
    let weighted (a b x y:real) : Lemma (requires a <=. x /\ b <=. y)
      (ensures (let f = D.weight_value w in f *. a +. (1.0R -. f) *. b <=. f *. x +. (1.0R -. f) *. y)) = () in
    weighted (D.probability (F.observe (F.report p h) l) F.Signature?)
      (D.probability (F.observe (F.report p h) r) F.Signature?) (D.probability l flag) (D.probability r flag)

let profile (v:N.kernel CS.connection_state) =
  CP.trust v /\ Server.initializes v /\ Source.initializes v /\
  (forall name. Atlas.KeySchedule.ActiveNativeOffer.invariant (v.init_client name))

module Live = Atlas.KeySchedule.ActiveLiveBinding

let from_reports (#s:Type0) (#c:pos) (guard:Live.binding s) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (k:N.kernel s{k.credentials == Alias.directory bs /\ Live.preserved guard k}) (b:N.limits)
  (init:S.initializers s{S.initializes k init /\ Live.initialized guard (L.map (S.publish prov) bs) init})
  (m:AC.monitor s c prov{AC.local prov k (AC.raw m.signed) /\ verifiers bs m})
  (v:N.kernel CS.connection_state{CP.trust v /\ X.setup m.project k v})
  (run:Mon.drive s c{Mon.raw_law guard prov k m.input m.verify m.signed run}) (h:CR.hash{CR.realizes h}) (a:N.strategy)
  : Lemma (requires (let d = T.experiment b k a in D.supported d (F.faithful m.project h) /\
      D.supported d (fun x -> let ts = X.trace m.project x.T.past in X.steps Client.contract ts /\ Chain.chain ts /\ Start.firsts v ts)))
    (ensures (let names = L.map (S.publish prov) bs in let d = T.experiment b k a in
      let drive = Mon.monitor names m.project m.reader run in
      let program = S.online b names init drive a b.actions (N.initial b) in
      let cost = U.sum (U.primitive_cost (U.oracle prov) (U.key prov) m.input (U.public prov) m.verify (I.compile program)) c in
      D.probability (F.observe (F.report m.project h) d) F.Signature? <=. cost)) =
  let names = L.map (S.publish prov) bs in let d = T.experiment b k a in
  let p = m.project in let flag = Audit.reported names (AC.marked bs m) in
  let clients (x:T.state s) = let ts = X.trace p x.past in X.steps Client.contract ts /\ Chain.chain ts /\ Start.firsts v ts in
  D.supported_mono d (fun x -> let ts = X.trace m.project x.T.past in X.steps Client.contract ts /\ Chain.chain ts /\ Start.firsts v ts) clients;
  D.supported_conj d (fun x -> Cut.valid k x.past) (F.faithful p h);
  D.supported_conj d (fun x -> Cut.valid k x.past /\ F.faithful p h x) clients;
  let one (x:T.state s) : Lemma (prepared p h v k x ==> (F.Signature? (F.report p h x) ==> flag x)) =
    if prepared p h v k x then pointwise prov bs k m v h x in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun x -> (Cut.valid k x.past /\ F.faithful p h x) /\ clients x)
    (fun x -> F.Signature? (F.report p h x) ==> flag x);
  probability p h flag d;
  Mon.composed guard names m.project m.reader prov k m.input m.verify m.signed run;
  assert (AC.marked bs m == Mon.marked names m.project m.reader prov m.input m.verify m.signed);
  Audit.security guard prov bs k b init m.input m.verify (Mon.marked names m.project m.reader prov m.input m.verify m.signed)
    (Mon.monitor names m.project m.reader run) a;
  D.expect_ext d (D.indicator flag) (D.indicator (Audit.reported (L.map (S.publish prov) bs)
    (Mon.marked names m.project m.reader prov m.input m.verify m.signed)))

let security (#s:Type0) (#c:pos) (guard:Live.binding s) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (k:N.kernel s{k.credentials == Alias.directory bs /\ Live.preserved guard k}) (b:N.limits)
  (init:S.initializers s{S.initializes k init /\ Live.initialized guard (L.map (S.publish prov) bs) init})
  (m:AC.monitor s c prov{AC.local prov k (AC.raw m.signed) /\ verifiers bs m})
  (v:N.kernel CS.connection_state{profile v /\ X.setup m.project k v /\
    X.implements k m.project Client.contract /\ X.implements k m.project (Source.contract v)})
  (run:Mon.drive s c{Mon.raw_law guard prov k m.input m.verify m.signed run}) (h:CR.hash{CR.realizes h}) (a:N.strategy)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid)
    (ensures (let names = L.map (S.publish prov) bs in let d = T.experiment b k a in
      let drive = Mon.monitor names m.project m.reader run in
      let program = S.online b names init drive a b.actions (N.initial b) in
      let cost = U.sum (U.primitive_cost (U.oracle prov) (U.key prov) m.input (U.public prov) m.verify (I.compile program)) c in
      D.probability (F.observe (F.report m.project h) d) F.Signature? <=. cost /\
      N.auth_probability b k a <=. cost +. D.probability (Collision.game m.project h d) (Collision.valid h) +.
        D.probability (F.observe (F.report m.project h) d) F.Finished?)) =
  F.authentication m.project h b v k a;
  X.provisioned m.project Client.contract b k v a;
  from_reports guard prov bs k b init m v run h a;
  Collision.security m.project h b v k a
