module Atlas.KeySchedule.ActiveAddressBook

module HR = Atlas.KeySchedule.ActiveHelloReceipt
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Cut = Atlas.KeySchedule.ActiveCut
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module Frame = Atlas.KeySchedule.ActiveReceiptFrame
module CA = Atlas.KeySchedule.ActiveClientAddress
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module Client = Atlas.KeySchedule.ActiveClientSession
module S = Atlas.KeySchedule.ActiveSigningSource
module Src = Atlas.KeySchedule.ActiveAuthBranches
module SV = Atlas.KeySchedule.ActiveServerProvisioning
module H = TLS13.Impl.Server.HandshakeTrace
module CH = TLS13.Impl.Client.HandshakeTrace
module J = Atlas.KeySchedule.ActiveClientJournal
module Q = Atlas.KeySchedule.ActiveClientQuantum
module P = Atlas.KeySchedule.ActiveTraceProjection
module I = Atlas.KeySchedule.ActiveFinishedInstall

let init (k:N.kernel CS.connection_state) = S.initializes k /\
  (forall nm. CA.shape (k.init_client nm) /\ Frame.address (k.init_client nm) == None)

private let born (k:N.kernel CS.connection_state{init k}) (c:N.cell CS.connection_state{Start.initial k c})
  : Lemma (Frame.address c.local == None /\ (c.side == N.Client ==> CA.shape c.local)) =
  eliminate exists nm. Start.from k c nm with (
    match c.side,N.lookup nm k.credentials with
    | N.Client,None | N.Client,Some _ -> ()
    | N.Server,None -> false_elim ()
    | N.Server,Some cred ->
      assert (S.initializer k nm cred);
      eliminate exists (src:Src.source). src.cred == cred /\ k.init_server nm cred == CS.initial src.cfg with ())

private let registered (ts:list FC.tick) (i:N.sid) (r:N.role) (x:CS.connection_state) : GTot prop =
  match Frame.address x with | None -> True | Some h ->
    Some? (HR.replay ts h) /\ HR.contains ts {HR.handle=h;side=r;sid=i}

private let cell (ts:list FC.tick) (i:N.sid) : GTot prop =
  match Chain.last i ts with
  | Some (r,_,x,_) -> registered ts i r x /\ (r == N.Client ==> CA.shape x)
  | None -> True

private let push (t:FC.tick) (past:list FC.tick) (h:I.handle{Some? (HR.replay past h)})
  : Lemma (Some? (HR.replay (t::past) h)) = HR.persists [t] past h

private let client (x:CS.connection_state{CA.shape x}) (#n #cap:nat)
  (q:N.quantum CS.connection_state N.Client n cap{Client.action x q})
  : Lemma (CA.preserves x q.local') =
  if x <> q.local' then
    eliminate exists (s:CH.step). CH.valid s /\ J.exact s.before /\ J.exact s.after /\
      s.before == x /\ s.after == q.local' /\ Q.new_milestones s == q.milestones with (CA.step s)

let rec book (k:N.kernel CS.connection_state{init k}) (ts:list FC.tick) (i:N.sid)
  : Lemma (requires Start.firsts k ts /\ Chain.chain ts /\ P.steps Client.contract ts /\ SV.steps ts)
    (ensures cell ts i) (decreases ts) =
  match ts with | [] -> () | t::past ->
    (match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> book k past i);
    let unchanged (_:unit{Chain.last i ts == Chain.last i past}) : Lemma (cell ts i) =
      match Chain.last i past with | None -> () | Some (_,_,x,_) ->
        match Frame.address x with | None -> () | Some h -> push t past h in
    match t with
    | Cut.Quiet _ -> unchanged ()
    | Cut.Ran j c _ _ _ q -> if j <> i then unchanged () else (
      (match Chain.last i past with | None -> born k c | Some _ -> ());
      assert (registered past i c.side c.local);
      assert (Chain.last i ts == Some (c.side,c.intended,q.local',q.outcome = N.Running));
      (match c.side with
       | N.Client -> client c.local q
       | N.Server -> if FStar.IndefiniteDescription.strong_excluded_middle (Atlas.KeySchedule.ActiveSessionFlight.idle t) then () else
         eliminate exists (src:Src.source) (s:H.step). FC.native_step t src s /\
           (q.outcome == N.Running ==> s.after.cs_model.model_config == s.before.cs_model.model_config)
         with (Frame.server src.cred.identity src.cred.scalar s;
           assert (Some? (Frame.address c.local) ==> Frame.address q.local' == Frame.address c.local)));
      assert (c.side == N.Client ==> CA.shape q.local');
      assert (Some? (Frame.address c.local) ==> Frame.address q.local' == Frame.address c.local);
      (match Frame.address c.local,Frame.address q.local' with
      | Some h,_ ->
        push t past h;
        let v:HR.receipt = {handle=h;side=c.side;sid=i} in
        assert (HR.contains past v);
        assert (HR.contains (t::past) v);
        assert (registered ts i c.side q.local')
      | None,Some h ->
        assert (HR.emitted t == Some {HR.handle=h;side=c.side;sid=i});
        (match HR.replay past h with | None | Some _ -> ());
        assert (HR.contains (t::past) {HR.handle=h;side=c.side;sid=i});
        assert (registered ts i c.side q.local')
      | None,None -> ());
      assert (registered ts i c.side q.local'))

module Ex = Atlas.KeySchedule.ActiveExponentPrefix
module Frontier = Atlas.KeySchedule.ActiveIssuanceFrontier
module F = TLS.OutputFunctionality

let authorized (k:N.kernel CS.connection_state{init k}) (past:list FC.tick) (t:FC.tick) (s:TLS.Components.state)
  : Lemma (requires (let ts = t::past in Start.firsts k ts /\ Chain.chain ts /\ P.steps Client.contract ts /\ P.steps (S.contract k) ts /\ S.positive ts))
    (ensures (let ts = t::past in match Ex.issuance_at s t with
      | Ex.NoIssuance -> True | Ex.Honest h | Ex.NeedsPeerClassification h _ _ ->
        Frontier.allowed ts (F.Fresh h) /\ (forall v. Frontier.allowed ts (F.Chosen h v)))) =
  let ts = t::past in S.derive_steps k ts;
  match t with | Cut.Quiet _ -> () | Cut.Ran i c _ _ _ q ->
    book k ts i;
    match Ex.material c.local,Ex.material q.local' with | None,Some (h,a,b) ->
      assert (Frame.address q.local' == Some h);
      assert (Some? (HR.replay ts h))
    | _ -> ()

module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare
module X = Atlas.KeySchedule.X25519
module C = TLS13.Crypto.Spec
module Slots = Atlas.KeySchedule.ActiveOutputSlots

let valid (k:N.kernel CS.connection_state) (ts:list FC.tick) =
  Start.firsts k ts /\ Chain.chain ts /\ P.steps Client.contract ts /\ P.steps (S.contract k) ts /\ S.positive ts

// Route by the public-hello handle of the connection being driven, not by
// the Finished key in the post-run signing ledger.
let server_owner (k:N.kernel CS.connection_state{init k}) (past:list FC.tick)
  (i:N.sid) (c:N.cell CS.connection_state{c.side == N.Server}) (input:TLS13.Bytes.bytes)
  (cap fuel:nat) (q:N.quantum CS.connection_state c.side (TLS13.Bytes.length input) cap)
  (h:I.handle{Frame.address c.local == Some h})
  : Lemma (requires valid k (Cut.Ran i c input cap fuel q::past) /\ not (HR.alarm past))
    (ensures (let e = HR.replay past h in Some? e /\
      (Some?.v e).origin == {HR.handle=h;side=N.Server;sid=i})) =
  let t = Cut.Ran i c input cap fuel q in
  S.derive_steps k (t::past);
  book k past i;
  (match Chain.last i past with | None -> born k c; false_elim () | Some _ -> ());
  let v:HR.receipt = {handle=h;side=N.Server;sid=i} in
  assert (HR.contains past v);
  let later,u,older = HR.locate past v in
  HR.clean_first later older u i h

// Never turn a missing exponent into a chosen key. Return that branch to
// the caller, separately from both a successful issuance and no issuance.
type dispatch =
  | Idle
  | Issued : I.handle -> dispatch
  | Unresolved : I.handle -> C.x25519_public -> C.x25519_public -> dispatch

let issue (ts:list FC.tick) (h:I.handle{Frontier.allowed ts (F.Fresh h)})
  : Frontier.local ts dispatch = O.Call (F.Fresh h) (fun _ -> O.Ret (Issued h))

let output (k:N.kernel CS.connection_state{init k}) (past:list FC.tick) (t:FC.tick{valid k (t::past)})
  (s:TLS.Components.state)
  : GTot (Frontier.local (t::past) dispatch) =
  authorized k past t s;
  match Ex.issuance_at s t with
  | Ex.Honest h -> issue (t::past) h
  | Ex.NeedsPeerClassification h a b -> O.Ret (Unresolved h a b)
  | Ex.NoIssuance -> O.Ret Idle

let ready (past:list FC.tick) (s:F.state) = Frontier.tracks past s /\ Slots.coherent s

let initial () : Lemma (ready [] F.initial) = Frontier.initial (); Slots.coherent_initial ()

private let request (ts:list FC.tick) (q:F.request{Frontier.allowed ts q}) (s:F.state{ready ts s})
  : Lemma (D.supported (F.step q s) (Hoare.outcome #(F.response q) (fun _ u -> ready ts u))) =
  Frontier.each ts s q; Slots.step_coherent q s;
  let aok = Hoare.outcome #(F.response q) (fun _ u -> Frontier.tracks ts u) in
  let bok = Hoare.outcome #(F.response q) (fun _ u -> Slots.coherent u) in
  let ok = Hoare.outcome #(F.response q) (fun _ u -> ready ts u) in
  let law (v:E.result (F.response q & F.state)) : Lemma (aok v /\ bok v ==> ok v) =
    match v with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro law;
  D.supported_conj (F.step q s) aok bok;
  D.supported_mono (F.step q s) (fun v -> aok v /\ bok v) ok

let calls (#a:Type0) (ts:list FC.tick) (s:F.state{ready ts s}) (p:Frontier.local ts a)
  : Lemma (D.supported (E.run p F.step s) (Hoare.outcome #a (fun _ u -> ready ts u))) =
  Hoare.invariant p F.step (ready ts) (fun q u -> request ts q u) s;
  Hoare.sound p F.step (fun _ u -> ready ts u) s

let quantum (#a:Type0) (k:N.kernel CS.connection_state{init k}) (f:X.functions) (exponents:TLS.Components.state)
  (past:list FC.tick) (t:FC.tick{valid k (t::past)}) (s:F.state{ready past s})
  (next:dispatch -> Frontier.local (t::past) a)
  : Lemma (D.supported (E.run (O.bind (output k past t (Ex.advance f exponents (Ex.seed t))) next) F.step s)
      (Hoare.outcome #a (fun _ state -> ready (t::past) state))) =
  Frontier.advance t past s;
  calls (t::past) s (O.bind (output k past t (Ex.advance f exponents (Ex.seed t))) next)

module Pair = Atlas.KeySchedule.ActiveOrderedPair
module SO = Atlas.KeySchedule.ActiveStartupOrigin
module L = FStar.List.Tot
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module B = TLS13.Bytes
module Index = Atlas.KeySchedule.ActiveIssuanceIndex

let matched (k:N.kernel CS.connection_state{init k}) (f:X.functions{X.realizes f})
  (base:TLS.Components.state) (client server:N.sid) (u t:FC.tick) (mid old:list FC.tick)
  (v:CS.handshake_start) (op:H.step) (id sk:B.bytes) (d:B.bytes_of_len 128) out (h:I.handle)
  (s:F.state{Frontier.tracks (L.append mid (u::old)) s})
  : Lemma (requires valid k (t::L.append mid (u::old)) /\ SO.at client v u /\ HR.matches server op t /\
      H.valid id sk op /\ op.action == H.Flight BH.ServerFlightOk d out /\ Pair.derives v d op h /\
      HR.emitted t == Some {HR.handle=h;side=N.Server;sid=server} /\ HR.replay (L.append mid (u::old)) h == None)
    (ensures (let past = L.append mid (u::old) in let st = Ex.replay f base (t::past) in
      Index.fresh h s /\ Frontier.allowed (t::past) (F.Fresh h) /\
      output k past t st == issue (t::past) h)) =
  let past = L.append mid (u::old) in let ts = t::past in
  let st = Ex.replay f base ts in
  Frontier.boundary f base client server u t mid old v op id sk d out h s;
  assert (Ex.issuance_at st t == Ex.Honest h);
  assert (output k past t st == issue ts h)

module Routed = Atlas.KeySchedule.ActiveRoutedInstall
module Router = Atlas.KeySchedule.ActiveFinishedRouter
module Traffic = Atlas.KeySchedule.ActiveTrafficFinished
module PRF = Atlas.KeySchedule.ActiveTrafficPRF
module MAC = Atlas.KeySchedule.ActiveFinished
open FStar.Real

let suffix_bound (past:list FC.tick) (h:I.handle{HR.replay past h == None})
  (s:F.state{ready past s}) (alg:C.aead_alg)
  (q:nat) (suffix:Routed.suffix h alg{forall key iv. Router.cost (suffix key iv) q})
  (expand:Traffic.expand alg{forall k l. expand k l == Traffic.native alg k l})
  (prf:PRF.hash{PRF.realizes prf}) (mac:MAC.mac{MAC.realizes mac}) (eps_label eps_mac:real)
  : Lemma (requires PRF.prf prf 3 eps_label /\ MAC.prf mac (q+1) eps_mac)
    (ensures Routed.trial suffix expand mac s <=. eps_label +. of_int q *. (eps_mac +. MAC.point)) =
  assert (Atlas.KeySchedule.ActiveFirstIssuance.absent h s);
  Routed.security h alg s (Slots.contents s) q suffix expand prf mac eps_label eps_mac
