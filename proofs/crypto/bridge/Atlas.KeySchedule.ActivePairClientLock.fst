module Atlas.KeySchedule.ActivePairClientLock

module CS = TLS13.Spec.StateMachine
module W = TLS13.System.WireStep
module Reach = TLS13.Spec.StateMachine.Reachability
module J = Atlas.KeySchedule.ActiveClientJournal
module Addr = Atlas.KeySchedule.ActiveReportHandle
module Frame = Atlas.KeySchedule.ActiveReceiptFrame
module I = Atlas.KeySchedule.ActiveFinishedInstall
module N = Atlas.KeySchedule.ActiveHandshake
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module CA = Atlas.KeySchedule.ActiveClientAddress
module T = Atlas.KeySchedule.ActiveSessionChain
module Cut = Atlas.KeySchedule.ActiveCut
module FC = Atlas.KeySchedule.ActiveFinishedCut
module P = Atlas.KeySchedule.ActiveTraceProjection
module Client = Atlas.KeySchedule.ActiveClientSession
module L = FStar.List.Tot

// The report reads the journal snapshot, not necessarily the final state
// of the receive/drain. Relate them without treating the two as identical.
let agrees (m:CS.connection_model) (seen:option J.receipt) =
  match seen with | Some (_,old) -> (Some? (Addr.address old.CS.model_handshake) ==>
    Addr.address m.model_handshake == Addr.address old.model_handshake) | None -> True

let invariant (x:CS.connection_state) = W.hellos_shape x.cs_model /\
  (match J.journal x with | Some (m,seen) -> m == x.cs_model /\ agrees m seen | None -> False)

private let stable (m n:CS.connection_model) :
  Lemma (requires W.hs_hellos_stable m n /\ Some? (Addr.address m.model_handshake))
    (ensures Addr.address n.model_handshake == Addr.address m.model_handshake) =
  match m.model_handshake.hs_client_hello,m.model_handshake.hs_server_hello with
  | Some _,Some _ -> Addr.hello_address m n | _ -> false_elim ()

private let step (x y:CS.connection_state) (d:CS.connection_delta) :
  Lemma (requires invariant x /\ CS.legal_connection_delta x d y) (ensures invariant y) =
  W.lemma_step_model_preserves_hellos x.cs_model d.delta_event y.cs_model;
  TLS13.ConnectionState.Lemmas.lemma_step_model_preserves_config x.cs_model d.delta_event y.cs_model;
  J.append_event x y d.delta_event;
  let Some (_,s) = J.journal x in
  match s with | None -> () | Some (_,old) ->
    if Some? (Addr.address old.model_handshake) then stable x.cs_model y.cs_model

let journal (x:CS.connection_state{Reach.connection_state_consistent x}) : Lemma (invariant x) =
  let one (a b:CS.connection_state) : Lemma (invariant a /\ Reach.connection_state_single_step a b ==> invariant b) =
    if invariant a /\ Reach.connection_state_single_step a b then (
      let d = FStar.IndefiniteDescription.indefinite_description_ghost CS.connection_delta (fun d -> CS.legal_connection_delta a d b) in
      step a b d) in
  FStar.Classical.forall_intro_2 one;
  FStar.ReflexiveTransitiveClosure.stable_on_closure Reach.connection_state_single_step invariant ()

let locked (sid:N.sid) (h:I.handle) (ts:list FC.tick) =
  match T.last sid ts with | Some (N.Client,_,x,_) -> CA.shape x /\ Frame.address x == Some h | _ -> False

private let preserve (sid:N.sid) (h:I.handle) (t:FC.tick) (past:list FC.tick) :
  Lemma (requires locked sid h past /\ T.chain (t::past) /\ P.steps Client.contract (t::past))
    (ensures locked sid h (t::past)) =
  match t with | Cut.Quiet _ -> () | Cut.Ran j c _ _ _ q ->
  if j = sid then (
    let Some (N.Client,_,_,_) = T.last sid past in
    match c.side with | N.Server -> false_elim () | N.Client ->
    if c.local <> q.local' then
      eliminate exists (s:TLS13.Impl.Client.HandshakeTrace.step).
        TLS13.Impl.Client.HandshakeTrace.valid s /\ J.exact s.before /\ J.exact s.after /\
        s.before == c.local /\ s.after == q.local' /\ Atlas.KeySchedule.ActiveClientQuantum.new_milestones s == q.milestones
      with (CA.step s))

let rec persists (sid:N.sid) (h:I.handle) (later past:list FC.tick) :
  Lemma (requires locked sid h past /\ T.chain (L.append later past) /\ P.steps Client.contract (L.append later past))
    (ensures locked sid h (L.append later past)) (decreases later) =
  match later with | [] -> () | t::tl ->
    (match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ());
    persists sid h tl past; preserve sid h t (L.append tl past)

let consistent : P.contract CS.connection_state =
  fun r st _ _ _ _ q -> match r with
  | N.Client -> (q.local' == st /\ q.milestones == []) \/ Reach.connection_state_consistent q.local'
  | N.Server -> True

private let rec prefix (later past:list FC.tick) :
  Lemma (requires P.steps consistent (L.append later past))
    (ensures P.steps consistent past) (decreases later) =
  match later with | [] -> () | t::tl ->
    (match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ()); prefix tl past

private let changed (t:FC.tick) (past:list FC.tick) (sid:N.sid) (h:I.handle) :
  Lemma (requires P.steps consistent (t::past) /\ HR.emitted t == Some {HR.handle=h;side=N.Client;sid})
    (ensures locked sid h (t::past)) =
  match t with | Cut.Quiet _ -> false_elim () | Cut.Ran _ c _ _ _ q ->
    match c.side with | N.Server -> false_elim () | N.Client ->
    journal q.local'

let final_address (sid:N.sid) (r:Cut.cut CS.connection_state) (t:FC.tick) (h:I.handle) :
  Lemma (requires Cut.here sid t r.prior == Some r /\ Addr.report_address r == Some h /\
    P.steps consistent (t::r.prior))
    (ensures locked sid h (t::r.prior)) =
  match t with | Cut.Quiet _ -> false_elim () | Cut.Ran j c _ _ _ q ->
    match c.side with | N.Server -> false_elim () | N.Client ->
    (match Cut.accepts q.milestones with | None -> false_elim () | Some _ ->
      journal q.local'; match J.journal r.after with | Some (_,Some _) -> () | _ -> false_elim ())

// Both hello fields are immutable even if the received ServerHello selected
// a different group and hence never acquired an X25519 handle.
let peer (sid:N.sid) (x:CS.connection_state) (past:list FC.tick) =
  match T.last sid past with | Some (N.Client,_,y,_) ->
    CA.shape y /\ Some? x.cs_model.model_handshake.hs_client_hello /\ Some? x.cs_model.model_handshake.hs_server_hello /\
    Atlas.KeySchedule.ActiveMatchedDH.same_hellos x.cs_model y.cs_model
  | _ -> False

let rec peer_persists (sid:N.sid) (x:CS.connection_state) (later past:list FC.tick) :
  Lemma (requires peer sid x past /\ T.chain (L.append later past) /\ P.steps Client.contract (L.append later past))
    (ensures peer sid x (L.append later past)) (decreases later) =
  match later with | [] -> () | t::rest ->
    let mid = L.append rest past in
    (match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ());
    peer_persists sid x rest past;
    match t with | Cut.Quiet _ -> () | Cut.Ran j c _ _ _ q ->
    if j = sid then (
      let Some (N.Client,_,y,_) = T.last sid mid in
      match c.side with | N.Server -> false_elim () | N.Client ->
      if c.local <> q.local' then
        eliminate exists (s:TLS13.Impl.Client.HandshakeTrace.step).
          TLS13.Impl.Client.HandshakeTrace.valid s /\ J.exact s.before /\ J.exact s.after /\
          s.before == c.local /\ s.after == q.local' /\ Atlas.KeySchedule.ActiveClientQuantum.new_milestones s == q.milestones
        with (CA.step s))

let peer_address (sid:N.sid) (x:CS.connection_state) (r:Cut.cut CS.connection_state)
  (accept:FC.tick) (later past:list FC.tick) (h:I.handle) :
  Lemma (requires peer sid x past /\ r.prior == L.append later past /\ Cut.here sid accept r.prior == Some r /\
      T.chain (accept::r.prior) /\ P.steps Client.contract (accept::r.prior) /\ P.steps consistent (accept::r.prior) /\
      Addr.report_address r == Some h)
    (ensures Frame.address x == Some h) =
  peer_persists sid x (accept::later) past;
  final_address sid r accept h;
  let Some (N.Client,_,y,_) = T.last sid (accept::r.prior) in
  Addr.hello_address x.cs_model y.cs_model

module Enc = Atlas.KeySchedule.Encoding
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module B = TLS13.Bytes

let checkpoint (x:CS.connection_state) (u v:nat) (target:B.bytes) :
  Lemma (requires Frame.address x == Some (I.address u v (Enc.from_bytes target)))
    (ensures (let hs = x.cs_model.model_handshake in
      Corr.transcript_checkpoint_bytes Id.TH_SH hs == Some target /\
      (match hs.hs_client_hello,hs.hs_server_hello with | Some ch,Some sh ->
        (match CS.client_hello_kex ch TLS13.Crypto.Spec.KexX25519,Atlas.KeySchedule.ActiveClientMilestone.server_share sh with
         | Some pk,Some sk ->
           let a = Atlas.KeySchedule.DH.encode pk in let b = Atlas.KeySchedule.DH.encode sk in
           (a == u /\ b == v) \/ (a == v /\ b == u)
         | _ -> False) | _ -> False))) =
  let hs = x.cs_model.model_handshake in
  let Some ch = hs.hs_client_hello in let Some sh = hs.hs_server_hello in
  match Corr.transcript_checkpoint_bytes Id.TH_SH hs with | None -> false_elim () | Some raw ->
    match CS.client_hello_kex ch TLS13.Crypto.Spec.KexX25519,Atlas.KeySchedule.ActiveClientMilestone.server_share sh with
    | Some pk,Some sk ->
      let dh = Atlas.KeySchedule.DH.encode in
      assert (I.address (dh pk) (dh sk) (Enc.from_bytes raw) == I.address u v (Enc.from_bytes target));
      assert (TLS.Handles.dh_handle (dh pk) (dh sk) == TLS.Handles.dh_handle u v);
      (if dh pk <= dh sk then (if u <= v then () else ()) else (if u <= v then () else ()));
      Enc.bytes_inverse raw; Enc.bytes_inverse target
    | _ -> false_elim ()

let peer_transcript (sid:N.sid) (x:CS.connection_state) (r:Cut.cut CS.connection_state)
  (accept:FC.tick) (later past:list FC.tick) (u v:nat) (target:B.bytes) :
  Lemma (requires peer sid x past /\ r.prior == L.append later past /\ Cut.here sid accept r.prior == Some r /\
      T.chain (accept::r.prior) /\ P.steps Client.contract (accept::r.prior) /\ P.steps consistent (accept::r.prior) /\
      Addr.report_address r == Some (I.address u v (Enc.from_bytes target)))
    (ensures Corr.transcript_checkpoint_bytes Id.TH_SH x.cs_model.model_handshake == Some target) =
  peer_address sid x r accept later past (I.address u v (Enc.from_bytes target)); checkpoint x u v target

let common_address (sid:N.sid) (x:CS.connection_state) (h:I.handle) (all:list FC.tick) :
  Lemma (requires peer sid x all /\ locked sid h all) (ensures Frame.address x == Some h) =
  let Some (N.Client,_,y,_) = T.last sid all in Addr.hello_address x.cs_model y.cs_model

// Any handle acquisition by this client before the guessed server receipt
// would lock it to that handle until acceptance. Even acquiring a different
// handle is impossible on this scored history.
let no_early_receipt (sid server:N.sid) (r:Cut.cut CS.connection_state) (accept flight:FC.tick)
  (later past:list FC.tick) (h other:I.handle) :
  Lemma (requires r.prior == L.append later (flight::past) /\ Cut.here sid accept r.prior == Some r /\
    T.chain (accept::r.prior) /\ P.steps Client.contract (accept::r.prior) /\ P.steps consistent (accept::r.prior) /\
    not (HR.alarm r.prior) /\ Addr.report_address r == Some h /\
    HR.emitted flight == Some {HR.handle=h;side=N.Server;sid=server})
    (ensures ~(HR.contains past {HR.handle=other;side=N.Client;sid})) =
  let v:HR.receipt = {handle=other;side=N.Client;sid} in
  if HR.contains past v then (
    let mid,t,old = HR.locate past v in
    let post = accept::L.append later (flight::mid) in
    FStar.List.Tot.Properties.append_assoc later (flight::mid) (t::old);
    assert (accept::r.prior == L.append post (t::old));
    prefix post (t::old); changed t old sid other; persists sid other post (t::old);
    final_address sid r accept h;
    (match T.last sid (accept::r.prior) with | Some (N.Client,_,_,_) -> assert (h == other) | _ -> false_elim ());
    HR.clean_first later past flight server h; HR.indexed past h)

module DHStep = Atlas.KeySchedule.ActiveClientDHStep
module C = TLS13.Crypto.Spec
module SO = Atlas.KeySchedule.ActiveStartupOrigin

let uses_selected (x:CS.connection_state) =
  DHStep.enabled x /\ (match x.cs_model.model_handshake.hs_server_hello with | Some sh ->
    Some? (Atlas.KeySchedule.ActiveClientMilestone.server_share sh) | None -> False)

private let addressed (x:CS.connection_state{Reach.connection_state_consistent x}) :
  Lemma (requires uses_selected x) (ensures Some? (Frame.address x)) =
  journal x;
  Atlas.KeySchedule.ActiveAcceptedStart.reachable x;
  let hs = x.cs_model.model_handshake in
  let Some ch = hs.hs_client_hello in let Some sh = hs.hs_server_hello in
  assert (CS.client_hello_matches_start (Some?.v hs.hs_start) ch);
  assert (Some? (CS.client_hello_kex ch C.KexX25519))

let registered (sid:N.sid) (ts:list FC.tick) =
  match T.last sid ts with | Some (N.Client,_,x,_) ->
    Reach.connection_state_consistent x /\
    (match Frame.address x with | Some h -> HR.contains ts {HR.handle=h;side=N.Client;sid} | None -> True)
  | _ -> False

private let last_run (sid:N.sid) (c:N.cell CS.connection_state) (raw:TLS13.Bytes.bytes) (cap work:nat)
  (q:N.quantum CS.connection_state c.side (TLS13.Bytes.length raw) cap) (past:list FC.tick) :
  Lemma (T.last sid (Cut.Ran sid c raw cap work q::past) == Some (c.side,c.intended,q.local',q.outcome = N.Running)) = ()

private let rec follows_start (sid:N.sid) (mid old:list FC.tick) (u:FC.tick) (v:CS.handshake_start) :
  Lemma (requires SO.at sid v u /\ T.chain (L.append mid (u::old)) /\ P.steps Client.contract (L.append mid (u::old)) /\
    P.steps consistent (L.append mid (u::old)))
    (ensures registered sid (L.append mid (u::old))) (decreases mid) =
  match mid with
  | [] -> (match u with | Cut.Quiet _ -> false_elim () | Cut.Ran j c _ _ _ q ->
    match c.side with | N.Server -> false_elim () | N.Client ->
    assert (j == sid /\ T.last sid (u::old) == Some (N.Client,c.intended,q.local',q.outcome = N.Running));
    eliminate exists (s:TLS13.Impl.Client.HandshakeTrace.step).
      TLS13.Impl.Client.HandshakeTrace.valid s /\ s.before == c.local /\ s.after == q.local' /\ SO.sampled s v
    with (journal s.after; match s.action with | TLS13.Impl.Client.HandshakeTrace.Local _ _ _ ->
      assert (s.after.cs_model.model_control == CS.ControlHandshaking CS.HsStarted);
      assert (s.after.cs_model.model_handshake.hs_server_hello == None /\ Frame.address q.local' == None)
      | _ -> false_elim ()))
  | t::rest ->
    let past = L.append rest (u::old) in
    (match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ());
    follows_start sid rest old u v;
    let Some (N.Client,_,x,_) = T.last sid past in
    match t with | Cut.Quiet _ -> (match Frame.address x with | Some _ | None -> ())
    | Cut.Ran j c raw cap work q ->
      if j <> sid then (match Frame.address x with | None | Some _ -> ()) else
      match c.side with | N.Server -> false_elim () | N.Client ->
      assert (sid == j); last_run j c raw cap work q past;
      assert (Reach.connection_state_consistent q.local');
      match Frame.address x,Frame.address q.local' with
      | None,Some h -> assert (HR.emitted t == Some {HR.handle=h;sid;side=N.Client});
        assert (HR.contains (t::past) {HR.handle=h;sid;side=N.Client})
      | Some h,Some _ ->
        let Some (N.Client,_,_,_) = T.last sid past in
        if x <> q.local' then
          eliminate exists (s:TLS13.Impl.Client.HandshakeTrace.step).
            TLS13.Impl.Client.HandshakeTrace.valid s /\ J.exact s.before /\ J.exact s.after /\
            s.before == c.local /\ s.after == q.local' /\ Atlas.KeySchedule.ActiveClientQuantum.new_milestones s == q.milestones
          with (assert (Reach.connection_state_consistent x); journal x; CA.step s)
      | _,None -> ()

private let rec contains_later (later past:list FC.tick) (v:HR.receipt) :
  Lemma (requires HR.contains past v) (ensures HR.contains (L.append later past) v) (decreases later) =
  match later with | [] -> () | _::tl -> contains_later tl past v

private let rec native_prefix (later past:list FC.tick) :
  Lemma (requires T.chain (L.append later past) /\ P.steps Client.contract (L.append later past))
    (ensures T.chain past /\ P.steps Client.contract past) (decreases later) =
  match later with | [] -> () | t::tl ->
    (match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ()); native_prefix tl past

let no_early_dh (sid server:N.sid) (r:Cut.cut CS.connection_state) (accept flight u:FC.tick)
  (later future mid old:list FC.tick) (v:CS.handshake_start) (h:I.handle) :
  Lemma (requires (let boundary = L.append mid (u::old) in let past = L.append future boundary in
    SO.at sid v u /\ r.prior == L.append later (flight::past) /\ Cut.here sid accept r.prior == Some r /\
    T.chain (accept::r.prior) /\ P.steps Client.contract (accept::r.prior) /\ P.steps consistent (accept::r.prior) /\
    not (HR.alarm r.prior) /\ Addr.report_address r == Some h /\
    HR.emitted flight == Some {HR.handle=h;side=N.Server;sid=server}))
    (ensures (match T.last sid (L.append mid (u::old)) with
      | Some (N.Client,_,x,_) -> ~ (uses_selected x) /\
        ~(Some? x.cs_model.model_handshake.hs_client_hello /\ Some? x.cs_model.model_handshake.hs_server_hello)
      | _ -> False)) =
  let boundary = L.append mid (u::old) in let past = L.append future boundary in
  let post = accept::L.append later (flight::future) in
  FStar.List.Tot.Properties.append_assoc later (flight::future) boundary;
  assert (accept::r.prior == L.append post boundary);
  prefix post boundary; native_prefix post boundary;
  follows_start sid mid old u v;
  let Some (N.Client,_,x,_) = T.last sid boundary in
  if uses_selected x then addressed x;
  if Some? x.cs_model.model_handshake.hs_client_hello && Some? x.cs_model.model_handshake.hs_server_hello then (
    journal x;
    peer_address sid x r accept (L.append later (flight::future)) boundary h);
  if Some? (Frame.address x) then (
    let other = Some?.v (Frame.address x) in
    contains_later future boundary {HR.handle=other;side=N.Client;sid};
    no_early_receipt sid server r accept flight later past h other)

module Pos = Atlas.KeySchedule.ActivePairPositions
module LP = FStar.List.Tot.Properties

let rec original_start (sid:N.sid) (i:nat) (ts:list FC.tick) (v:CS.handshake_start) :
  Lemma (requires Pos.start sid i ts == Some v /\ T.chain ts /\ P.steps Client.contract ts)
    (ensures (match T.last sid ts with | Some (N.Client,_,x,_) -> SO.stored x == Some v | _ -> False))
    (decreases ts) =
  match ts with
  | [] -> false_elim ()
  | t::past ->
    if i = L.length past then
      (match t with | Cut.Quiet _ -> false_elim () | Cut.Ran j c raw cap work q ->
        last_run j c raw cap work q past)
    else (
      (match t with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> ());
      original_start sid i past v;
      match t with | Cut.Quiet _ -> () | Cut.Ran j c raw cap work q ->
        if j = sid then (
          last_run j c raw cap work q past;
          match c.side with | N.Server -> false_elim () | N.Client ->
            if SO.stored c.local <> SO.stored q.local' then SO.receipt c.local q))

private let rec locate (post:list FC.tick) (t:FC.tick) (past:list FC.tick) :
  Lemma (Pos.at (L.length past) (L.append post (t::past)) == Some t) (decreases post) =
  match post with | [] -> () | _::tl -> LP.append_length tl (t::past); locate tl t past

private let startup_at (sid:N.sid) (i:nat) (ts:list FC.tick) (u:FC.tick) (old:list FC.tick) (v:CS.handshake_start) :
  Lemma (requires Pos.at i ts == Some u /\ Pos.start sid i ts == Some v /\ P.steps Client.contract (u::old))
    (ensures SO.at sid v u) =
  match u with | Cut.Quiet _ -> false_elim () | Cut.Ran j c _ _ _ q ->
    match c.side with | N.Server -> false_elim () | N.Client ->
    eliminate exists (s:TLS13.Impl.Client.HandshakeTrace.step).
      TLS13.Impl.Client.HandshakeTrace.valid s /\ J.exact s.before /\ J.exact s.after /\
      s.before == c.local /\ s.after == q.local' /\ Atlas.KeySchedule.ActiveClientQuantum.new_milestones s == q.milestones
    with (SO.changed s; introduce exists (s:TLS13.Impl.Client.HandshakeTrace.step).
      TLS13.Impl.Client.HandshakeTrace.valid s /\ s.before == c.local /\ s.after == q.local' /\ SO.sampled s v
      with s and ())

// Applies to every pair counted by the guessing test, not just the
// existential pair extracted from a matched signature.
let guarded (sid:N.sid) (r:Cut.cut CS.connection_state) (accept flight u:FC.tick)
  (later future mid old:list FC.tick) :
  Lemma (requires (let boundary = L.append mid (u::old) in let past = L.append future boundary in
    r.prior == L.append later (flight::past) /\ Cut.here sid accept r.prior == Some r /\
    T.chain (accept::r.prior) /\ P.steps Client.contract (accept::r.prior) /\ P.steps consistent (accept::r.prior) /\
    not (HR.alarm r.prior) /\ Pos.guard r sid (L.length old) (L.length past)))
    (ensures (match T.last sid (L.append mid (u::old)) with
      | Some (N.Client,_,x,_) -> ~(uses_selected x) /\
        ~(Some? x.cs_model.model_handshake.hs_client_hello /\ Some? x.cs_model.model_handshake.hs_server_hello)
      | _ -> False)) =
  let boundary = L.append mid (u::old) in let past = L.append future boundary in
  let pre = L.append later (flight::L.append future mid) in
  LP.append_assoc future mid (u::old); LP.append_assoc later (flight::L.append future mid) (u::old);
  assert (r.prior == L.append pre (u::old));
  locate later flight past; locate pre u old;
  native_prefix (accept::pre) (u::old);
  let i = L.length old in let j = L.length past in
  let Some v = Pos.start sid i r.prior in let Some h = Addr.report_address r in
  startup_at sid i r.prior u old v;
  match flight with | Cut.Quiet _ -> false_elim () | Cut.Ran server c _ _ _ _ ->
    match Atlas.KeySchedule.ActiveFocusedDH.preflight () c.local,v.start_client_key_share_private with
    | Some _,Some _ -> no_early_dh sid server r accept flight u later future mid old v h
    | _ -> false_elim ()
