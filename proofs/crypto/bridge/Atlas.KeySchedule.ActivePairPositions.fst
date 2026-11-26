module Atlas.KeySchedule.ActivePairPositions

module A = Atlas.KeySchedule.ActiveFocusedDH
module P = Atlas.KeySchedule.ActiveOrderedPair
module Cut = Atlas.KeySchedule.ActiveCut
module SO = Atlas.KeySchedule.ActiveStartupOrigin
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module Addr = Atlas.KeySchedule.ActiveReportHandle
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module FC = Atlas.KeySchedule.ActiveFinishedCut
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module H = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module B = TLS13.Bytes
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

// Action positions count quiet actions as well as drives. Appending more
// recent ticks does not change the selected pre-action state.
let rec at (#s:Type0) (i:nat) (ts:list (Cut.tick s)) : option (Cut.tick s) =
  match ts with | [] -> None | t::past -> if i = L.length past then Some t else at i past

let rec within (#s:Type0) (n:nat) (ts:list (Cut.tick s)) :
  Lemma (Some? (at n ts) ==> n < L.length ts) (decreases ts) =
  match ts with | [] -> () | _::past -> within n past

let rec located (#s:Type0) (later:list (Cut.tick s)) (t:Cut.tick s) (past:list (Cut.tick s)) :
  Lemma (at (L.length past) (L.append later (t::past)) == Some t) (decreases later) =
  match later with | [] -> () | _::rest -> LP.append_length rest (t::past); located rest t past

let start (client:N.sid) (i:nat) (ts:list FC.tick) : GTot (option CS.handshake_start) =
  match at i ts with | Some (Cut.Ran j c _ _ _ q) ->
    if j = client && c.side = N.Client && None? (SO.stored c.local) then SO.stored q.local' else None
  | _ -> None

let ticket (i:nat) (ts:list FC.tick) : GTot (option B.bytes) =
  match at i ts with | Some (Cut.Ran sid _ _ _ _ _) ->
    (match start sid i ts with | Some v -> Some v.CS.start_client_key_share_public | None -> None)
  | _ -> None

let gate (pub:option B.bytes) (side:N.role) (st:CS.connection_state) : GTot bool =
  match pub, A.preflight () st with | Some wire,Some input -> side = N.Server && wire = input.A.wire &&
    Some? st.cs_model.model_config.config_server &&
    TLS13.Impl.ConnectionState.Model.stored_client_hello_kex_group st = C.KexX25519 &&
    not (BH.uses_hybrid_flight st) | _ -> false

let selected (st:CS.connection_state) (x:C.x25519_private) :
  Lemma (requires gate (Some (C.x25519_public_from_private x)) N.Server st)
    (ensures Atlas.KeySchedule.ActivePairHello.classical st x /\ not (BH.uses_hybrid_flight st)) =
  match st.cs_model.model_handshake.hs_client_hello with | None -> false_elim () | Some _ -> ()

let guard (r:Cut.cut CS.connection_state) (client:N.sid) (i j:nat) : GTot bool =
  match start client i r.prior,at j r.prior,Addr.report_address r with
  | Some v, Some (Cut.Ran sid c raw cap fuel q), Some h ->
    (match v.CS.start_client_key_share_private, A.preflight () c.local with
     | Some x,Some input ->
       i < j && gate (ticket i r.prior) c.side c.local && c.side = N.Server && SO.stored r.after = Some v &&
       input.A.wire = C.x25519_public_from_private x &&
       HR.emitted (Cut.Ran sid c raw cap fuel q) = Some {HR.handle=h;side=N.Server;sid}
     | _ -> false)
  | _ -> false

module CM = TLS13.Impl.ConnectionState.Model
module LH = TLS13.Impl.ConnectionState.LocalHandshake

private let public_start (v:CS.handshake_start) (s:TLS13.Impl.Client.HandshakeTrace.step{SO.sampled s v}) :
  Lemma (Some? v.start_client_key_share_private /\ v.start_client_key_share_public ==
    C.x25519_public_from_private (Some?.v v.start_client_key_share_private)) =
  match s.action with | TLS13.Impl.Client.HandshakeTrace.Local _ _ _ ->
    eliminate exists u. s.after == CM.started_handshake_state s.before u /\ CM.can_start_handshake s.before u /\
      Some? u.CS.start_client_hybrid_private == TLS13.KEX.client_offers_hybrid /\
      (not TLS13.KEX.client_offers_hybrid ==> u.CS.start_client_hybrid_public == CS.start_hybrid_absent) /\
      LH.start_draws v == LH.start_draws u /\ LH.successful_draws (LH.start_draws v) with (
        assert (u == v);
        FStar.Seq.lemma_eq_elim v.start_client_key_share_public
          (C.x25519_public_from_private (Some?.v v.start_client_key_share_private)))
  | _ -> false_elim ()

let starts (i:N.sid) (v:CS.handshake_start) (t:FC.tick{SO.at i v t}) :
  Lemma (match t with | Cut.Ran j c _ _ _ q -> j == i /\ c.side == N.Client /\
    SO.stored c.local == None /\ SO.stored q.local' == Some v /\ Some? v.start_client_key_share_private /\
    v.start_client_key_share_public == C.x25519_public_from_private (Some?.v v.start_client_key_share_private) | _ -> False) =
  match t with | Cut.Quiet _ -> false_elim () | Cut.Ran _ c _ _ _ q ->
    eliminate exists (s:TLS13.Impl.Client.HandshakeTrace.step).
      TLS13.Impl.Client.HandshakeTrace.valid s /\ s.before == c.local /\ s.after == q.local' /\ SO.sampled s v
    with (public_start v s; match s.action with | TLS13.Impl.Client.HandshakeTrace.Local _ _ _ -> () | _ -> false_elim ())

private let indices (r:Cut.cut CS.connection_state) (client sid:N.sid) (v:CS.handshake_start)
  (later mid past:list FC.tick) (server startup:FC.tick) (op:H.step) (d:B.bytes_of_len 128)
  (h:Atlas.KeySchedule.ActiveFinishedInstall.handle) :
  Lemma (requires SO.stored r.after == Some v /\ Addr.report_address r == Some h /\
    r.prior == L.append later (server::L.append mid (startup::past)) /\ HR.matches sid op server /\
    HR.emitted server == Some {HR.handle=h;side=N.Server;sid} /\ SO.at client v startup /\ P.derives v d op h)
    (ensures exists i j. i < j /\ j < L.length r.prior /\ guard r client i j) =
  let prior = L.append mid (startup::past) in let i = L.length past in let j = L.length prior in
  located later server prior; located (L.append later (server::mid)) startup past;
  LP.append_assoc later (server::mid) (startup::past);
  assert (r.prior == L.append (L.append later (server::mid)) (startup::past));
  LP.append_length mid (startup::past); LP.append_length later (server::prior);
  assert (i < j /\ j < L.length r.prior);
  assert (at i r.prior == Some startup /\ at j r.prior == Some server);
  starts client v startup;
  (match startup with | Cut.Quiet _ -> false_elim () | Cut.Ran _ _ _ _ _ _ ->
    assert (start client i r.prior == Some v /\ ticket i r.prior == Some v.start_client_key_share_public));
  assert (Some? v.start_client_key_share_private /\ v.start_client_key_share_public ==
    C.x25519_public_from_private (Some?.v v.start_client_key_share_private));
  match server with | Cut.Quiet _ -> false_elim () | Cut.Ran _ c _ _ _ _ ->
    let hs = op.after.cs_model.model_handshake in
    match v.start_client_key_share_private,TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes
      TLS13.Spec.StateMachine.KeyIdentifiers.TH_SH hs, hs.hs_keys.ks_shared_secret with
    | Some x, Some _, Some _ ->
      assert (A.preflight () c.local == Some {A.local=();wire=C.x25519_public_from_private x});
      assert (gate (ticket i r.prior) c.side c.local);
      introduce exists a b. a < b /\ b < L.length r.prior /\ guard r client a b with i j and ()
    | _ -> false_elim ()

let witness (r:Cut.cut CS.connection_state) (client:N.sid) :
  Lemma (requires P.ordered r client) (ensures exists i j. i < j /\ j < L.length r.prior /\ guard r client i j) =
  let v = Some?.v (SO.stored r.after) in let h = Some?.v (Addr.report_address r) in
  eliminate exists later server mid startup past sid (src:Auth.source) (op:H.step) (d:B.bytes_of_len 128) out.
    r.prior == L.append later (server::L.append mid (startup::past)) /\
    r.intended == Some (src.cred.verification_point <: N.point) /\ HR.matches sid op server /\
    H.valid src.cred.identity src.cred.scalar op /\ op.action == H.Flight BH.ServerFlightOk d out /\
    HR.emitted server == Some {HR.handle=h;side=N.Server;sid} /\ HR.replay (L.append mid (startup::past)) h == None /\
    SO.at client v startup /\ P.derives v d op h with
    (indices r client sid v later mid past server startup op d h)
