module Atlas.KeySchedule.ActiveRefreshOnce

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module M = Atlas.KeySchedule.ActiveMixedRefresh
module R = Atlas.KeySchedule.ActiveRefreshProgram
module Stop = Atlas.KeySchedule.ActiveServerRefreshStop
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Hybrid = Atlas.KeySchedule.ActiveHybridStep
module Sel = Atlas.KeySchedule.ActiveServerSelection
module H = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module B = TLS13.Bytes
module D = SSProve.Distribution
module CS = TLS13.Spec.StateMachine

let installed (st:CS.connection_state) = Some? st.cs_model.model_handshake.hs_server_selection
let live (#av #cap:nat) (q:N.quantum E.local N.Server av cap) = q.outcome == N.Running ==> installed q.local'.conn

let draw (src:Auth.source) (n:pos) (ep:M.endpoint src n) (av cap:nat) (v:R.draw) :
  Lemma (live (M.issue src n ep av cap v)) =
  let q = M.issue src n ep av cap v in let id = src.cred.identity in let sk = src.cred.scalar in
  match Stop.reason ep.conn v with
  | Some why -> (match why with | H.RefreshRandomFailed | H.RefreshSelectionNotReady | H.RefreshSentinelCollision -> ())
  | None ->
    let Some p = v in
    let a = if BH.uses_hybrid_flight ep.conn then Hybrid.step ep.conn id sk p cap else Sel.step ep.conn id sk v cap in
    M.actual src n ep av cap a;
    match a.H.action with
    | H.Flight r sample out ->
      assert (sample == p /\ q.local'.conn == a.H.after);
      (if q.outcome = N.Running then (
        (match r with | BH.ServerFlightOk | BH.ServerFlightTransportFailed | BH.ServerFlightDeriveFailed | BH.ServerFlightSendNotReady -> ());
        assert (r == BH.ServerFlightOk);
        assert (BH.selected_material_from_payload a.H.after p)))
    | H.StoppedRefresh why e -> (match why with | H.RefreshRandomFailed | H.RefreshSelectionNotReady | H.RefreshSentinelCollision -> ())
    | _ -> false_elim ()

let sampled (src:Auth.source) (n:pos) (ep:M.endpoint src n) (av cap:nat)
  (run:R.draw -> Tot (N.quantum E.local N.Server av cap)) (base:D.dist R.draw) :
  Lemma (requires forall v. run v == M.issue src n ep av cap v) (ensures D.supported (D.map run base) live) =
  introduce forall (v:R.draw). live (run v) with (draw src n ep av cap v);
  D.supported_all base (fun v -> live (run v)); D.supported_map base run live

let frame (id sk:B.bytes) (a:H.step{H.valid id sk a /\ installed a.before}) :
  Lemma (installed a.after /\ (match a.action with | H.Flight _ _ _ -> False | _ -> True)) =
  match a.action with | H.Flight _ _ _ -> false_elim () | _ -> ()
