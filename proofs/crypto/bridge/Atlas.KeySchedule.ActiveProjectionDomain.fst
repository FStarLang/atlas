module Atlas.KeySchedule.ActiveProjectionDomain

open FStar.Real
module P = Atlas.KeySchedule.ActiveTraceProjection
module C = Atlas.KeySchedule.ActiveClientSession
module J = Atlas.KeySchedule.ActiveClientJournal
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module R = TLS13.Spec.StateMachine.Reachability
module S = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module D = SSProve.Distribution

private let normalized (#a:Type0) (d:N.law a) : Lemma (D.mass #a d == 1.0R) = ()

private let rec empty (#a:Type0) (d:D.dist a) :
  Lemma (requires D.supported d (fun _ -> False)) (ensures D.mass d == 0.0R) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> empty l; empty r | D.Abort -> () | D.Return _ -> false_elim ()

let unrestricted_post : P.contract S.connection_state =
  fun r _ _ _ _ _ q -> match r with | N.Client -> R.connection_state_consistent q.local' | N.Server -> True

// No normalized kernel on *all* buffered locals can implement both of these
// contracts. No network action is involved: this local is not allocatable.
let unrestricted (k:N.kernel E.local) (cfg:S.connection_config{cfg.config_role == S.ClientEndpoint}) :
  Lemma (~(P.implements k E.project C.contract /\ P.implements k E.project unrestricted_post)) =
  if P.implements k E.project C.contract /\ P.implements k E.project unrestricted_post then (
    let ep = E.initial_client cfg 1sz in
    let st = {ep.conn with S.cs_model={ep.conn.cs_model with S.model_control=S.ControlHandshaking S.HsStarted}} in
    let x = {ep with E.conn=st} in
    assert (J.journal st == Some ((S.initial cfg).cs_model,None) /\ not (J.exact st));
    if R.connection_state_consistent st then J.reachable st;
    let d = k.drive N.Client x [] B.empty 0 1 in
    let action (q:N.quantum E.local N.Client (B.length B.empty) 0) =
      C.contract N.Client (E.project x) [] B.empty 0 1 (P.quantum E.project q) in
    let valid (q:N.quantum E.local N.Client (B.length B.empty) 0) =
      unrestricted_post N.Client (E.project x) [] B.empty 0 1 (P.quantum E.project q) in
    P.implementation_at E.project C.contract k N.Client x [] B.empty 0 1;
    P.implementation_at E.project unrestricted_post k N.Client x [] B.empty 0 1;
    D.supported_conj d action valid;
    D.supported_mono d (fun q -> action q /\ valid q) (fun _ -> False);
    normalized #(N.quantum E.local N.Client (B.length B.empty) 0) d;
    empty #(N.quantum E.local N.Client (B.length B.empty) 0) d)
