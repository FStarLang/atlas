module Atlas.KeySchedule.ActiveClientNameBound

// A client that holds handshake traffic keys sent a ClientHello carrying its
// configured server name as an RFC 6066 HostName, so the name fits 2^16-1
// bytes. Pure state-machine fact: the attacker may start sessions for any
// name, but only names within the bound get past the ClientHello.

module CS = TLS13.Spec.StateMachine
module R = TLS13.Spec.StateMachine.Reachability
module RTC = FStar.ReflexiveTransitiveClosure
module WSS = TLS13.System.WireStep.StartShape
module Linked = Atlas.KeySchedule.ActiveAcceptedStart
module Sem = TLS13.Wire.Semantics
module GECH = TLS13.Wire.Generated.ExtensionClientHello
module GSN = TLS13.Wire.Generated.ServerName
module Lem = TLS13.ConnectionState.Lemmas
module Corr = TLS13.Spec.StateMachine.Correspondence
module B = TLS13.Bytes

#set-options "--fuel 1 --ifuel 1 --z3rlimit 20"

let host_bound : nat = 65535

let start_shape (st:CS.connection_state) :
  Lemma (requires R.connection_state_consistent st) (ensures WSS.client_start_shape st.CS.cs_model) =
  let pred (s:CS.connection_state) = WSS.client_start_shape s.CS.cs_model in
  let one (x y:CS.connection_state) : Lemma (pred x /\ R.connection_state_single_step x y ==> pred y) =
    introduce pred x /\ R.connection_state_single_step x y ==> pred y with
      (eliminate exists (d:CS.connection_delta). CS.legal_connection_delta x d y with
        WSS.lemma_step_model_preserves_client_start_shape x.CS.cs_model d.CS.delta_event y.CS.cs_model) in
  FStar.Classical.forall_intro_2 one;
  RTC.stable_on_closure R.connection_state_single_step pred ()

private let rec found (l:list GECH.extensionClientHello) :
  Lemma (ensures (match Sem.ch_find_server_name l with Some n -> Seq.length n <= host_bound | None -> True))
    (decreases l) =
  match l with
  | [] -> ()
  | GECH.Extension_data_server_name sn :: _ -> ()
  | _ :: tl -> found tl

let named (st:CS.connection_state) :
  Lemma (requires R.connection_state_consistent st /\
      st.CS.cs_model.CS.model_config.CS.config_role == CS.ClientEndpoint /\
      Some? st.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_client_handshake_traffic)
    (ensures B.length st.CS.cs_model.CS.model_config.CS.config_server_name <= host_bound) =
  let h = st.CS.cs_model.CS.model_handshake in
  Lem.lemma_consistent_client_handshake_traffic_slot_shared_secret st;
  Lem.lemma_consistent_shared_secret_stable_client_x25519_projection st;
  assert (Some? h.CS.hs_start /\ Some? h.CS.hs_client_hello);
  start_shape st;
  Linked.reachable st;
  let Some ch = h.CS.hs_client_hello in
  found ch.TLS13.Wire.Generated.ClientHello.extensions
