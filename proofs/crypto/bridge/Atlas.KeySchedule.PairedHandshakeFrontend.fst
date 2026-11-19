module Atlas.KeySchedule.PairedHandshakeFrontend

module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Frontend = Atlas.KeySchedule.PublicHandshakeFrontend
module Adversary = Atlas.KeySchedule.PublicHandshakeAdversary
module Run = Atlas.KeySchedule.AdaptiveFlightExecution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let prefix_entry plan sent remaining after history final_history steps last =
  Atlas.KeySchedule.Encoding.bytes_roundtrip sent

let compatible parse exchange serialize select signing test =
  Frontend.compatible parse exchange serialize (fun client server -> erase (select client server))
    signing (fun _ -> false);
  let one (client server:C.x25519_private)
    : Lemma (Adversary.compatible parse (driver serialize select signing test)
        (DH.encode (exchange.X.public client)) (DH.encode (exchange.X.public server))) =
    DH.roundtrip (exchange.public client);
    DH.roundtrip (exchange.public server);
    assert (Adversary.compatible parse
      (Frontend.driver serialize (fun left right -> erase (select left right)) signing (fun _ -> false))
      (DH.encode (exchange.public client)) (DH.encode (exchange.public server)));
    match select (exchange.public client) (exchange.public server) with
    | Stopped _ -> ()
    | Protected _ _ _ | ProtectedPrefix _ _ _ _ -> () in
  FStar.Classical.forall_intro (fun client -> FStar.Classical.forall_intro (one client))

let correspondence p exchange serialize select signing test client server =
  DH.roundtrip (exchange.public client);
  DH.roundtrip (exchange.public server);
  match select (exchange.public client) (exchange.public server) with
  | Stopped _ -> ()
  | Protected view server_plan client_plan ->
    assert (Adversary.public_result p exchange (driver serialize select signing test) (client,server) ==
      fst (Run.pair_result p exchange
        (Adversary.adapter (protected serialize signing test view server_plan client_plan)) client server))
      by (FStar.Tactics.norm [delta_only [`%Adversary.public_result; `%Adversary.evaluate; `%driver]; iota; zeta];
        FStar.Tactics.smt ());
    Adversary.protected_result p exchange (protected serialize signing test view server_plan client_plan) client server
  | ProtectedPrefix view server_plan client_plan prefix ->
    assert (Adversary.public_result p exchange (driver serialize select signing test) (client,server) ==
      fst (Run.pair_result p exchange
        (Adversary.adapter (protected_prefix serialize signing test view server_plan client_plan prefix)) client server))
      by (FStar.Tactics.norm [delta_only [`%Adversary.public_result; `%Adversary.evaluate; `%driver]; iota; zeta];
        FStar.Tactics.smt ());
    Adversary.protected_result p exchange
      (protected_prefix serialize signing test view server_plan client_plan prefix) client server
