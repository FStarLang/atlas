module Atlas.KeySchedule.PairedHandshakeSecurity

module Native = Atlas.KeySchedule.PairedHandshakeNative
module Paired = Atlas.KeySchedule.PairedHandshakeProgram
module E = Atlas.KeySchedule.Encoding
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Program = Atlas.KeySchedule.EntropyProgram
module RT = TLS13.Crypto.RandomTrace
module O = SSProve.Oracle
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Peer = Atlas.KeySchedule.PeerHandshakeProgram
module Pair = Atlas.KeySchedule.PairedHandshakeFrontend
module KEX = TLS13.KEX

#set-options "--fuel 1 --ifuel 0 --z3rlimit 10"

private let rec deterministic (#a:Type0) (code:Program.code a) (events:RT.trace) (left right:a)
  : Lemma
      (requires Program.executes code events left /\ Program.executes code events right)
      (ensures left == right)
      (decreases events)
  =
  match code with
  | O.Ret _ -> ()
  | O.Call width next ->
    (match events with
     | first::rest ->
       if first.RT.width = width then deterministic (next first.value) rest left right else false_elim ()
     | [] -> false_elim ())
  | _ -> false_elim ()

let replay p x p256 identity secret r client_serialize serialize fallback base packet
  config template signer f family net write index events =
  let result = Native.actual p x p256 identity secret r client_serialize serialize fallback base packet
    config template signer f family net write index in
  assert (Native.local_policy x p256 r client_serialize fallback base packet result)
    by (FStar.Tactics.norm [delta_only [`%Native.local_policy]; iota; zeta]; FStar.Tactics.smt ());
  FStar.List.Tot.Properties.append_injective r.history r.history events (Handshake.draws result);
  let output = Paired.observe p x p256 r.client_config client_serialize serialize r.client_fuel
    (Some? r.client_last) fallback base packet write index result in
  Some?.v output

let interpret p x p256 identity secret reference client_serialize serialize fallback base packet
  config template signer f family net write index =
  let one (r:Public.execution{not KEX.client_offers_hybrid}) (events:RT.trace) (value:option Pair.observation)
    : Lemma (
        same_public reference r /\ endpoint identity secret r config template net write index /\
        client_law x p256 r client_serialize base packet /\ Peer.whole_history r events /\
        Program.executes (program p x p256 reference client_serialize serialize fallback base packet family net write index)
          events value ==> Native.matches r value) =
    FStar.Classical.impl_intro (fun _ ->
      assert (receive reference client_serialize net == receive r client_serialize net);
      assert (select reference packet family write index == select r packet family write index);
      assert (program p x p256 reference client_serialize serialize fallback base packet family net write index ==
        program p x p256 r client_serialize serialize fallback base packet family net write index);
      let actual = replay p x p256 identity secret r client_serialize serialize fallback base packet
        config template signer f family net write index events in
      deterministic (program p x p256 r client_serialize serialize fallback base packet family net write index)
        events (Some actual) value) in
  FStar.Classical.forall_intro (fun r ->
    FStar.Classical.forall_intro (fun events -> FStar.Classical.forall_intro (one r events)))

let security p parse x p256 identity secret r client_serialize serialize fallback base packet
  config template signer f family net write index events test rng policy limit on_win preprocess
  entry sodh xtr xpd hash endpoint_hash early output_cost =
  let output = replay p x p256 identity secret r client_serialize serialize fallback base packet
    config template signer f family net write index events in
  interpret p x p256 identity secret r client_serialize serialize fallback base packet
    config template signer f family net write index;
  Paired.security p parse x p256 r.client_config client_serialize serialize r.client_fuel (Some? r.client_last)
    (receive r client_serialize net) fallback base packet (select r packet family write index) write index test
    rng policy r.history limit on_win preprocess entry sodh xtr xpd hash endpoint_hash early output_cost;
  output
