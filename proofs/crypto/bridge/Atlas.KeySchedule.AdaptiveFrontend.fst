module Atlas.KeySchedule.AdaptiveFrontend

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module E = Atlas.KeySchedule.Encoding
module H = Atlas.KeySchedule.Hellos
module F = Atlas.KeySchedule.Finished
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module A = Atlas.KeySchedule.Adaptive
module Client = Atlas.KeySchedule.ClientHello
module Server = Atlas.KeySchedule.ServerHello
module Execution = Atlas.KeySchedule.AdaptiveExecution
module Schedule = Atlas.KeySchedule.NoPSKExecution
module Material = Atlas.KeySchedule.Derivations
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let compatible_output tail_limit parse input hello tail finish observe client server key =
  let prefix = H.raw input client server in
  let encoded = hello (DH.encode client) (DH.encode server) in
  let suffix = E.to_bytes (tail encoded) in
  H.bounded input client server;
  E.bytes_inverse prefix;
  E.bytes_inverse (B.append prefix suffix);
  Client.parseback input.H.client client;
  Server.constructed input.H.server_random server input.H.client.Client.random input.H.suite;
  F.preserves_hellos (16762 + tail_limit) finish
    (Client.message input.H.client client)
    (Server.message input.H.server_random server input.H.client.Client.random input.H.suite)
    suffix key;
  H.parsed input client server Seq.empty;
  Seq.append_empty_r prefix

let compatible p exchange tail_limit parse input hello tail finish observe =
  let d = driver tail_limit hello tail finish observe in
  let law (client server:C.x25519_private)
    : Lemma
        (let x = DH.encode (exchange.X.public client) in
         let y = DH.encode (exchange.X.public server) in
         let shared = DH.shared exchange (DH.encode client) y in
         Schedule.compatible parse x y (d.A.hello x y)
           (Execution.finished p d x y shared)) =
    let x = DH.encode (exchange.X.public client) in
    let y = DH.encode (exchange.X.public server) in
    let shared = DH.shared exchange (DH.encode client) y in
    compatible_output tail_limit parse input hello tail finish observe
      (exchange.X.public client)
      (exchange.X.public server)
      (Material.no_psk p shared (hello x y) []).Material.server_handshake in
  FStar.Classical.forall_intro (fun client -> FStar.Classical.forall_intro (law client))
