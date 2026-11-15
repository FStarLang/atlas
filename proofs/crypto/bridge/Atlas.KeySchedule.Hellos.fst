module Atlas.KeySchedule.Hellos

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module Client = Atlas.KeySchedule.ClientHello
module Server = Atlas.KeySchedule.ServerHello
module E = Atlas.KeySchedule.Encoding
module DH = Atlas.KeySchedule.DH
module F = Atlas.KeySchedule.Finite
module CP = Atlas.KeySchedule.Checkpoints
module L = FStar.List.Tot
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let concrete input =
  let table = F.tabulate2 32 32
    (fun client server ->
      if L.length client = 32 && L.length server = 32 then
        E.from_bytes (raw input (E.to_bytes client) (E.to_bytes server))
      else [])
    [] in
  let f (client server:nat) : TLS.Types.bytes =
    table (E.from_bytes (DH.decode client)) (E.from_bytes (DH.decode server)) in
  let law (client server:C.x25519_public)
    : Lemma (f (DH.encode client) (DH.encode server) ==
        E.from_bytes (raw input client server)) =
    DH.roundtrip client;
    DH.roundtrip server;
    E.bytes_inverse client;
    E.bytes_inverse server in
  FStar.Classical.forall_intro (fun client -> FStar.Classical.forall_intro (law client));
  f

let bounded input client server =
  Client.constructed input.client client;
  Server.length input.server_random server input.client.random input.suite

let parsed input client server tail =
  Client.constructed input.client client;
  Client.parseback input.client client;
  Server.constructed input.server_random server input.client.random input.suite;
  CP.hello_prefix (Client.message input.client client)
    (Server.message input.server_random server input.client.random input.suite) tail

let compatible limit parse input f client server tail =
  let hello = raw input client server in
  parsed input client server Seq.empty;
  Seq.append_empty_r hello;
  parsed input client server tail;
  E.bytes_inverse hello;
  E.bytes_inverse (B.append hello tail)
