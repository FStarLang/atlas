module Atlas.KeySchedule.HelloSerializer

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Client = Atlas.KeySchedule.ClientHelloSampling
module ClientHello = Atlas.KeySchedule.ClientHello
module Clear = Atlas.KeySchedule.CleartextWire
module M = TLS13.Messages
module Sample = Atlas.KeySchedule.HelloSampling
module Hellos = Atlas.KeySchedule.Hellos
module E = Atlas.KeySchedule.Encoding
module Finite = Atlas.KeySchedule.Finite
module L = FStar.List.Tot
module SHB = TLS13.Wire.Generated.ServerHello_body
module X = Atlas.KeySchedule.X25519
module KEX = TLS13.KEX
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Refresh = Atlas.KeySchedule.ServerHelloSampling

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type serializer = Sample.public_view -> TLS.Types.bytes

let realizes (serialize:serializer) (view:Sample.public_view) : prop =
  let input,client,server = view in
  serialize view == E.from_bytes (Hellos.raw input client server)

let canonical (config:CS.connection_config{Client.metadata_ready config}) (view:Sample.public_view) : prop =
  let input,client,_ = view in
  input.client == Client.public_inputs config input.client.random input.client.p256_public /\
  input.suite == Sample.selected_suite input.client client

let projected (x:X.functions) (p256:Client.p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (startup:Startup.outcome) (refresh:Refresh.outcome) (view:Sample.public_view)
  : Lemma
      (requires Sample.project x p256 config startup refresh == Some view)
      (ensures Client.metadata_ready config /\ canonical config view)
  =
  assert (startup.successful /\ Client.metadata_ready config /\ None? refresh.decision);
  let material = Refresh.successful_material refresh in
  let client,key = Client.sampled_start x p256 config startup.draws in
  let _,_,_ = Client.seeds startup.draws in
  assert (view == (Sample.public_inputs client key material, key, Sample.server_share x material))

private let specification (config:CS.connection_config{Client.metadata_ready config})
  (random p256 client server_random server:TLS.Types.bytes) : GTot TLS.Types.bytes =
  if L.length random = 32 && L.length p256 = 65 && L.length client = 32 &&
      L.length server_random = 32 && L.length server = 32 &&
      E.to_bytes server_random <> SHB.serverHello_body_cst then
    let c = Client.public_inputs config (E.to_bytes random) (E.to_bytes p256) in
    let input = {Hellos.client=c; Hellos.server_random=E.to_bytes server_random;
      Hellos.suite=Sample.selected_suite c (E.to_bytes client)} in
    E.from_bytes (Hellos.raw input (E.to_bytes client) (E.to_bytes server))
  else []

let concrete (config:CS.connection_config{Client.metadata_ready config})
  : GTot (serialize:serializer{
      forall (view:Sample.public_view{canonical config view}). realizes serialize view})
  =
  let tail (random p256 client:TLS.Types.bytes)
    : GTot (f:(TLS.Types.bytes -> TLS.Types.bytes -> TLS.Types.bytes){
        forall server_random server.
          L.length server_random <= 32 /\ L.length server <= 32 ==>
          f server_random server == specification config random p256 client server_random server})
    = Finite.tabulate2 32 32 (specification config random p256 client) [] in
  let table = Finite.tabulate3 #(TLS.Types.bytes -> TLS.Types.bytes -> TLS.Types.bytes)
    32 65 32 tail (fun _ _ -> []) in
  let serialize (view:Sample.public_view) : TLS.Types.bytes =
    let input,client,server = view in
    table (E.from_bytes input.client.random) (E.from_bytes input.client.p256_public)
      (E.from_bytes client) (E.from_bytes input.server_random) (E.from_bytes server) in
  let law (view:Sample.public_view{canonical config view})
    : Lemma (realizes serialize view) =
    let input,client,server = view in
    E.bytes_inverse input.client.random;
    E.bytes_inverse input.client.p256_public;
    E.bytes_inverse client;
    E.bytes_inverse input.server_random;
    E.bytes_inverse server;
    let f = tail (E.from_bytes input.client.random) (E.from_bytes input.client.p256_public)
      (E.from_bytes client) in
    assert (table (E.from_bytes input.client.random) (E.from_bytes input.client.p256_public)
      (E.from_bytes client) == f) in
  FStar.Classical.forall_intro law;
  serialize

let agrees (config:CS.connection_config) (serialize:serializer) : prop =
  Client.metadata_ready config ==>
    (forall (view:Sample.public_view{canonical config view}). realizes serialize view)

let for_config (config:CS.connection_config)
  : GTot (serialize:serializer{agrees config serialize}) =
  if Client.metadata_ready config then concrete config else (fun _ -> [])

type client_serializer = ClientHello.public_inputs -> C.x25519_public -> TLS.Types.bytes

let client_realizes (serialize:client_serializer) (input:ClientHello.public_inputs)
  (key:C.x25519_public) : prop =
  serialize input key == E.from_bytes (Clear.packet (M.ClientHello (ClientHello.message input key)))

let client_canonical (config:CS.connection_config{Client.metadata_ready config})
  (input:ClientHello.public_inputs) : prop =
  input == Client.public_inputs config input.random input.p256_public

private let client_specification (config:CS.connection_config{Client.metadata_ready config})
  (random p256 key:TLS.Types.bytes) : GTot TLS.Types.bytes =
  if L.length random = 32 && L.length p256 = 65 && L.length key = 32 then
    let input = Client.public_inputs config (E.to_bytes random) (E.to_bytes p256) in
    E.from_bytes (Clear.packet (M.ClientHello (ClientHello.message input (E.to_bytes key))))
  else []

let client_concrete (config:CS.connection_config{Client.metadata_ready config})
  : GTot (serialize:client_serializer{
      forall (input:ClientHello.public_inputs{client_canonical config input}) key.
        client_realizes serialize input key})
  =
  let table = Finite.tabulate3 32 65 32 (client_specification config) [] in
  let serialize (input:ClientHello.public_inputs) (key:C.x25519_public) : TLS.Types.bytes =
    table (E.from_bytes input.random) (E.from_bytes input.p256_public) (E.from_bytes key) in
  let law (input:ClientHello.public_inputs{client_canonical config input}) (key:C.x25519_public)
    : Lemma (client_realizes serialize input key) =
    E.bytes_inverse input.random;
    E.bytes_inverse input.p256_public;
    E.bytes_inverse key in
  FStar.Classical.forall_intro (fun input -> FStar.Classical.forall_intro (law input));
  serialize

let client_agrees (config:CS.connection_config) (serialize:client_serializer) : prop =
  Client.metadata_ready config ==>
    (forall (input:ClientHello.public_inputs{client_canonical config input}) key.
      client_realizes serialize input key)

let client_for (config:CS.connection_config)
  : GTot (serialize:client_serializer{client_agrees config serialize}) =
  if Client.metadata_ready config then client_concrete config else (fun _ _ -> [])

(* ---- Both builds: the offer of [Client.offer_start] (with the hybrid share in
   the hybrid build, and the absent share in the classical build). ---- *)

let offer_canonical (config:CS.connection_config{Client.metadata_ready config}) (view:Sample.public_view) : prop =
  let input,client,_ = view in
  input.client == Client.offer_inputs config input.client.random input.client.p256_public input.client.hybrid_public /\
  (not KEX.client_offers_hybrid ==> input.client.hybrid_public == CS.start_hybrid_absent) /\
  input.suite == Sample.selected_suite input.client client

let offer_canonical_classical (config:CS.connection_config{Client.metadata_ready config /\ not KEX.client_offers_hybrid})
  (view:Sample.public_view)
  : Lemma (offer_canonical config view <==> canonical config view) =
  let input,_,_ = view in
  assert (Client.offer_inputs config input.client.random input.client.p256_public CS.start_hybrid_absent ==
    Client.public_inputs config input.client.random input.client.p256_public)

let offer_projected (x:X.functions) (p256:Client.p256_public_function)
  (config:CS.connection_config)
  (startup:Startup.outcome) (refresh:Refresh.outcome) (view:Sample.public_view)
  : Lemma
      (requires Sample.offer_project x p256 config startup refresh == Some view)
      (ensures Client.metadata_ready config /\ offer_canonical config view)
  =
  assert (startup.successful /\ Client.metadata_ready config /\ None? refresh.decision);
  let material = Refresh.successful_material refresh in
  let client,key = Client.offer_start x p256 config startup.draws in
  let _,_,_,_ = Client.offer_seeds startup.draws in
  assert (view == (Sample.public_inputs client key material, key, Sample.server_share x material))

private let offer_specification (config:CS.connection_config{Client.metadata_ready config})
  (random p256 hybrid client server_random server:TLS.Types.bytes) : GTot TLS.Types.bytes =
  if L.length random = 32 && L.length p256 = 65 && L.length hybrid = 1216 && L.length client = 32 &&
      L.length server_random = 32 && L.length server = 32 &&
      E.to_bytes server_random <> SHB.serverHello_body_cst then
    let c = Client.offer_inputs config (E.to_bytes random) (E.to_bytes p256) (E.to_bytes hybrid) in
    let input = {Hellos.client=c; Hellos.server_random=E.to_bytes server_random;
      Hellos.suite=Sample.selected_suite c (E.to_bytes client)} in
    E.from_bytes (Hellos.raw input (E.to_bytes client) (E.to_bytes server))
  else []

let offer_concrete (config:CS.connection_config{Client.metadata_ready config})
  : GTot (serialize:serializer{
      forall (view:Sample.public_view{offer_canonical config view}). realizes serialize view})
  =
  let tail (random p256 hybrid:TLS.Types.bytes)
    : GTot (f:(TLS.Types.bytes -> TLS.Types.bytes -> TLS.Types.bytes -> TLS.Types.bytes){
        forall client server_random server.
          L.length client <= 32 /\ L.length server_random <= 32 /\ L.length server <= 32 ==>
          f client server_random server == offer_specification config random p256 hybrid client server_random server})
    = Finite.tabulate3 32 32 32 (offer_specification config random p256 hybrid) [] in
  let table = Finite.tabulate3 #(TLS.Types.bytes -> TLS.Types.bytes -> TLS.Types.bytes -> TLS.Types.bytes)
    32 65 1216 tail (fun _ _ _ -> []) in
  let serialize (view:Sample.public_view) : TLS.Types.bytes =
    let input,client,server = view in
    table (E.from_bytes input.client.random) (E.from_bytes input.client.p256_public)
      (E.from_bytes input.client.hybrid_public)
      (E.from_bytes client) (E.from_bytes input.server_random) (E.from_bytes server) in
  let law (view:Sample.public_view{offer_canonical config view})
    : Lemma (realizes serialize view) =
    let input,client,server = view in
    E.bytes_inverse input.client.random;
    E.bytes_inverse input.client.p256_public;
    E.bytes_inverse input.client.hybrid_public;
    E.bytes_inverse client;
    E.bytes_inverse input.server_random;
    E.bytes_inverse server;
    let f = tail (E.from_bytes input.client.random) (E.from_bytes input.client.p256_public)
      (E.from_bytes input.client.hybrid_public) in
    assert (table (E.from_bytes input.client.random) (E.from_bytes input.client.p256_public)
      (E.from_bytes input.client.hybrid_public) == f) in
  FStar.Classical.forall_intro law;
  serialize

let offer_agrees (config:CS.connection_config) (serialize:serializer) : prop =
  Client.metadata_ready config ==>
    (forall (view:Sample.public_view{offer_canonical config view}). realizes serialize view)

let offer_for_config (config:CS.connection_config)
  : GTot (serialize:serializer{offer_agrees config serialize}) =
  if Client.metadata_ready config then offer_concrete config else (fun _ -> [])

let offer_agrees_classical (config:CS.connection_config{not KEX.client_offers_hybrid}) (serialize:serializer)
  : Lemma (offer_agrees config serialize <==> agrees config serialize) =
  if Client.metadata_ready config then
    FStar.Classical.forall_intro (offer_canonical_classical config)

let client_offer_canonical (config:CS.connection_config{Client.metadata_ready config})
  (input:ClientHello.public_inputs) : prop =
  input == Client.offer_inputs config input.random input.p256_public input.hybrid_public /\
  (not KEX.client_offers_hybrid ==> input.hybrid_public == CS.start_hybrid_absent)

let client_offer_canonical_classical (config:CS.connection_config{Client.metadata_ready config /\ not KEX.client_offers_hybrid})
  (input:ClientHello.public_inputs)
  : Lemma (client_offer_canonical config input <==> client_canonical config input) =
  assert (Client.offer_inputs config input.random input.p256_public CS.start_hybrid_absent ==
    Client.public_inputs config input.random input.p256_public)

private let client_offer_specification (config:CS.connection_config{Client.metadata_ready config})
  (random p256 hybrid key:TLS.Types.bytes) : GTot TLS.Types.bytes =
  if L.length random = 32 && L.length p256 = 65 && L.length hybrid = 1216 && L.length key = 32 then
    let input = Client.offer_inputs config (E.to_bytes random) (E.to_bytes p256) (E.to_bytes hybrid) in
    E.from_bytes (Clear.packet (M.ClientHello (ClientHello.message input (E.to_bytes key))))
  else []

let client_offer_concrete (config:CS.connection_config{Client.metadata_ready config})
  : GTot (serialize:client_serializer{
      forall (input:ClientHello.public_inputs{client_offer_canonical config input}) key.
        client_realizes serialize input key})
  =
  let tail (random p256 hybrid:TLS.Types.bytes)
    : GTot (f:(TLS.Types.bytes -> TLS.Types.bytes){
        forall key. L.length key <= 32 ==> f key == client_offer_specification config random p256 hybrid key})
    = Finite.tabulate 32 (client_offer_specification config random p256 hybrid) [] in
  let table = Finite.tabulate3 #(TLS.Types.bytes -> TLS.Types.bytes) 32 65 1216 tail (fun _ -> []) in
  let serialize (input:ClientHello.public_inputs) (key:C.x25519_public) : TLS.Types.bytes =
    table (E.from_bytes input.random) (E.from_bytes input.p256_public) (E.from_bytes input.hybrid_public)
      (E.from_bytes key) in
  let law (input:ClientHello.public_inputs{client_offer_canonical config input}) (key:C.x25519_public)
    : Lemma (client_realizes serialize input key) =
    E.bytes_inverse input.random;
    E.bytes_inverse input.p256_public;
    E.bytes_inverse input.hybrid_public;
    E.bytes_inverse key;
    let f = tail (E.from_bytes input.random) (E.from_bytes input.p256_public) (E.from_bytes input.hybrid_public) in
    assert (table (E.from_bytes input.random) (E.from_bytes input.p256_public) (E.from_bytes input.hybrid_public) == f) in
  FStar.Classical.forall_intro (fun input -> FStar.Classical.forall_intro (law input));
  serialize

let client_offer_agrees (config:CS.connection_config) (serialize:client_serializer) : prop =
  Client.metadata_ready config ==>
    (forall (input:ClientHello.public_inputs{client_offer_canonical config input}) key.
      client_realizes serialize input key)

let client_offer_for (config:CS.connection_config)
  : GTot (serialize:client_serializer{client_offer_agrees config serialize}) =
  if Client.metadata_ready config then client_offer_concrete config else (fun _ _ -> [])

let client_offer_agrees_classical (config:CS.connection_config{not KEX.client_offers_hybrid})
  (serialize:client_serializer)
  : Lemma (client_offer_agrees config serialize <==> client_agrees config serialize) =
  if Client.metadata_ready config then
    FStar.Classical.forall_intro (client_offer_canonical_classical config)
