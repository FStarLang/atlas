module Atlas.KeySchedule.HandshakePublicInputs

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHello
module Client = Atlas.KeySchedule.ClientHelloSampling
module Startup = Atlas.KeySchedule.ClientStartupSampling
module ClientAux = Atlas.KeySchedule.ClientStartupAuxiliary
module G = Atlas.KeySchedule.ClientStartupGeneric
module OA = Atlas.KeySchedule.ClientStartupOfferAuxiliary
module ServerAux = Atlas.KeySchedule.ServerHelloAuxiliary
module Public = Atlas.KeySchedule.EntropyPublic
module Refresh = Atlas.KeySchedule.ServerHelloSampling
module Sample = Atlas.KeySchedule.HelloSampling
module Hellos = Atlas.KeySchedule.Hellos
module SHB = TLS13.Wire.Generated.ServerHello_body
module Seq = FStar.Seq
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let client (p256:Client.p256_public_function) (config:CS.connection_config) (value:ClientAux.sample)
  : option Hello.public_inputs =
  if Client.metadata_ready config && value.selected && Some? value.random && Some? value.auxiliary then
    Some (Client.public_inputs config (Some?.v value.random) (p256 (Some?.v value.auxiliary)))
  else None

let receive (p256:Client.p256_public_function) (config:CS.connection_config)
  (next:Client.receive) (value:ClientAux.sample) (key:C.x25519_public) : option bool =
  match client p256 config value with | None -> None | Some input -> next input key

let project (p256:Client.p256_public_function) (config:CS.connection_config)
  (startup:ClientAux.sample) (refresh:ServerAux.sample) (ready:bool)
  (client_key server_key:C.x25519_public) : option Sample.public_view =
  match client p256 config startup,refresh with
  | Some input,Some (random,_) ->
    if not ready || random = SHB.serverHello_body_cst then None
    else Some ({Hellos.client=input; Hellos.server_random=random;
      Hellos.suite=Sample.selected_suite input client_key},client_key,server_key)
  | _,_ -> None

let startup_success (seed:B.bytes_of_len 32{not KEX.client_offers_hybrid}) (value:ClientAux.sample)
  : Lemma ((ClientAux.observed seed value).successful ==
      (value.selected && Some? value.random && Some? value.auxiliary))
  =
  assert ((ClientAux.observed seed value).draws ==
    [{RT.width=32; RT.value=value.random};
     {RT.width=32; RT.value=Public.mask 32 value.selected seed};
     {RT.width=32; RT.value=value.auxiliary}]);
  assert (L.existsb (fun (event:RT.event) -> None? event.value)
    [{RT.width=32; RT.value=value.auxiliary}] == None? value.auxiliary);
  assert (L.existsb (fun (event:RT.event) -> None? event.value)
    [{RT.width=32; RT.value=Public.mask 32 value.selected seed};
     {RT.width=32; RT.value=value.auxiliary}] == (not value.selected || None? value.auxiliary));
  assert (CLH.successful_draws
      [{RT.width=32; RT.value=value.random};
       {RT.width=32; RT.value=Public.mask 32 value.selected seed};
       {RT.width=32; RT.value=value.auxiliary}] ==
      (value.selected && Some? value.random && Some? value.auxiliary))
    by (FStar.Tactics.norm [delta_only [`%CLH.successful_draws; `%L.existsb; `%Public.mask]; iota; zeta];
      FStar.Tactics.smt ())

let client_matches (x:X.functions) (p256:Client.p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (seed:B.bytes_of_len 32) (value:ClientAux.sample)
  : Lemma (
      Some? (client p256 config value) ==
        ((ClientAux.observed seed value).successful && Client.metadata_ready config) /\
      (match client p256 config value with
       | None -> True
       | Some input ->
         Client.sampled_start x p256 config (ClientAux.observed seed value).draws == (input,x.public seed)))
  =
  startup_success seed value;
  if Client.metadata_ready config && value.selected && Some? value.random && Some? value.auxiliary then (
    let start = ClientAux.observed seed value in
    assert (start.draws == [{RT.width=32; RT.value=value.random};
      {RT.width=32; RT.value=Some seed}; {RT.width=32; RT.value=value.auxiliary}]);
    let random,own,auxiliary = Client.seeds start.draws in
    assert (random == Some?.v value.random /\ own == seed /\ auxiliary == Some?.v value.auxiliary)
  )

let receive_matches (x:X.functions) (p256:Client.p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (next:Client.receive) (seed:B.bytes_of_len 32) (value:ClientAux.sample)
  : Lemma (
      Client.receive_callback x p256 config next (ClientAux.observed seed value) ==
      receive p256 config next value (x.public seed))
  =
  client_matches x p256 config seed value;
  match client p256 config value with | None -> () | Some _ -> ()

let partition (random seed:B.bytes_of_len 32) (tail:B.bytes_of_len 64)
  : Lemma (
      CL.raw_slice (B.append random (B.append seed tail)) 0 32 == random /\
      CL.raw_slice (B.append random (B.append seed tail)) 32 64 == seed)
  =
  let material = B.append random (B.append seed tail) in
  Seq.lemma_eq_intro (Seq.slice material 0 32) random;
  Seq.lemma_eq_elim (Seq.slice material 0 32) random;
  Seq.lemma_eq_intro (Seq.slice material 32 64) seed;
  Seq.lemma_eq_elim (Seq.slice material 32 64) seed

let project_matches (x:X.functions) (p256:Client.p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (client_seed server_seed:B.bytes_of_len 32)
  (startup:ClientAux.sample) (refresh:ServerAux.sample) (ready:bool)
  : Lemma (
      Sample.project x p256 config (ClientAux.observed client_seed startup)
        (ServerAux.observed ready server_seed refresh) ==
      project p256 config startup refresh ready (x.public client_seed) (x.public server_seed))
  =
  client_matches x p256 config client_seed startup;
  match client p256 config startup,refresh with
  | Some input,Some (random,tail) ->
    partition random server_seed tail;
    if ready && random <> SHB.serverHello_body_cst then (
      let material = B.append random (B.append server_seed tail) in
      assert (Refresh.successful_material (ServerAux.observed ready server_seed refresh) == material);
      assert (Sample.public_inputs input (x.public client_seed) material ==
        {Hellos.client=input; Hellos.server_random=random;
          Hellos.suite=Sample.selected_suite input (x.public client_seed)})
    )
  | _,_ -> ()

(* ---- Both builds: the public view over [ClientStartupGeneric]. ----
   In the hybrid build the ClientHello also carries the initiator share of
   the hybrid seed [hs]; the classical build ignores [hs]. *)

let offer_ok (value:G.sample) : bool =
  value.OA.selected && Some? value.OA.random && Some? value.OA.auxiliary &&
  (not KEX.client_offers_hybrid || value.OA.hselected)

let hybrid_seed (hs:B.bytes_of_len 96) : option (B.bytes_of_len 96) =
  if KEX.client_offers_hybrid then Some hs else None

let offer_client (x:X.functions) (p256:Client.p256_public_function) (config:CS.connection_config)
  (hs:B.bytes_of_len 96) (value:G.sample) : option Hello.public_inputs =
  if Client.metadata_ready config && offer_ok value then
    Some (Client.offer_inputs config (Some?.v value.OA.random) (p256 (Some?.v value.OA.auxiliary))
      (Client.hybrid_share x (hybrid_seed hs)))
  else None

let offer_receive (x:X.functions) (p256:Client.p256_public_function) (config:CS.connection_config)
  (next:Client.receive) (hs:B.bytes_of_len 96) (value:G.sample) (key:C.x25519_public) : option bool =
  match offer_client x p256 config hs value with | None -> None | Some input -> next input key

let offer_project (x:X.functions) (p256:Client.p256_public_function) (config:CS.connection_config)
  (hs:B.bytes_of_len 96) (startup:G.sample) (refresh:ServerAux.sample) (ready:bool)
  (client_key server_key:C.x25519_public) : option Sample.public_view =
  match offer_client x p256 config hs startup,refresh with
  | Some input,Some (random,_) ->
    if not ready || random = SHB.serverHello_body_cst then None
    else Some ({Hellos.client=input; Hellos.server_random=random;
      Hellos.suite=Sample.selected_suite input client_key},client_key,server_key)
  | _,_ -> None

#push-options "--fuel 6"
let offer_observed (seed:B.bytes_of_len 32) (hs:B.bytes_of_len 96) (value:G.sample)
  : Lemma ((G.observed seed hs value).draws ==
      CLH.startup_draws value.OA.random (Public.mask 32 value.OA.selected seed) value.OA.auxiliary
        (if KEX.client_offers_hybrid then Public.mask 96 value.OA.hselected hs else None) /\
      (G.observed seed hs value).successful == offer_ok value)
  =
  G.observed_draws seed hs value;
  let r = value.OA.random in
  let o = Public.mask 32 value.OA.selected seed in
  let a = value.OA.auxiliary in
  let hy = Public.mask 96 value.OA.hselected hs in
  if KEX.client_offers_hybrid then (
    assert_norm (CLH.startup_draws r o a hy ==
      L.append [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}] [{RT.width=96; RT.value=hy}]);
    assert_norm (L.append [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}]
      [{RT.width=96; RT.value=hy}] ==
      [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}; {RT.width=96; RT.value=hy}]);
    assert (CLH.successful_draws
        [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}; {RT.width=96; RT.value=hy}] ==
      (Some? r && Some? o && Some? a && Some? hy))
      by (FStar.Tactics.norm [delta_only [`%CLH.successful_draws; `%L.existsb]; iota; zeta];
        FStar.Tactics.smt ())
  ) else (
    assert_norm (CLH.startup_draws r o a None ==
      L.append [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}] []);
    assert_norm (L.append [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}] [] ==
      [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}]);
    assert (CLH.successful_draws
        [{RT.width=32; RT.value=r}; {RT.width=32; RT.value=o}; {RT.width=32; RT.value=a}] ==
      (Some? r && Some? o && Some? a))
      by (FStar.Tactics.norm [delta_only [`%CLH.successful_draws; `%L.existsb]; iota; zeta];
        FStar.Tactics.smt ())
  )
#pop-options

let offer_client_matches (x:X.functions) (p256:Client.p256_public_function)
  (config:CS.connection_config) (seed:B.bytes_of_len 32) (hs:B.bytes_of_len 96) (value:G.sample)
  : Lemma (
      Some? (offer_client x p256 config hs value) ==
        ((G.observed seed hs value).successful && Client.metadata_ready config) /\
      (match offer_client x p256 config hs value with
       | None -> True
       | Some input ->
         Client.offer_start x p256 config (G.observed seed hs value).draws == (input,x.public seed)))
  =
  offer_observed seed hs value;
  if Client.metadata_ready config && offer_ok value then (
    let start = G.observed seed hs value in
    let random,own,auxiliary,hybrid = Client.offer_seeds start.draws in
    Client.startup_draws_injective (Some random) (Some own) (Some auxiliary)
      value.OA.random (Public.mask 32 value.OA.selected seed) value.OA.auxiliary
      hybrid (if KEX.client_offers_hybrid then Public.mask 96 value.OA.hselected hs else None);
    assert (hybrid == hybrid_seed hs)
  )

let offer_receive_matches (x:X.functions) (p256:Client.p256_public_function)
  (config:CS.connection_config)
  (next:Client.receive) (seed:B.bytes_of_len 32) (hs:B.bytes_of_len 96) (value:G.sample)
  : Lemma (
      Client.offer_callback x p256 config next (G.observed seed hs value) ==
      offer_receive x p256 config next hs value (x.public seed))
  =
  offer_client_matches x p256 config seed hs value;
  match offer_client x p256 config hs value with | None -> () | Some _ -> ()

let offer_project_matches (x:X.functions) (p256:Client.p256_public_function)
  (config:CS.connection_config)
  (client_seed server_seed:B.bytes_of_len 32) (hs:B.bytes_of_len 96)
  (startup:G.sample) (refresh:ServerAux.sample) (ready:bool)
  : Lemma (
      Sample.offer_project x p256 config (G.observed client_seed hs startup)
        (ServerAux.observed ready server_seed refresh) ==
      offer_project x p256 config hs startup refresh ready (x.public client_seed) (x.public server_seed))
  =
  offer_client_matches x p256 config client_seed hs startup;
  match offer_client x p256 config hs startup,refresh with
  | Some input,Some (random,tail) ->
    partition random server_seed tail;
    if ready && random <> SHB.serverHello_body_cst then (
      let material = B.append random (B.append server_seed tail) in
      assert (Refresh.successful_material (ServerAux.observed ready server_seed refresh) == material);
      assert (Sample.public_inputs input (x.public client_seed) material ==
        {Hellos.client=input; Hellos.server_random=random;
          Hellos.suite=Sample.selected_suite input (x.public client_seed)})
    )
  | _,_ -> ()
