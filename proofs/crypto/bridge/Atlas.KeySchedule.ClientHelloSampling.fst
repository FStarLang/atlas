module Atlas.KeySchedule.ClientHelloSampling

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Startup = Atlas.KeySchedule.ClientStartup
module Sampling = Atlas.KeySchedule.ClientStartupSampling
module Hello = Atlas.KeySchedule.ClientHello
module X = Atlas.KeySchedule.X25519
module L = FStar.List.Tot
module Seq = FStar.Seq

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let metadata_ready (config:CS.connection_config) : bool =
  1 <= B.length config.config_server_name && B.length config.config_server_name <= 255 &&
  1 <= L.length config.config_cipher_suites && L.length config.config_cipher_suites <= 16 &&
  1 <= L.length config.config_signature_schemes && L.length config.config_signature_schemes <= 16

let selected_valid (before after:CS.connection_state) (draws:RT.trace)
  : Lemma
      (requires Startup.selected before after draws /\ metadata_ready before.cs_model.model_config)
      (ensures (match after.cs_model.model_handshake.hs_start with
        | Some start -> CM.valid_start start
        | None -> False))
  =
  Startup.selected_frame before after draws;
  reveal_opaque (`%Startup.selected) Startup.selected;
  let start = Some?.v after.cs_model.model_handshake.hs_start in
  assert (CS.start_matches_config before.cs_model.model_config start);
  Seq.lemma_eq_elim start.start_server_name before.cs_model.model_config.config_server_name

private let classical_shape (draws:Sampling.samples Sampling.widths)
  : Lemma
      (requires not KEX.client_offers_hybrid /\ CLH.successful_draws draws)
      (ensures (match draws with
        | [random;own;p256] ->
          random.RT.width == 32 /\ own.RT.width == 32 /\ p256.RT.width == 32 /\
          Some? random.RT.value /\ Some? own.RT.value /\ Some? p256.RT.value
        | _ -> False))
  =
  assert (Sampling.widths == ([32;32;32] <: list nat))
    by (FStar.Tactics.norm [delta_only [`%Sampling.widths; `%L.append]; iota; zeta]; FStar.Tactics.smt ());
  match draws with
  | random::own::p256::rest ->
    assert (L.map (fun event -> event.RT.width) (random::own::p256::rest) ==
      random.RT.width::own.RT.width::p256.RT.width::L.map (fun event -> event.RT.width) rest)
      by (FStar.Tactics.trefl ());
    assert (L.existsb (fun event -> None? event.RT.value) (random::own::p256::rest) ==
      (None? random.RT.value || (None? own.RT.value || (None? p256.RT.value ||
        L.existsb (fun event -> None? event.RT.value) rest))))
      by (FStar.Tactics.norm [delta_only [`%L.existsb]; iota; zeta]; FStar.Tactics.smt ())
  | [] -> false_elim ()
  | [_] -> false_elim ()
  | [one;two] ->
    assert (L.map (fun event -> event.RT.width) [one;two] == [one.RT.width;two.RT.width])
      by (FStar.Tactics.trefl ());
    false_elim ()

let seeds (draws:Sampling.samples Sampling.widths{
    not KEX.client_offers_hybrid /\ CLH.successful_draws draws})
  : Tot (result:(B.bytes_of_len 32 & C.x25519_private & C.p256_private){
      let random,own,p256 = result in
      draws == [{RT.width=32; RT.value=Some random};
                {RT.width=32; RT.value=Some own};
                {RT.width=32; RT.value=Some p256}]})
  =
  classical_shape draws;
  match draws with
  | [random;own;p256] -> Some?.v random.value, Some?.v own.value, Some?.v p256.value
  | _ -> false_elim ()

let public_inputs (config:CS.connection_config{metadata_ready config})
  (random:B.bytes_of_len 32) (p256:C.p256_public) : Hello.public_inputs = {
  Hello.random = random;
  Hello.server_name = config.config_server_name;
  Hello.p256_public = p256;
  Hello.hybrid_offered = false;
  Hello.hybrid_public = CS.start_hybrid_absent;
  Hello.cipher_suites = config.config_cipher_suites;
  Hello.signature_schemes = config.config_signature_schemes
}

let inputs (config:CS.connection_config{metadata_ready config})
  (random:B.bytes_of_len 32) (p256:C.p256_private) : GTot Hello.public_inputs =
  public_inputs config random (C.p256_public_from_private p256)

let public_start (config:CS.connection_config{metadata_ready config})
  (draws:Sampling.samples Sampling.widths{
    not KEX.client_offers_hybrid /\ CLH.successful_draws draws})
  : GTot (Hello.public_inputs & C.x25519_public) =
  let random,own,p256 = seeds draws in
  inputs config random p256, C.x25519_public_from_private own

private let erase_hybrid (start:CS.handshake_start{CM.valid_start start /\ start.start_client_hybrid_private == None})
  : Lemma
      (Hello.message {Hello.of_start start with hybrid_public=CS.start_hybrid_absent}
        start.start_client_key_share_public == CM.client_hello_of_start start)
  =
  Hello.actual start;
  assert_norm (Hello.message
    {Hello.of_start start with hybrid_offered=false; hybrid_public=CS.start_hybrid_absent}
    start.start_client_key_share_public ==
    Hello.message {Hello.of_start start with hybrid_offered=false} start.start_client_key_share_public)

private let start_draws (start:CS.handshake_start)
  : Lemma
      (requires not KEX.client_offers_hybrid)
      (ensures CLH.start_draws start ==
        [{RT.width=32; RT.value=Some start.start_client_random};
         {RT.width=32; RT.value=start.start_client_key_share_private};
         {RT.width=32; RT.value=start.start_client_p256_private}])
  =
  assert (CLH.start_draws start ==
    [{RT.width=32; RT.value=Some start.start_client_random};
     {RT.width=32; RT.value=start.start_client_key_share_private};
     {RT.width=32; RT.value=start.start_client_p256_private}])
    by (FStar.Tactics.norm [delta_only [`%CLH.start_draws; `%CLH.startup_draws; `%L.append];
      iota; zeta]; FStar.Tactics.smt ())

let actual (before after:CS.connection_state) (draws:Sampling.samples Sampling.widths)
  (start:CS.handshake_start{CM.valid_start start})
  : Lemma
      (requires not KEX.client_offers_hybrid /\ Startup.selected before after draws /\
        after.cs_model.model_handshake.hs_start == Some start)
      (ensures metadata_ready before.cs_model.model_config /\ CLH.successful_draws draws /\
        (let input,key = public_start before.cs_model.model_config draws in
         key == start.start_client_key_share_public /\
         Hello.message input key == CM.client_hello_of_start start))
  =
  reveal_opaque (`%Startup.selected) Startup.selected;
  assert (CM.can_start_handshake before start /\ draws == CLH.start_draws start /\
    start.start_client_hybrid_private == None);
  start_draws start;
  let random,own,p256 = seeds draws in
  Seq.lemma_eq_elim start.start_server_name before.cs_model.model_config.config_server_name;
  Seq.lemma_eq_elim start.start_client_p256_public (C.p256_public_from_private p256);
  assert (metadata_ready before.cs_model.model_config);
  erase_hybrid start;
  assert (inputs before.cs_model.model_config random p256 ==
    {Hello.of_start start with hybrid_public=CS.start_hybrid_absent})

let seeds_match (before after:CS.connection_state)
  (draws:Sampling.samples Sampling.widths{not KEX.client_offers_hybrid /\ CLH.successful_draws draws})
  (start:CS.handshake_start)
  : Lemma
      (requires Startup.selected before after draws /\ after.cs_model.model_handshake.hs_start == Some start)
      (ensures (
        let random,own,auxiliary = seeds draws in
        start.start_client_random == random /\
        start.start_client_key_share_private == Some own /\
        start.start_client_p256_private == Some auxiliary))
  =
  reveal_opaque (`%Startup.selected) Startup.selected;
  assert (draws == CLH.start_draws start);
  start_draws start;
  let _,_,_ = seeds draws in
  ()

type p256_public_function = C.p256_private -> C.p256_public

let realizes_p256 (public:p256_public_function) : prop =
  forall seed. public seed == C.p256_public_from_private seed

let sampled_start (x:X.functions) (p256:p256_public_function)
  (config:CS.connection_config{metadata_ready config})
  (draws:Sampling.samples Sampling.widths{
    not KEX.client_offers_hybrid /\ CLH.successful_draws draws})
  : Hello.public_inputs & C.x25519_public =
  let random,own,auxiliary = seeds draws in
  public_inputs config random (p256 auxiliary), x.public own

let sampled_start_realizes (x:X.functions{X.realizes x})
  (p256:p256_public_function{realizes_p256 p256})
  (config:CS.connection_config{metadata_ready config})
  (draws:Sampling.samples Sampling.widths{
    not KEX.client_offers_hybrid /\ CLH.successful_draws draws})
  : Lemma (sampled_start x p256 config draws == public_start config draws)
  =
  let _,own,auxiliary = seeds draws in
  assert (x.public own == C.x25519_public_from_private own);
  assert (p256 auxiliary == C.p256_public_from_private auxiliary)

type receive = Hello.public_inputs -> C.x25519_public -> option bool

let receive_callback (x:X.functions) (p256:p256_public_function)
  (config:CS.connection_config{not KEX.client_offers_hybrid})
  (next:receive) (startup:Sampling.outcome) : option bool =
  if startup.successful && metadata_ready config then
    let input,key = sampled_start x p256 config startup.draws in
    next input key
  else None

let receive_actual (x:X.functions{X.realizes x}) (p256:p256_public_function{realizes_p256 p256})
  (before after:CS.connection_state) (startup:Sampling.outcome) (next:receive)
  (start:CS.handshake_start{CM.valid_start start})
  : Lemma
      (requires not KEX.client_offers_hybrid /\ Startup.selected before after startup.draws /\
        after.cs_model.model_handshake.hs_start == Some start)
      (ensures metadata_ready before.cs_model.model_config /\
        receive_callback x p256 before.cs_model.model_config next startup ==
          next {Hello.of_start start with hybrid_public=CS.start_hybrid_absent}
            start.start_client_key_share_public)
  =
  actual before after startup.draws start;
  sampled_start_realizes x p256 before.cs_model.model_config startup.draws;
  reveal_opaque (`%Startup.selected) Startup.selected;
  start_draws start;
  let random,own,auxiliary = seeds startup.draws in
  Seq.lemma_eq_elim start.start_server_name before.cs_model.model_config.config_server_name;
  Seq.lemma_eq_elim start.start_client_p256_public (C.p256_public_from_private auxiliary)
