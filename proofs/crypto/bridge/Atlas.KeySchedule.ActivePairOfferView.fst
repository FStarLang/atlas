module Atlas.KeySchedule.ActivePairOfferView

module O = Atlas.KeySchedule.ActivePairOfferCursor
module V = Atlas.KeySchedule.ActivePairReaderState
module P = Atlas.KeySchedule.ActivePairReceiveState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Start = Atlas.KeySchedule.ActivePairStartupGame
module K = Atlas.KeySchedule.ActiveClientClock
module N = Atlas.KeySchedule.ActiveHandshake
module DS = TLS13.Impl.Client.Driver.State
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module B = TLS13.Bytes
module T = TLS13.Types
module Bound = TLS13.Impl.ConnectionState.Bounds
module Direct = Atlas.KeySchedule.ActiveDirect

#set-options "--z3rlimit 10"

let sent = function | O.OfferDrain _ | O.Probe _ | O.ReadHello _ -> true | _ -> false
let transcript = function | O.OfferDrain t | O.Probe t | O.ReadHello t -> t | _ -> B.empty
let clock (phase:O.phase) (ticks:pos) = match phase with
  | O.StartupDrain | O.OfferDrain _ -> K.Drain ticks
  | O.ReadBeforeOffer | O.ReadHello _ -> K.Read ticks
  | _ -> K.Tick ticks

let projection (cfg:CS.connection_config) (phase:O.phase) : P.projection =
  let base = P.view (CS.initial cfg) in
  let control = CS.ControlHandshaking (if sent phase then CS.HsClientHelloSent else CS.HsStarted) in
  {base with meta={base.meta with control};transcript=transcript phase}

let prior (cfg:CS.connection_config) (s:O.state) (physical:B.bytes) (ahead:V.pending) : V.result =
  match s with
  | O.Closed -> {pc=K.Stop DS.DriverWorkflowStepFailed;projection=None;physical'=physical;ahead'=ahead}
  | O.Live phase ticks _ ->
    {pc=clock phase ticks;projection=Some (projection cfg phase);physical'=physical;ahead'=ahead}

let hello (phase:O.phase) (offer:CS.handshake_start) (n:nat) =
  sent phase && n <= Bound.max_server_hello_len &&
  B.length (transcript phase) <= Bound.max_transcript_len - Bound.max_server_hello_len &&
  (match offer.start_cipher_suites with | T.TLS_CHACHA20_POLY1305_SHA256::T.TLS_AES_128_GCM_SHA256::_ -> true | _ -> false)

let gate (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint}) (st:CS.connection_state)
  (phase:O.phase) (s:CS.handshake_start) (n:nat) :
  Lemma (requires st.cs_model.model_config == cfg /\ P.view st == projection cfg phase /\
    st.cs_model.model_handshake.hs_server_hello == None /\ st.cs_model.model_handshake.hs_start == Some s)
    (ensures Direct.hello st n == hello phase (Start.erase s) n) =
  match s.start_cipher_suites with | T.TLS_CHACHA20_POLY1305_SHA256::T.TLS_AES_128_GCM_SHA256::_ -> () | _ -> ()

let before (cfg:CS.connection_config) (s:CS.handshake_start) (phase:O.phase{not (sent phase)}) :
  Lemma (P.view (CM.started_handshake_state (CS.initial cfg) s) == projection cfg phase) =
  match phase with | O.StartupDrain | O.OfferWrite | O.ReadBeforeOffer -> ()

let after (cfg:CS.connection_config) (s:CS.handshake_start) (wire:B.bytes)
  (phase:O.phase{sent phase}) :
  Lemma (let st = CM.started_handshake_state (CS.initial cfg) s in
    let post = CM.sent_client_hello_state st (CM.client_hello_of_start s) wire in
    transcript phase == post.cs_model.model_handshake.hs_transcript ==> P.view post == projection cfg phase) =
  match phase with | O.OfferDrain _ | O.Probe _ | O.ReadHello _ -> ()
