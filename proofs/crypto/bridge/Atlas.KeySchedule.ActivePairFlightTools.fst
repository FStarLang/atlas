module Atlas.KeySchedule.ActivePairFlightTools

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module I = Atlas.KeySchedule.ActivePairInterleaving
module Select = Atlas.KeySchedule.ActivePairRefreshSelect
module W = Atlas.KeySchedule.ActivePairWriterState
module S = Atlas.KeySchedule.ActiveSiblingRecords
module G = Atlas.KeySchedule.ActiveFragment
module In = Atlas.KeySchedule.ActiveClientIngress
module Cert = Atlas.KeySchedule.ClientCertificate
module Sig = Atlas.KeySchedule.ClientSignature
module Sign = Atlas.KeySchedule.Signing
module CV = Atlas.KeySchedule.ActivePrefix
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module Flight = Atlas.KeySchedule.ServerFlight
module Check = Atlas.KeySchedule.ActivePairClientChecks
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module Bounds = TLS13.Impl.ConnectionState.Bounds
module R = Atlas.KeySchedule.RandomTrace

module Names = Atlas.KeySchedule.ActiveSessionNames

noeq type material = {client:N.credential; server:N.credential; chain:Flight.chain}

// Look up aliases by their actual start names, not by equality of public points.
let resolve (client:N.sid) (k:N.kernel E.local) (plan:Select.plan) : option material =
  match plan.cut with | I.Ended _ -> None | I.DriveAt w _ _ _ _ ->
  match Names.name N.Client client w.public_log,Names.name N.Server plan.server w.public_log with
  | Some cn,Some sn ->
    (match N.lookup cn k.credentials,N.lookup sn k.credentials,plan.certificate with | Some cc,Some sc,Some chain ->
        if 1 <= B.length chain && B.length chain <= Bounds.max_server_certificate_chain_len
        then Some {client=cc;server=sc;chain} else None
     | _,_,_ -> None)
  | _,_ -> None

let resolved (client:N.sid) (k:N.kernel E.local) (plan:Select.plan)
  (w:N.world E.local{Names.tracks k w}) (offered cap remaining:nat)
  (cc:N.cell E.local{w.at client == Some cc /\ cc.side == N.Client /\ Some? cc.intended})
  (sc:N.cell E.local{w.at plan.server == Some sc /\ sc.side == N.Server})
  (chain:Flight.chain{plan.certificate == Some chain}) :
  Lemma (requires (match plan.cut with | I.DriveAt shadow sid o c r ->
    shadow.public_log == w.public_log /\ sid == plan.server /\ o == offered /\ c == cap /\ r == remaining
    | _ -> False))
    (ensures (match resolve client k plan with | None -> False | Some m ->
      m.chain == chain /\ Some m.client.verification_point == cc.intended /\
      Some m.server.verification_point == sc.intended /\
      (match Names.name N.Client client w.public_log,Names.name N.Server plan.server w.public_log with
       | Some cn,Some sn -> N.lookup cn k.credentials == Some m.client /\ N.lookup sn k.credentials == Some m.server
       | _,_ -> False))) =
  assert (Names.slot k w client /\ Names.slot k w plan.server);
  match Names.name N.Client client w.public_log,Names.name N.Server plan.server w.public_log with
  | Some cn,Some sn -> (match N.lookup cn k.credentials,N.lookup sn k.credentials with | Some _,Some _ -> () | _,_ -> false_elim ())
  | _,_ -> false_elim ()

module Wait = Atlas.KeySchedule.ActivePairRefreshWait

let at_guess (client server:N.sid) (k:N.kernel E.local) (blank:E.local) (w:N.world E.local{Names.tracks k w})
  (cc:N.cell E.local{w.at client == Some cc /\ cc.side == N.Client /\ Some? cc.intended})
  (sc:N.cell E.local{w.at server == Some sc /\ sc.side == N.Server})
  (chain:Flight.chain{Select.certificate sc.local.conn == Some chain})
  (pub:option B.bytes) (policy:R.failure_policy) (offered cap remaining:nat) :
  Lemma (match Select.select client blank pub policy (Wait.Guessed w (Some (N.Drive server offered cap)) remaining) with
    | None -> True | Some plan -> match resolve client k plan with | None -> False | Some m ->
      m.chain == chain /\ Some m.server.verification_point == sc.intended /\ Some m.client.verification_point == cc.intended) =
  match Select.select client blank pub policy (Wait.Guessed w (Some (N.Drive server offered cap)) remaining) with
  | None -> () | Some plan ->
    match sc.local.pc with | E.Server (Atlas.KeySchedule.ActiveServerClock.Tick _) ->
      resolved client k plan w offered cap remaining cc sc chain
    | _ -> false_elim ()

noeq type handlers (alg:C.aead_alg) = {
  parser:G.parser;
  checks:Check.checks;
  opener:nat -> S.operation alg (option Atlas.KeySchedule.ActiveClientRecord.opened);
  writer:W.tools alg
}

let provision (alg:C.aead_alg) (cfg:CS.connection_config) (capacity max_seq:nat) (m:material)
  (policy:R.failure_policy) : GTot (h:handlers alg{
    G.parses 16640 h.parser /\ h.checks.credential == m.client.identity /\
    Cert.realizes Cert.wire_bound Cert.wire_bound cfg.config_server_name cfg.config_trust_store.anchors
      cfg.config_validation_time.seconds_since_epoch capacity h.checks.chain_verifier /\
    Sig.realizes (B.length m.client.identity) 130 CV.signature_limit h.checks.signature_verifier /\
    (forall t. h.checks.cv_input t == CV.input_spec t) /\
    (forall seq. seq <= max_seq ==> h.opener seq == S.open_record alg seq In.capacity) /\
    h.writer == W.provision alg m.chain (Sign.concrete m.server.identity m.server.scalar) policy}) =
  let chain = Cert.concrete Cert.wire_bound Cert.wire_bound cfg.config_server_name cfg.config_trust_store.anchors
    cfg.config_validation_time.seconds_since_epoch capacity in
  let checks:Check.checks = {chain_verifier=chain;credential=m.client.identity;cv_input=CV.concrete_input TB.limit;
    signature_verifier=Sig.concrete (B.length m.client.identity) 130 CV.signature_limit} in
  {parser=G.concrete 16640;checks;opener=S.readers alg max_seq In.capacity;
   writer=W.provision alg m.chain (Sign.concrete m.server.identity m.server.scalar) policy}

let selected (client:N.sid) (k:N.kernel E.local) (plan:Select.plan) (cfg:CS.connection_config)
  (capacity max_seq:nat) (policy:R.failure_policy) :
  GTot (option (handlers (CS.aead_alg_of_cipher_suite plan.header.suite))) =
  match resolve client k plan with | None -> None | Some m ->
    Some (provision (CS.aead_alg_of_cipher_suite plan.header.suite) cfg capacity max_seq m policy)
