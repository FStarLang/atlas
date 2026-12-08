module Atlas.KeySchedule.ActiveEndpointStartup

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Once = Atlas.KeySchedule.ActiveClientOnce
module Replay = Atlas.KeySchedule.ActiveStartupReplay
module Start = Atlas.KeySchedule.ActiveClientStart
module Samp = Atlas.KeySchedule.ClientStartupSampling
module K = Atlas.KeySchedule.ActiveClientClock
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module RNG = Atlas.KeySchedule.RandomTrace
module D = SSProve.Distribution
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module SZ = FStar.SizeT
module R = TLS13.Impl.ConnectionState.Repr
module I = Atlas.KeySchedule.ActiveCredentialScheduler
module L = FStar.List.Tot
module Server = Atlas.KeySchedule.ActiveServerStartupInstance

// Select the public-initializer branch from the local state, not from a
// guess about the peer or the contents of the attacker's pending FIFO.
let select (x:E.local) =
  let cfg = x.conn.cs_model.model_config in
  match x.pc with | E.Client (K.Tick ticks) ->
    cfg.config_role = CS.ClientEndpoint && x.conn = CS.initial cfg &&
    B.length x.physical = 0 && B.length x.ahead = 0
  | _ -> false

let ready (x:E.local{select x /\ not TLS13.KEX.client_offers_hybrid}) :
  Lemma (match x.pc with | E.Client (K.Tick ticks) -> Replay.ready ticks x | _ -> False) =
  let cfg = x.conn.cs_model.model_config in
  let ep = E.initial_client cfg 1sz in
  FStar.Seq.lemma_eq_intro x.physical B.empty; FStar.Seq.lemma_eq_elim x.physical B.empty;
  FStar.Seq.lemma_eq_intro x.ahead B.empty; FStar.Seq.lemma_eq_elim x.ahead B.empty;
  assert (ep.conn == x.conn /\ E.synchronized ep)

private let work_bound (x:E.local) (ticks:pos{Replay.ready ticks x}) (policy:RNG.failure_policy)
  (f:X.functions) (p:H.p256_public_function) (hist:N.rng_history) (n cap work:nat) :
  Lemma (D.supported (E.client_start x policy hist f p n cap) (fun q -> L.length q.attempts <= work)) =
  let pre (out:K.cursor & N.quantum CS.connection_state N.Client n cap) : prop = L.length (snd out).attempts <= work in
  let one (o:Samp.outcome) : Lemma (pre (Start.emit f p x.conn ticks n cap o)) =
    let r,sk,aux = Start.unpack o in match r,sk,aux with | Some _,Some _,Some _ | _,_,_ -> () in
  FStar.Classical.forall_intro one;
  let d = Start.sample policy hist in
  D.supported_all d (fun o -> pre (Start.emit f p x.conn ticks n cap o));
  D.supported_map d (Start.emit f p x.conn ticks n cap) pre;
  let raw = Start.run policy hist f p x.conn ticks n cap in assert (D.supported raw pre);
  let post (q:N.quantum E.local N.Client n cap) : prop = L.length q.attempts <= work in
  D.supported_mono raw pre (fun o -> post (E.retain x #n #cap o));
  D.supported_map raw (E.retain x #n #cap) post

let kernel (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t) (tail:N.kernel E.local)
  (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  N.kernel E.local =
  let init = Init.init fuel time pub in
  let drive (r:N.role) (x:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (law:N.law (N.quantum E.local r (B.length input) cap){D.supported law (fun q -> L.length q.attempts <= work)}) =
    match r as side returns (law:N.law (N.quantum E.local side (B.length input) cap){D.supported law (fun q -> L.length q.attempts <= work)}) with | N.Client ->
      if work > 0 && select x then (
        ready x; let E.Client (K.Tick ticks) = x.pc in
        work_bound x ticks policy f p hist (B.length input) cap work;
        E.client_start x policy hist f p (B.length input) cap)
      else tail.drive N.Client x hist input cap work
    | N.Server ->
      if work > 0 && Server.select x then D.Return (Server.issue x (B.length input) cap)
      else if work > 0 && Server.awaits_hello x then D.Return (Server.probe x (B.length input) cap)
      else tail.drive N.Server x hist input cap work in
  {N.credentials=d;init_client=init.client;init_server=(fun name cred -> init.server name cred.identity cred.verification_point);drive=drive}

let initial (pub:N.public_setup) (d:N.directory) (fuel:SZ.t{SZ.v fuel > 0}) (time:SZ.t) (tail:N.kernel E.local)
  (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let k = kernel pub d fuel time tail policy f p () in
    I.initializes k (Init.init fuel time pub) /\ (forall name. Once.initial_drive k (k.init_client name))) =
  let k = kernel pub d fuel time tail policy f p () in
  let one (name:B.bytes) : Lemma (Once.initial_drive k (k.init_client name)) =
    let cfg = R.configured_connection_config name pub.trust_anchors time in let ep = E.initial_client cfg fuel in
    assert (k.init_client name == ep /\ select ep /\ Replay.ready (SZ.v fuel) ep);
    Once.exact k (SZ.v fuel) ep policy f p in
  FStar.Classical.forall_intro one

module RT = TLS13.Crypto.RandomTrace
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Client = Atlas.KeySchedule.ActiveClientSession

let selected (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t) (tail:N.kernel E.local)
  (policy:RNG.failure_policy) (f:X.functions{X.realizes f}) (p:H.p256_public_function{H.realizes_p256 p})
  (x:E.local{select x /\ not TLS13.KEX.client_offers_hybrid}) (hist:RT.trace) (input net:B.bytes) (cap:nat) (work:pos) :
  Lemma (let k = kernel pub d fuel time tail policy f p () in let pubhist = RT.public_history hist in
    let law = k.drive N.Client x pubhist input cap work in
    Replay.dispatch k N.Client x pubhist input cap work /\ D.supported law (E.startup_action x hist) /\
    D.supported law (fun q -> Client.contract N.Client (E.project x) pubhist input cap work (Proj.quantum E.project q))) =
  let k = kernel pub d fuel time tail policy f p () in let pubhist = RT.public_history hist in let n = B.length input in
  ready x; let E.Client (K.Tick ticks) = x.pc in
  let law = k.drive N.Client x pubhist input cap work in
  assert (law == E.client_start x policy pubhist f p n cap);
  introduce exists (ticks':pos) (ep:E.local{Replay.ready ticks' ep}) (xf:X.functions) (pf:H.p256_public_function)
    (rng:RNG.source) (pol:RNG.failure_policy{RNG.per_call rng pol}) (h:RT.trace).
    x == ep /\ RT.public_history h == pubhist /\ law == E.client_start ep pol pubhist xf pf n cap
  with ticks x f p (RNG.ideal_source policy) policy hist and ();
  E.start_law x policy hist f p net n cap;
  D.supported_mono law (E.startup_action x hist)
    (fun q -> Client.contract N.Client (E.project x) (RT.public_history hist) input cap work (Proj.quantum E.project q))

let server_initial (pub:N.public_setup) (d:N.directory) (fuel:SZ.t{SZ.v fuel > 0}) (time:SZ.t)
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (name:B.bytes)
  (cred:N.credential{B.length cred.identity <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (let k = kernel pub d fuel time tail policy f p () in let x = k.init_server name cred in
    Server.select x /\ (let q = Server.issue x (B.length input) cap in
      k.drive N.Server x hist input cap work == D.Return q /\ E.synchronized q.local' /\
      (forall (src:Atlas.KeySchedule.ActiveAuthBranches.source). x.conn.cs_model.model_config == src.cfg ==>
        Atlas.KeySchedule.ActiveSigningSource.acts src x.conn (Proj.quantum E.project q)))) =
  Server.provisioned fuel cred;
  Server.native (Init.server fuel cred.identity) (B.length input) cap

let server_waiting (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t)
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (x:E.local{Server.awaits_hello x})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (let k = kernel pub d fuel time tail policy f p () in let q = Server.probe x (B.length input) cap in
    k.drive N.Server x hist input cap work == D.Return q /\ E.synchronized q.local' /\
    (forall (src:Atlas.KeySchedule.ActiveAuthBranches.source). x.conn.cs_model.model_config == src.cfg ==>
      Atlas.KeySchedule.ActiveSigningSource.acts src x.conn (Proj.quantum E.project q))) =
  assert (not (Server.select x)); Server.probe_native x (B.length input) cap

(* ---- The kernel for the client offer of either build. ---- *)

module StartOffer = Atlas.KeySchedule.ActiveClientStartOffer

let offer_ready (x:E.local{select x}) :
  Lemma (match x.pc with | E.Client (K.Tick ticks) -> Replay.offer_ready ticks x | _ -> False) =
  let cfg = x.conn.cs_model.model_config in
  let ep = E.initial_client cfg 1sz in
  FStar.Seq.lemma_eq_intro x.physical B.empty; FStar.Seq.lemma_eq_elim x.physical B.empty;
  FStar.Seq.lemma_eq_intro x.ahead B.empty; FStar.Seq.lemma_eq_elim x.ahead B.empty;
  assert (ep.conn == x.conn /\ E.synchronized ep)

private let offer_work_bound (x:E.local) (ticks:pos{Replay.offer_ready ticks x}) (policy:RNG.failure_policy)
  (f:X.functions) (p:H.p256_public_function) (hist:N.rng_history) (n cap work:nat) :
  Lemma (D.supported (E.offer_client_start x policy hist f p n cap) (fun q -> L.length q.attempts <= work)) =
  let pre (out:K.cursor & N.quantum CS.connection_state N.Client n cap) : prop = L.length (snd out).attempts <= work in
  let one (o:Samp.outcome) : Lemma (pre (StartOffer.emit f p x.conn ticks n cap o)) =
    let r,sk,aux,hy = StartOffer.unpack o in
    match r,sk,aux,StartOffer.filler hy with | Some _,Some _,Some _,Some _ | _,_,_,_ -> () in
  FStar.Classical.forall_intro one;
  let d = Start.sample policy hist in
  D.supported_all d (fun o -> pre (StartOffer.emit f p x.conn ticks n cap o));
  D.supported_map d (StartOffer.emit f p x.conn ticks n cap) pre;
  let raw = StartOffer.run policy hist f p x.conn ticks n cap in assert (D.supported raw pre);
  let post (q:N.quantum E.local N.Client n cap) : prop = L.length q.attempts <= work in
  D.supported_mono raw pre (fun o -> post (E.retain x #n #cap o));
  D.supported_map raw (E.retain x #n #cap) post

let offer_kernel (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t) (tail:N.kernel E.local)
  (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function) :
  N.kernel E.local =
  let init = Init.init fuel time pub in
  let drive (r:N.role) (x:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (law:N.law (N.quantum E.local r (B.length input) cap){D.supported law (fun q -> L.length q.attempts <= work)}) =
    match r as side returns (law:N.law (N.quantum E.local side (B.length input) cap){D.supported law (fun q -> L.length q.attempts <= work)}) with | N.Client ->
      if work > 0 && select x then (
        offer_ready x; let E.Client (K.Tick ticks) = x.pc in
        offer_work_bound x ticks policy f p hist (B.length input) cap work;
        E.offer_client_start x policy hist f p (B.length input) cap)
      else tail.drive N.Client x hist input cap work
    | N.Server ->
      if work > 0 && Server.select x then D.Return (Server.issue x (B.length input) cap)
      else if work > 0 && Server.awaits_hello x then D.Return (Server.probe x (B.length input) cap)
      else tail.drive N.Server x hist input cap work in
  {N.credentials=d;init_client=init.client;init_server=(fun name cred -> init.server name cred.identity cred.verification_point);drive=drive}

(* In the classical build the two kernels agree on every drive. *)
let offer_kernel_classical (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t) (tail:N.kernel E.local)
  (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (r:N.role) (x:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat)
  : Lemma (let k = offer_kernel pub d fuel time tail policy f p in let k' = kernel pub d fuel time tail policy f p () in
    k.credentials == k'.credentials /\ k.init_client == k'.init_client /\ k.init_server == k'.init_server /\
    k.drive r x hist input cap work == k'.drive r x hist input cap work) =
  match r with
  | N.Client -> if work > 0 && select x then (ready x; E.offer_client_start_classical x policy hist f p (B.length input) cap)
  | N.Server -> ()

let offer_initial (pub:N.public_setup) (d:N.directory) (fuel:SZ.t{SZ.v fuel > 0}) (time:SZ.t) (tail:N.kernel E.local)
  (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function) :
  Lemma (let k = offer_kernel pub d fuel time tail policy f p in
    I.initializes k (Init.init fuel time pub) /\ (forall name. Once.initial_drive k (k.init_client name))) =
  let k = offer_kernel pub d fuel time tail policy f p in
  let one (name:B.bytes) : Lemma (Once.initial_drive k (k.init_client name)) =
    let cfg = R.configured_connection_config name pub.trust_anchors time in let ep = E.initial_client cfg fuel in
    assert (k.init_client name == ep /\ select ep /\ Replay.offer_ready (SZ.v fuel) ep);
    Once.offer_exact k (SZ.v fuel) ep policy f p in
  FStar.Classical.forall_intro one

let offer_selected (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t) (tail:N.kernel E.local)
  (policy:RNG.failure_policy) (f:X.functions{X.realizes f}) (p:H.p256_public_function{H.realizes_p256 p})
  (x:E.local{select x}) (hist:RT.trace) (input net:B.bytes) (cap:nat) (work:pos) :
  Lemma (let k = offer_kernel pub d fuel time tail policy f p in let pubhist = RT.public_history hist in
    let law = k.drive N.Client x pubhist input cap work in
    Replay.offer_dispatch k N.Client x pubhist input cap work /\ D.supported law (E.startup_action x hist) /\
    D.supported law (fun q -> Client.contract N.Client (E.project x) pubhist input cap work (Proj.quantum E.project q))) =
  let k = offer_kernel pub d fuel time tail policy f p in let pubhist = RT.public_history hist in let n = B.length input in
  offer_ready x; let E.Client (K.Tick ticks) = x.pc in
  let law = k.drive N.Client x pubhist input cap work in
  assert (law == E.offer_client_start x policy pubhist f p n cap);
  introduce exists (ticks':pos) (ep:E.local{Replay.offer_ready ticks' ep}) (xf:X.functions) (pf:H.p256_public_function)
    (rng:RNG.source) (pol:RNG.failure_policy{RNG.per_call rng pol}) (h:RT.trace).
    x == ep /\ RT.public_history h == pubhist /\ law == E.offer_client_start ep pol pubhist xf pf n cap
  with ticks x f p (RNG.ideal_source policy) policy hist and ();
  E.offer_start_law x policy hist f p net n cap;
  D.supported_mono law (E.startup_action x hist)
    (fun q -> Client.contract N.Client (E.project x) (RT.public_history hist) input cap work (Proj.quantum E.project q))

let offer_server_initial (pub:N.public_setup) (d:N.directory) (fuel:SZ.t{SZ.v fuel > 0}) (time:SZ.t)
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function)
  (name:B.bytes)
  (cred:N.credential{B.length cred.identity <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (let k = offer_kernel pub d fuel time tail policy f p in let x = k.init_server name cred in
    Server.select x /\ (let q = Server.issue x (B.length input) cap in
      k.drive N.Server x hist input cap work == D.Return q /\ E.synchronized q.local' /\
      (forall (src:Atlas.KeySchedule.ActiveAuthBranches.source). x.conn.cs_model.model_config == src.cfg ==>
        Atlas.KeySchedule.ActiveSigningSource.acts src x.conn (Proj.quantum E.project q)))) =
  Server.provisioned fuel cred;
  Server.native (Init.server fuel cred.identity) (B.length input) cap

let offer_server_waiting (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t)
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function)
  (x:E.local{Server.awaits_hello x})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (let k = offer_kernel pub d fuel time tail policy f p in let q = Server.probe x (B.length input) cap in
    k.drive N.Server x hist input cap work == D.Return q /\ E.synchronized q.local' /\
    (forall (src:Atlas.KeySchedule.ActiveAuthBranches.source). x.conn.cs_model.model_config == src.cfg ==>
      Atlas.KeySchedule.ActiveSigningSource.acts src x.conn (Proj.quantum E.project q))) =
  assert (not (Server.select x)); Server.probe_native x (B.length input) cap
