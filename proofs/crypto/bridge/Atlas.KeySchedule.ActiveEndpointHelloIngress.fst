module Atlas.KeySchedule.ActiveEndpointHelloIngress

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveEndpointStartup
module Server = Atlas.KeySchedule.ActiveServerStartupInstance
module In = Atlas.KeySchedule.ActiveServerHelloIngress
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module SZ = FStar.SizeT
module B = TLS13.Bytes
module D = SSProve.Distribution
module L = FStar.List.Tot
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module RNG = Atlas.KeySchedule.RandomTrace
module ST = TLS13.Impl.Server.Types
module RT = TLS13.Crypto.RandomTrace
module Refusal = Atlas.KeySchedule.ActiveServerRefreshRefusal

let dispatcher (reader:In.reader) (d:N.directory) (policy:RNG.failure_policy) (tail:N.kernel E.local) : N.kernel E.local =
  let drive (r:N.role) (x:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (law:N.law (N.quantum E.local r (B.length input) cap){D.supported law (fun q -> L.length q.attempts <= work)}) =
    match r as side returns (law:N.law (N.quantum E.local side (B.length input) cap){
      D.supported law (fun q -> L.length q.attempts <= work)}) with
    | N.Server ->
      if work > 0 && In.selected x then D.Return (In.issue reader x input cap)
      else if work > 0 && Refusal.selected d x then Refusal.law policy hist x (B.length input) cap work
      else tail.drive N.Server x hist input cap work
    | N.Client -> tail.drive N.Client x hist input cap work in
  {tail with N.drive=drive}

let kernel (reader:In.reader) (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t)
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) =
  K.kernel pub d fuel time (dispatcher reader d policy tail) policy f p ()

let selected (reader:In.reader) (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t)
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function)
  (_:unit{not TLS13.KEX.client_offers_hybrid})
  (x:E.local{In.selected x /\ ST.server_end_to_end_invariant x.conn})
  (hist:RT.trace) (input net app:B.bytes) (cap:nat) (work:pos) :
  Lemma (E.reads x /\ (let k = kernel reader pub d fuel time tail policy f p () in
    k.drive N.Server x (RT.public_history hist) input cap work ==
      D.Return (E.read x hist input cap reader.width reader.fuel net app))) =
  assert (not (Server.select x) /\ not (Server.awaits_hello x));
  In.native reader x input cap hist net app

let from_initializer (reader:In.reader) (pub:N.public_setup) (d:N.directory) (fuel:SZ.t{SZ.v fuel > 1}) (time:SZ.t)
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (name:B.bytes)
  (cred:N.credential{B.length cred.identity <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len})
  (h0 h1:N.rng_history) (hist:RT.trace) (i0 i1 input:B.bytes) (cap0 cap1 cap:nat) (w0 w1 work:pos)
  (net app:B.bytes) :
  Lemma (let k = kernel reader pub d fuel time tail policy f p () in let x = k.init_server name cred in
    Server.select x /\ (let first = Server.issue x (B.length i0) cap0 in
    k.drive N.Server x h0 i0 cap0 w0 == D.Return first /\ Server.awaits_hello first.local' /\
    (let probe = Server.probe first.local' (B.length i1) cap1 in
    k.drive N.Server first.local' h1 i1 cap1 w1 == D.Return probe /\ E.reads probe.local' /\
    k.drive N.Server probe.local' (RT.public_history hist) input cap work ==
      D.Return (E.read probe.local' hist input cap reader.width reader.fuel net app)))) =
  let tail' = dispatcher reader d policy tail in
  let x = Init.server fuel cred.identity in
  K.server_initial pub d fuel time tail' policy f p () name cred h0 i0 cap0 w0;
  Init.allocation fuel cred;
  let cfg = TLS13.Impl.ConnectionState.Repr.server_connection_config cred.identity cred.identity in
  let ep = E.initial_server cfg fuel in
  let q = Server.issue x (B.length i0) cap0 in Server.next_probe x (B.length i0) cap0;
  let checked = E.server_start ep (B.length i0) cap0 in
  assert (q.local'.conn == checked.local'.conn /\ ST.server_end_to_end_invariant q.local'.conn);
  K.server_waiting pub d fuel time tail' policy f p () q.local' h1 i1 cap1 w1;
  In.ready q.local' (B.length i1) cap1;
  selected reader pub d fuel time tail policy f p () (Server.probe q.local' (B.length i1) cap1).local'
    hist input net app cap work

// A Drive offers only a prefix of this session's FIFO. Receipts charge
// physical reads, not the number of bytes parsed from the read-ahead buffer.
let scheduled (reader:In.reader) (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t)
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (w:N.world E.local) (i:N.sid)
  (cell:N.cell E.local{w.at i == Some cell /\ cell.side == N.Server /\ cell.live /\
    In.selected cell.local /\ ST.server_end_to_end_invariant cell.local.conn})
  (offered cap:nat{cap <= w.output_left /\ w.work_left > 0}) (hist:RT.trace) (net app:B.bytes) :
  Lemma (E.reads cell.local /\ (let k = kernel reader pub d fuel time tail policy f p () in
    let n = min offered (B.length cell.pending) in let work = min b.per_drive w.work_left in
    let q = E.read cell.local hist (B.take n cell.pending) cap reader.width reader.fuel net app in
    let a = N.Drive i offered cap in
    N.step b k w a == N.drive_answer w i cell n cap work a q)) =
  let k = kernel reader pub d fuel time tail policy f p () in
  let n = min offered (B.length cell.pending) in let input = B.take n cell.pending in
  let work = min b.per_drive w.work_left in let q = In.issue reader cell.local input cap in
  let E.Server (Atlas.KeySchedule.ActiveServerClock.Read _) = cell.local.pc in
  assert (not (Server.select cell.local) /\ not (Server.awaits_hello cell.local));
  assert (k.drive N.Server cell.local w.rng input cap work == D.Return q);
  In.native reader cell.local input cap hist net app;
  N.scheduled_drive b k w i cell offered cap

let refused_refresh (reader:In.reader) (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t)
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (f:X.functions) (p:H.p256_public_function)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (w:N.world E.local) (i:N.sid)
  (cell:N.cell E.local{w.at i == Some cell /\ cell.side == N.Server /\ cell.live /\ Refusal.selected d cell.local})
  (offered cap:nat{cap <= w.output_left /\ w.work_left > 0}) :
  Lemma (let k = kernel reader pub d fuel time tail policy f p () in
    let n = min offered (B.length cell.pending) in let work = min b.per_drive w.work_left in
    let a = N.Drive i offered cap in
    N.step b k w a == D.bind (Refusal.law policy w.rng cell.local n cap work) (N.drive_answer w i cell n cap work a)) =
  let k = kernel reader pub d fuel time tail policy f p () in
  let n = min offered (B.length cell.pending) in let input = B.take n cell.pending in
  let work = min b.per_drive w.work_left in
  let E.Server (Atlas.KeySchedule.ActiveServerClock.Tick ticks) = cell.local.pc in
  assert (not (Server.select cell.local) /\ not (Server.awaits_hello cell.local) /\ not (In.selected cell.local));
  assert (k.drive N.Server cell.local w.rng input cap work == Refusal.law policy w.rng cell.local n cap work);
  N.scheduled_drive b k w i cell offered cap
