module Atlas.KeySchedule.ActiveClassicalPreplay

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module F = Atlas.KeySchedule.ActiveClassicalFlight
module A = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Pre = Atlas.KeySchedule.ActivePreplay
module M = Atlas.KeySchedule.ActiveMixedRefresh
module R = Atlas.KeySchedule.ActiveRefreshProgram
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Refusal = Atlas.KeySchedule.ActiveServerRefreshRefusal
module RNG = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module SZ = FStar.SizeT
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module D = SSProve.Distribution
module SS = Atlas.KeySchedule.ActiveServerStartupInstance
module In = Atlas.KeySchedule.ActiveServerHelloIngress
module Hybrid = Atlas.KeySchedule.ActiveHybridServerFlight
module Once = Atlas.KeySchedule.ActiveRefreshOnce

let refresh (k:N.kernel E.local) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap work:nat) =
  Pre.dispatch k ep h input cap work /\ D.supported (k.drive N.Server ep h input cap work) Once.live

private let dispatch_draw (k:N.kernel E.local) (src:Auth.source) (ticks:pos) (ep:M.endpoint src ticks)
  (h:N.rng_history) (input:B.bytes) (cap work:nat)
  (run:R.draw -> Tot (N.quantum E.local N.Server (B.length input) cap))
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RT.trace) :
  Lemma (requires RT.public_history hist == h /\ (forall v. run v == M.issue src ticks ep (B.length input) cap v) /\
    k.drive N.Server ep h input cap work == R.draw_law run rng policy hist)
    (ensures Pre.dispatch k ep h input cap work) =
  let av = B.length input in
  introduce exists (source:Auth.source) (t:pos) (local:M.endpoint source t)
    (replay:R.draw -> Tot (N.quantum E.local N.Server av cap)) (random:RNG.source)
    (p:RNG.failure_policy{RNG.per_call random p}) (trace:RT.trace).
    ep == local /\ (forall v. replay v == M.issue source t local av cap v) /\
    RT.public_history trace == h /\ k.drive N.Server ep h input cap work == R.draw_law replay random p trace
  with src ticks ep run rng policy hist and ()

let equal_draw (d:N.directory) (f:F.functions) (x:X.functions{X.realizes x}) (p:H.p256_public_function{H.realizes_p256 p})
  (src:Auth.source) (ticks:pos) (ep:M.endpoint src ticks{F.selected d ep}) (av cap:nat) (v:R.draw) :
  Lemma (F.emit d f x p ep av cap v == M.issue src ticks ep av cap v) =
  let pc,base = F.result d f x p ep.conn ticks av cap v in
  let q = M.issue src ticks ep av cap v in
  (match Atlas.KeySchedule.ActiveServerRefreshStop.reason ep.conn v with
   | Some why -> (match v with | None -> () | Some b ->
       if TLS13.ConnectionLog.raw_slice b 0 32 = TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst then () else ())
   | None -> (match q.local'.pc with | E.Server _ -> () | _ -> false_elim ()))

private let sampled_live (src:Auth.source) (ticks:pos) (ep:M.endpoint src ticks) (av cap:nat)
  (run:R.draw -> Tot (N.quantum E.local N.Server av cap))
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RT.trace) :
  Lemma (requires forall v. run v == M.issue src ticks ep av cap v)
    (ensures D.supported (R.draw_law run rng policy hist) Once.live) =
  assert (D.supported (R.draw_law run rng policy hist) Once.live) by
    (FStar.Tactics.norm [delta_only [`%R.draw_law]];
     FStar.Tactics.apply_lemma (quote (Once.sampled src ticks ep av cap run)))

private let classical_law (d:N.directory) (f:F.functions) (x:X.functions) (p:H.p256_public_function)
  (ep:E.local{F.selected d ep}) (av cap work:nat) (policy:RNG.failure_policy) (h:N.rng_history)
  (hist:RT.trace{RT.public_history hist == h}) :
  Lemma (F.law d f x p policy h ep av cap work ==
    R.draw_law (F.emit d f x p ep av cap) (RNG.ideal_source policy) policy hist) =
  assert (RNG.ideal_source policy hist 128 == Atlas.KeySchedule.Entropy.attempt 128 (policy h 128));
  assert (F.law d f x p policy h ep av cap work ==
    R.draw_law (F.emit d f x p ep av cap) (RNG.ideal_source policy) policy hist) by
    (FStar.Tactics.norm [delta_only [`%F.law; `%F.mapped; `%R.draw_law]];
     FStar.Tactics.grewrite (quote (RNG.ideal_source policy hist 128))
       (quote (Atlas.KeySchedule.Entropy.attempt 128 (policy h 128))); FStar.Tactics.trefl ())

let dispatch_law (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t)
  (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (ep:E.local{F.selected (A.directory bs) ep}) (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((EP.kernel s bs f fuel tail ()).drive N.Server ep h input cap work ==
    R.draw_law (F.emit (A.directory bs) f.hello f.x f.p256 ep (B.length input) cap)
      (RNG.ideal_source f.policy) f.policy (Atlas.KeySchedule.ActiveClientStart.representative h)) =
  let d = A.directory bs in let av = B.length input in
  assert (not (SS.select ep) /\ not (SS.awaits_hello ep) /\ not (In.selected ep));
  if Refusal.selected d ep then Refusal.not_ready d ep.conn;
  assert ((EP.kernel s bs f fuel tail ()).drive N.Server ep h input cap work ==
    F.law d f.hello f.x f.p256 f.policy h ep av cap work);
  classical_law d f.hello f.x f.p256 ep av cap work f.policy h (Atlas.KeySchedule.ActiveClientStart.representative h)

let selected_law (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t)
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (src:Auth.source) (ticks:pos) (ep:M.endpoint src ticks{F.selected (A.directory bs) ep})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (let run = F.emit (A.directory bs) f.hello f.x f.p256 ep (B.length input) cap in
    let hist = Atlas.KeySchedule.ActiveClientStart.representative h in
    (forall v. run v == M.issue src ticks ep (B.length input) cap v) /\
    (EP.kernel s bs f fuel tail ()).drive N.Server ep h input cap work ==
      R.draw_law run (RNG.ideal_source f.policy) f.policy hist) =
  let d = A.directory bs in let av = B.length input in
  dispatch_law s bs f fuel tail () ep h input cap work;
  FStar.Classical.forall_intro (equal_draw d f.hello f.x f.p256 src ticks ep av cap)

let sampled (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t)
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (src:Auth.source) (ticks:pos) (ep:M.endpoint src ticks{F.selected (A.directory bs) ep})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (refresh (EP.kernel s bs f fuel tail ()) ep h input cap work) =
  selected_law s bs f fuel tail () src ticks ep h input cap work;
  let k = EP.kernel s bs f fuel tail () in let av = B.length input in
  let hist = Atlas.KeySchedule.ActiveClientStart.representative h in
  let rng = RNG.ideal_source f.policy in let run = F.emit (A.directory bs) f.hello f.x f.p256 ep av cap in
  sampled_live src ticks ep av cap run rng f.policy hist;
  dispatch_draw k src ticks ep h input cap work run rng f.policy hist

let refusal (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:E.local{Refusal.selected (A.directory bs) ep})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (refresh (EP.kernel s bs f fuel tail ()) ep h input cap work) =
  let av = B.length input in let k = EP.kernel s bs f fuel tail () in
  let law = Refusal.law f.policy h ep av cap work in
  assert (not (SS.select ep) /\ not (SS.awaits_hello ep) /\ not (In.selected ep));
  assert (k.drive N.Server ep h input cap work == law);
  Refusal.unchanged f.policy h ep av cap work;
  Refusal.stopped f.policy h ep av cap work;
  D.supported_mono law (fun q -> q.outcome == N.Failure) Once.live;
  D.supported_mono law (fun q -> q.local'.conn == ep.conn) (Pre.result ep)

private let hybrid_law (d:N.directory) (f:Hybrid.functions) (ep:E.local{Hybrid.selected d ep})
  (av cap work:nat) (policy:RNG.failure_policy) (h:N.rng_history) (hist:RT.trace{RT.public_history hist == h}) :
  Lemma (Hybrid.law d f policy h ep av cap work ==
    R.draw_law (Hybrid.emit d f ep av cap) (RNG.ideal_source policy) policy hist) =
  assert (RNG.ideal_source policy hist 128 == Atlas.KeySchedule.Entropy.attempt 128 (policy h 128));
  assert (Hybrid.law d f policy h ep av cap work ==
    R.draw_law (Hybrid.emit d f ep av cap) (RNG.ideal_source policy) policy hist) by
    (FStar.Tactics.norm [delta_only [`%Hybrid.law; `%R.draw_law]];
     FStar.Tactics.grewrite (quote (RNG.ideal_source policy hist 128))
       (quote (Atlas.KeySchedule.Entropy.attempt 128 (policy h 128))); FStar.Tactics.trefl ())

let hybrid (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t) (tail:N.kernel E.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (src:Auth.source) (ticks:pos) (ep:M.endpoint src ticks{Hybrid.selected (A.directory bs) ep})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (refresh (EP.kernel s bs f fuel tail ()) ep h input cap work) =
  let d = A.directory bs in let av = B.length input in let k = EP.kernel s bs f fuel tail () in
  let hist = Atlas.KeySchedule.ActiveClientStart.representative h in let rng = RNG.ideal_source f.policy in
  assert (not (SS.select ep) /\ not (SS.awaits_hello ep) /\ not (In.selected ep) /\ not (F.selected d ep));
  if Refusal.selected d ep then Refusal.not_ready d ep.conn;
  let law = Hybrid.law d f.hybrid f.policy h ep av cap work in
  assert (k.drive N.Server ep h input cap work == law);
  let run = Hybrid.emit d f.hybrid ep av cap in let target = R.draw_law run rng f.policy hist in
  hybrid_law d f.hybrid ep av cap work f.policy h hist;
  FStar.Classical.forall_intro (Hybrid.native d f.hybrid src ticks ep av cap);
  sampled_live src ticks ep av cap run rng f.policy hist;
  assert (k.drive N.Server ep h input cap work == target);
  dispatch_draw k src ticks ep h input cap work run rng f.policy hist

module Flight = Atlas.KeySchedule.ActiveEndpointClassicalFlight
module Read = Atlas.KeySchedule.ActiveReadSchedule
module Hello = Atlas.KeySchedule.ActiveServerHelloRead
module Enc = Atlas.KeySchedule.Encoding
module ST = TLS13.Impl.Server.Types
module Repr = TLS13.Impl.ConnectionState.Repr
module Msg = TLS13.Messages
module Clock = Atlas.KeySchedule.ActiveServerClock

let after_hello (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t)
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (src:Auth.source{Refusal.registered (A.directory bs) src.cred.identity /\
    src.cfg == Repr.server_connection_config src.cred.identity src.cred.identity})
  (ep:E.local{In.selected ep /\ ST.server_end_to_end_invariant ep.conn /\ ep.conn.cs_model.model_config == src.cfg})
  (input:B.bytes) (cap consumed:nat) (ch:TLS13.Wire.Generated.ClientHello.clientHello)
  (h next_h:N.rng_history) (next_input:B.bytes) (next_cap:nat) (work next_work:pos) :
  Lemma (requires (let r = Read.receive input ep.physical ep.ahead Hello.capacity (SZ.v f.reader.fuel) f.reader.width in
    r.left > 0 /\ consumed <= B.length r.buffered /\ Hello.dispatch f.reader.decode (Hello.ready ep.conn) (Enc.from_bytes r.buffered)
      == (ST.StepOk,consumed,Some (Msg.TlsHandshake (Msg.ClientHello ch)))) /\
    None? ep.conn.cs_model.model_handshake.hs_server_selection /\ None? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret)
    (ensures (let k = EP.kernel s bs f fuel tail () in let q = In.issue f.reader ep input cap in
      k.drive N.Server ep h input cap work == D.Return q /\
      (q.outcome == N.Failure \/ refresh k q.local' next_h next_input next_cap next_work))) =
  let d = A.directory bs in let id = src.cred.identity in let q = In.issue f.reader ep input cap in
  assert (not (SS.select ep) /\ not (SS.awaits_hello ep));
  In.native f.reader ep input cap [] B.empty B.empty;
  if Refusal.incompatible d ch id then (
    Refusal.ingress d f.reader ep input cap consumed ch;
    let E.Server (Clock.Read ticks) = ep.pc in
    if ticks <> 1 then refusal s bs f fuel tail () q.local' next_h next_input next_cap next_work)
  else (
    Flight.classify d f.reader ep id input cap consumed ch;
    if q.outcome <> N.Failure then (
      let is_hybrid = TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight q.local'.conn in
      let E.Server (Clock.Tick ticks) = q.local'.pc in
      if is_hybrid then hybrid s bs f fuel tail () src ticks q.local' next_h next_input next_cap next_work
      else sampled s bs f fuel tail () src ticks q.local' next_h next_input next_cap next_work))

module CS = TLS13.Spec.StateMachine
module Tr = Atlas.KeySchedule.ActiveServerHelloTransition

let waiting (src:Auth.source) (ep:E.local) =
  SS.awaits_hello ep /\ ST.server_end_to_end_invariant ep.conn /\ ep.conn.cs_model.model_config == src.cfg /\
  None? ep.conn.cs_model.model_handshake.hs_server_selection /\ None? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret

private let continuing (t:pos) (st:CS.connection_state{st.cs_model.model_control == CS.ControlHandshaking CS.HsAwaitingClientHello}) :
  Lemma (E.status (E.Server (Clock.boundary (t-1) st)) <> N.Failure ==>
    t > 1 /\ Clock.boundary (t-1) st == Clock.Tick (t-1)) =
  if t = 1 then () else ()

let all_inputs (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t)
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (src:Auth.source{Refusal.registered (A.directory bs) src.cred.identity /\
    src.cfg == Repr.server_connection_config src.cred.identity src.cred.identity})
  (ep:E.local{In.selected ep /\ ST.server_end_to_end_invariant ep.conn /\ ep.conn.cs_model.model_config == src.cfg /\
    None? ep.conn.cs_model.model_handshake.hs_server_selection /\ None? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret})
  (input:B.bytes) (cap:nat) (h next_h:N.rng_history) (next_input:B.bytes) (next_cap:nat) (work next_work:pos) :
  Lemma (let k = EP.kernel s bs f fuel tail () in let q = In.issue f.reader ep input cap in
    k.drive N.Server ep h input cap work == D.Return q /\
    (q.outcome <> N.Failure ==> (if q.local'.conn.cs_model.model_control = CS.ControlHandshaking CS.HsClientHelloReceived then
      refresh k q.local' next_h next_input next_cap next_work else waiting src q.local'))) =
  let q = In.issue f.reader ep input cap in
  let E.Server (Clock.Read ticks) = ep.pc in assert (not (SS.select ep) /\ not (SS.awaits_hello ep));
  In.native f.reader ep input cap [] B.empty B.empty;
  let r = Read.receive input ep.physical ep.ahead Hello.capacity (SZ.v f.reader.fuel) f.reader.width in
  if r.left > 0 then (
    let wire = r.buffered in let status,count,msg = Hello.dispatch f.reader.decode (Hello.ready ep.conn) (Enc.from_bytes wire) in
    let code,used,after = Tr.step f.reader.decode f.reader.encode ep.conn wire in
    assert (q.local'.conn == after /\ code == status);
    if status <> ST.StepOk then assert (q.outcome == N.Failure)
    else (
      assert (q.local'.pc == E.Server (Clock.boundary (ticks-1) after));
      (if count > B.length wire then assert (after == ep.conn)
      else match msg with
      | Some (Msg.TlsHandshake (Msg.ClientHello ch)) ->
        after_hello s bs f fuel tail () src ep input cap count ch h next_h next_input next_cap work next_work
      | Some (Msg.TlsHandshake _) | Some Msg.TlsChangeCipherSpec | Some _ | None ->
        assert (after.cs_model.model_control == ep.conn.cs_model.model_control));
      if q.outcome <> N.Failure && after.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloReceived then (
        (match msg with | Some Msg.TlsChangeCipherSpec | _ -> ());
        assert (after.cs_model.model_control == CS.ControlHandshaking CS.HsAwaitingClientHello);
        continuing ticks after;
        assert (q.local'.pc == E.Server (Clock.Tick (ticks-1)));
        assert (SS.awaits_hello q.local'))))
  else (
    let nonpos (a:nat{not (a > 0)}) : Lemma (a == 0) = () in
    nonpos r.left; assert (q.outcome == N.Failure))

module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module Server = Atlas.KeySchedule.ActiveServerFlightLaw

private let rec lookup_leaf (d:N.directory) (name:B.bytes) (cred:N.credential{N.lookup name d == Some cred}) :
  Lemma (Refusal.registered d cred.identity) (decreases d) =
  match d with | [] -> false_elim () | (nm,c)::tl ->
    if nm <> name && c.identity <> cred.identity then lookup_leaf tl name cred

let from_allocation (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t{SZ.v fuel > 1})
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (name:B.bytes) (cred:N.credential{N.lookup name (A.directory bs) == Some cred /\
    B.length cred.identity <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len})
  (h0 h1 h2 h3:N.rng_history) (i0 i1 i2 i3:B.bytes) (c0 c1 c2 c3:nat) (w0 w1 w2 w3:pos) :
  Lemma (let k = EP.kernel s bs f fuel tail () in let ep = k.init_server name cred in
    SS.select ep /\ (let start = SS.issue ep (B.length i0) c0 in
    k.drive N.Server ep h0 i0 c0 w0 == D.Return start /\ SS.awaits_hello start.local' /\
    (let probe = SS.probe start.local' (B.length i1) c1 in
    k.drive N.Server start.local' h1 i1 c1 w1 == D.Return probe /\ In.selected probe.local' /\
    (let read = In.issue f.reader probe.local' i2 c2 in k.drive N.Server probe.local' h2 i2 c2 w2 == D.Return read /\
    (read.outcome <> N.Failure /\ read.local'.conn.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived ==>
      Pre.dispatch k read.local' h3 i3 c3 w3))))) =
  let k = EP.kernel s bs f fuel tail () in let d = A.directory bs in let cfg = Repr.server_connection_config cred.identity cred.identity in
  let b = A.registered s bs name cred in let src = Server.source s b cfg in lookup_leaf d name cred;
  let rest = EP.rest s bs f tail in Init.allocation fuel cred;
  Startup.server_initial pub d fuel time rest f.policy f.x f.p256 () name cred h0 i0 c0 w0;
  let ep = k.init_server name cred in let start = SS.issue ep (B.length i0) c0 in
  SS.next_probe ep (B.length i0) c0;
  Startup.server_waiting pub d fuel time rest f.policy f.x f.p256 () start.local' h1 i1 c1 w1;
  In.ready start.local' (B.length i1) c1;
  let probe = SS.probe start.local' (B.length i1) c1 in
  let native = E.server_start (E.initial_server cfg fuel) (B.length i0) c0 in
  assert (start.local'.conn == native.local'.conn /\ ST.server_end_to_end_invariant probe.local'.conn);
  all_inputs s bs f fuel tail () src probe.local' i2 c2 h2 h3 i3 c3 w2 w3

module Cut = Atlas.KeySchedule.ActiveCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Birth = Atlas.KeySchedule.ActiveSessionStart
module Chron = Atlas.KeySchedule.ActiveChronology

let received (ep:E.local) =
  ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived

let rec before_refresh (sid:N.sid) (past:list (Cut.tick E.local)) : prop =
  match past with
  | [] -> True
  | Cut.Quiet _::tl -> before_refresh sid tl
  | Cut.Ran j c _ _ _ _::tl -> (sid == j ==> ~ (received c.local)) /\ before_refresh sid tl

let reading (src:Auth.source) (ep:E.local) =
  In.selected ep /\ ST.server_end_to_end_invariant ep.conn /\ ep.conn.cs_model.model_config == src.cfg /\
  None? ep.conn.cs_model.model_handshake.hs_server_selection /\ None? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret

let provisioned (d:N.directory) (src:Auth.source) =
  Refusal.registered d src.cred.identity /\ src.cfg == Repr.server_connection_config src.cred.identity src.cred.identity

let prefix_state (k:N.kernel E.local) (ep:E.local) =
  (exists name cred. N.lookup name k.credentials == Some cred /\ ep == k.init_server name cred) \/
  (exists (src:Auth.source). provisioned k.credentials src /\ (waiting src ep \/ reading src ep)) \/
  (received ep /\ (forall h input cap (work:pos). refresh k ep h input cap work))

let bounded_directory (d:N.directory) =
  forall name (cred:N.credential). N.lookup name d == Some cred ==> B.length cred.identity <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len

private let prefix_step (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s){bounded_directory (A.directory bs)}) (f:EP.parameters pub time n) (fuel:SZ.t{SZ.v fuel > 1})
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) (out:N.quantum E.local N.Server (B.length input) cap) :
  Lemma (requires (let k = EP.kernel s bs f fuel tail () in prefix_state k ep /\ ~(received ep) /\
    Cut.branch (k.drive N.Server ep h input cap work) out /\ out.outcome == N.Running))
    (ensures prefix_state (EP.kernel s bs f fuel tail ()) out.local') =
  let k = EP.kernel s bs f fuel tail () in let d = A.directory bs in let rest = EP.rest s bs f tail in let av = B.length input in
  if (exists name cred. N.lookup name k.credentials == Some cred /\ ep == k.init_server name cred) then
    eliminate exists name cred. N.lookup name k.credentials == Some cred /\ ep == k.init_server name cred with (
      assert (k.credentials == d);
      eliminate forall nm (c:N.credential). N.lookup nm d == Some c ==> B.length c.identity <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len
        with name cred;
      let cfg = Repr.server_connection_config cred.identity cred.identity in let src = Server.source s (A.registered s bs name cred) cfg in
      lookup_leaf d name cred; Init.allocation fuel cred;
      Startup.server_initial pub d fuel time rest f.policy f.x f.p256 () name cred h input cap work;
      let q = SS.issue ep av cap in assert (out == q); SS.next_probe ep av cap;
      let checked = E.server_start (E.initial_server cfg fuel) av cap in
      assert (checked.local'.conn == q.local'.conn);
      introduce exists (v:Auth.source). provisioned k.credentials v /\ (waiting v out.local' \/ reading v out.local')
        with src and ())
  else eliminate exists (src:Auth.source). provisioned k.credentials src /\ (waiting src ep \/ reading src ep) with (
    if waiting src ep then (
      Startup.server_waiting pub d fuel time rest f.policy f.x f.p256 () ep h input cap work;
      let q = SS.probe ep av cap in assert (out == q); In.ready ep av cap;
      introduce exists (v:Auth.source). provisioned k.credentials v /\ (waiting v out.local' \/ reading v out.local')
        with src and ())
    else (
      all_inputs s bs f fuel tail () src ep input cap h h B.empty 0 work 1;
      let q = In.issue f.reader ep input cap in assert (out == q);
      if received out.local' then
        introduce forall h' bytes c (w:pos). refresh k out.local' h' bytes c w with (
          all_inputs s bs f fuel tail () src ep input cap h h' bytes c work w)
      else introduce exists (v:Auth.source). provisioned k.credentials v /\ (waiting v out.local' \/ reading v out.local')
        with src and ()))

private let born (k:N.kernel E.local) (c:N.cell E.local{c.side == N.Server /\ Birth.initial k c}) :
  Lemma (prefix_state k c.local) =
  eliminate exists name. Birth.from k c name with (
    match N.lookup name k.credentials with | None -> false_elim () | Some cred ->
    introduce exists nm cr. N.lookup nm k.credentials == Some cr /\ c.local == k.init_server nm cr with name cred and ())

private let rec prefix_history (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s){bounded_directory (A.directory bs)}) (f:EP.parameters pub time n) (fuel:SZ.t{SZ.v fuel > 1})
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (sid:N.sid) (past:list (Cut.tick E.local)) :
  Lemma (requires (let k = EP.kernel s bs f fuel tail () in Cut.valid k past /\ Chain.chain past /\ Birth.firsts k past /\ before_refresh sid past))
    (ensures (match Chain.last sid past with | Some (N.Server,_,ep,true) -> prefix_state (EP.kernel s bs f fuel tail ()) ep | _ -> True))
    (decreases past) =
  let k = EP.kernel s bs f fuel tail () in
  match past with | [] -> () | Cut.Quiet _::prior -> prefix_history s bs f fuel tail () sid prior
  | Cut.Ran i c input cap work q::prior ->
    prefix_history s bs f fuel tail () sid prior;
    if sid = i && c.side = N.Server && q.outcome = N.Running then (
      (match Chain.last sid prior with | None -> born k c | Some _ -> ());
      prefix_step s bs f fuel tail () c.local (Cut.rng prior) input cap work q)

let first_refresh (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s){bounded_directory (A.directory bs)}) (f:EP.parameters pub time n) (fuel:SZ.t{SZ.v fuel > 1})
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (st:Chron.state E.local{Chron.invariant (EP.kernel s bs f fuel tail ()) st}) (sid:N.sid)
  (c:N.cell E.local{st.world.at sid == Some c /\ c.live /\ c.side == N.Server /\ received c.local /\ before_refresh sid st.past})
  (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (refresh (EP.kernel s bs f fuel tail ()) c.local st.world.rng input cap work) =
  let k = EP.kernel s bs f fuel tail () in prefix_history s bs f fuel tail () sid st.past;
  assert (Chain.slot st.world st.past sid /\ Birth.fresh k st.world st.past sid);
  (match Chain.last sid st.past with | None -> born k c | Some _ -> ());
  assert (prefix_state k c.local);
  (if (exists name cred. N.lookup name k.credentials == Some cred /\ c.local == k.init_server name cred) then
    eliminate exists name cred. N.lookup name k.credentials == Some cred /\ c.local == k.init_server name cred with (
      assert (c.local.conn == CS.initial (Init.server_cfg cred.identity)); false_elim ()));
  eliminate forall h bytes n (w:pos). refresh k c.local h bytes n w with st.world.rng input cap work

module P = Atlas.KeySchedule.ActiveTraceProjection
module Src = Atlas.KeySchedule.ActiveSigningSource
module Steps = Atlas.KeySchedule.ActiveServerProvisioning
module FC = Atlas.KeySchedule.ActiveFinishedCut
module HT = TLS13.Impl.Server.HandshakeTrace
module Journal = Atlas.KeySchedule.ActiveServerJournal
module Marks = Atlas.KeySchedule.ActiveServerMilestone

private let rec later (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s){bounded_directory (A.directory bs)}) (f:EP.parameters pub time n) (fuel:SZ.t{SZ.v fuel > 1})
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (sid:N.sid) (past:list (Cut.tick E.local)) :
  Lemma (requires (let k = EP.kernel s bs f fuel tail () in Cut.valid k past /\ Chain.chain past /\ Birth.firsts k past /\
    Steps.steps (P.trace E.project past)))
    (ensures (~(before_refresh sid past) ==> (match Chain.last sid past with
      | Some (N.Server,_,ep,true) -> Once.installed ep.conn | Some _ -> True | None -> False))) (decreases past) =
  let k = EP.kernel s bs f fuel tail () in
  match past with | [] -> () | Cut.Quiet _::prior -> later s bs f fuel tail () sid prior
  | tick::prior ->
    let Cut.Ran i c input cap work q = tick in later s bs f fuel tail () sid prior;
    if sid = i && c.side = N.Server && q.outcome = N.Running then (
      if before_refresh sid prior then (
        if received c.local then (
          prefix_history s bs f fuel tail () sid prior;
          (match Chain.last sid prior with | None -> born k c | Some _ -> ());
          assert (prefix_state k c.local);
          (if (exists name cred. N.lookup name k.credentials == Some cred /\ c.local == k.init_server name cred) then
            eliminate exists name cred. N.lookup name k.credentials == Some cred /\ c.local == k.init_server name cred with (
              assert (c.local.conn == CS.initial (Init.server_cfg cred.identity)); false_elim ()));
          eliminate forall h bytes n (w:pos). refresh k c.local h bytes n w with (Cut.rng prior) input cap work;
          Cut.on_branch (k.drive N.Server c.local (Cut.rng prior) input cap work) q Once.live))
      else (
        assert (Once.installed c.local.conn);
        let t = P.tick E.project tick in
        if FStar.IndefiniteDescription.strong_excluded_middle (Atlas.KeySchedule.ActiveSessionFlight.idle t) then () else
        eliminate exists (src:Auth.source) (a:HT.step). FC.native_step t src a /\
          (q.outcome == N.Running ==> a.after.cs_model.model_config == a.before.cs_model.model_config)
        with (Once.frame src.cred.identity src.cred.scalar a)))

private let nonflight (src:Auth.source) (ep:E.local) (#av #cap:nat) (q:N.quantum E.local N.Server av cap) :
  Lemma (requires ((~(received ep)) \/ Once.installed ep.conn) /\ Src.acts src ep.conn (P.quantum E.project q))
    (ensures Pre.result ep q) =
  let base = P.quantum E.project q in
  if FStar.IndefiniteDescription.strong_excluded_middle (Atlas.KeySchedule.ActiveSessionFlight.idle_quantum ep.conn base) then () else
  eliminate exists (a:HT.step). HT.valid src.cred.identity src.cred.scalar a /\ a.before == ep.conn /\ a.after == base.local' /\
    Journal.signing_attempts (Journal.quantum src.cred src.signer a) == base.attempts /\ Marks.milestones src.cred src.signer a == base.milestones /\
    (base.outcome == N.Running ==> HT.continuing a.action /\ HT.write_complete a.action /\ a.after.cs_model.model_config == src.cfg)
  with (
    (if Once.installed ep.conn then Once.frame src.cred.identity src.cred.scalar a);
    match a.action with | HT.Flight _ _ _ -> false_elim () | _ ->
    introduce exists id sk (op:HT.step). HT.valid id sk op /\ op.before == ep.conn /\ op.after == q.local'.conn /\
      (match op.action with | HT.Flight _ _ _ -> False | _ -> True)
    with src.cred.identity src.cred.scalar a and ())

module Guard = Atlas.KeySchedule.ActiveInitializedProjection

let covers (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s){bounded_directory (A.directory bs)}) (f:EP.parameters pub time n) (fuel:SZ.t{SZ.v fuel > 1})
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (b:N.limits) (v:N.kernel CS.connection_state) (inv:Guard.domain E.local) :
  Lemma (requires (let k = EP.kernel s bs f fuel tail () in P.setup E.project k v /\
    Guard.initializes inv k /\ Guard.implements inv k E.project (Src.contract v)))
    (ensures Pre.covers b (EP.kernel s bs f fuel tail ())) =
  let k = EP.kernel s bs f fuel tail () in
  Atlas.KeySchedule.ActiveEndpointStartup.initial pub (A.directory bs) fuel time (EP.rest s bs f tail) f.policy f.x f.p256 ();
  Init.provision fuel time pub k v;
  introduce forall (st:Chron.state E.local) (i:N.sid) (offered cap:nat) (c:N.cell E.local).
    Chron.invariant k st /\ FStar.List.Tot.length st.past < b.actions /\ st.world.at i == Some c /\ c.live /\
    c.side == N.Server /\ cap <= st.world.output_left /\ st.world.work_left > 0 ==>
    Pre.dispatch k c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left)
  with introduce _ ==> _ with (
    let h = st.world.rng in let ep = c.local in let work = min b.per_drive st.world.work_left in
    let input = B.take (min offered (B.length c.pending)) c.pending in
    if received ep /\ before_refresh i st.past then first_refresh s bs f fuel tail () st i c input cap work
    else (
      Guard.from_history inv E.project (Src.contract v) k st;
      (if received ep then (
        P.chain E.project st.past; P.starts E.project k v st.past;
        Src.valid_positive k st.past; Src.trace_positive E.project st.past;
        Src.derive_steps v (P.trace E.project st.past);
        later s bs f fuel tail () i st.past;
        assert (Chain.slot st.world st.past i);
        match Chain.last i st.past with | None -> false_elim () | Some _ -> ()));
      Src.live_source_from_steps E.project v k st i c;
      eliminate exists (src:Auth.source). Src.installed v src /\ c.intended == Some src.cred.verification_point /\ (E.project ep).cs_model.model_config == src.cfg with (
        let dist = k.drive N.Server ep h input cap work in
        Guard.at inv E.project (Src.contract v) k N.Server ep h input cap work;
        let each (q:N.quantum E.local N.Server (B.length input) cap) :
          Lemma (inv N.Server q.local' /\ Src.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q) ==>
            Pre.result ep q) =
          if Src.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q) then nonflight src ep q in
        FStar.Classical.forall_intro each;
        D.supported_mono dist (fun q -> inv N.Server q.local' /\
          Src.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q)) (Pre.result ep))))

open FStar.Real
module G = Atlas.KeySchedule.ActiveGhostScore
module Replay = Atlas.KeySchedule.ActiveRefreshReplay
module Loss = Atlas.KeySchedule.ActiveSchedulerLoss

let security (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s){bounded_directory (A.directory bs)}) (f:EP.parameters pub time n) (fuel:SZ.t{SZ.v fuel > 1})
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (b:N.limits) (v:N.kernel CS.connection_state) (inv:Guard.domain E.local) (a:N.strategy) :
  Lemma (requires (let k = EP.kernel s bs f fuel tail () in P.setup E.project k v /\
    Guard.initializes inv k /\ Guard.implements inv k E.project (Src.contract v)))
    (ensures G.probability (Chron.experiment b (EP.kernel s bs f fuel tail ()) a) Replay.alarm <=.
      of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256) =
  covers s bs f fuel tail () b v inv;
  Pre.security b (EP.kernel s bs f fuel tail ()) a
