module Atlas.KeySchedule.ActiveInstallLaw

module S = TLS13.Spec.StateMachine
module M = TLS13.Impl.ConnectionState.Model
module K = TLS13.Keys
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module Tr = TLS13.Transcript
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Clock = Atlas.KeySchedule.ActiveServerClock
module Sch = TLS13.Impl.Server.Schedule
module I = Atlas.KeySchedule.ActiveServerInstall
module Step = Atlas.KeySchedule.ActiveServerInstallStep
module F = Atlas.KeySchedule.Finite
module X = Atlas.KeySchedule.Encoding

let derive (epoch:S.traffic_epoch) (dir:S.traffic_direction) (alg:C.aead_alg) (base transcript:B.bytes) :
  GTot S.traffic_key_material =
  let h = Tr.hash transcript in let secret = match epoch,dir with
    | S.TrafficHandshake,S.TrafficWrite -> K.server_handshake_traffic_secret base h
    | S.TrafficHandshake,S.TrafficRead -> K.client_handshake_traffic_secret base h
    | S.TrafficApplication,S.TrafficWrite -> K.server_application_traffic_secret base h
    | S.TrafficApplication,S.TrafficRead -> K.client_application_traffic_secret base h in
  S.traffic_key_material_for_secret alg secret

type row (bound:nat) (epoch:S.traffic_epoch) (dir:S.traffic_direction) (alg:C.aead_alg) =
  base:B.bytes_of_len 32 -> t:B.bytes{B.length t <= bound} -> Tot (v:S.traffic_key_material{v == derive epoch dir alg base t})
type tables (bound:nat) = e:S.traffic_epoch -> d:S.traffic_direction -> a:C.aead_alg -> Tot (row bound e d a)

private let table (bound:nat) (e:S.traffic_epoch) (d:S.traffic_direction) (a:C.aead_alg) : GTot (row bound e d a) =
  let f = F.tabulate2 32 bound (fun k t -> derive e d a (X.to_bytes k) (X.to_bytes t)) (derive e d a B.empty B.empty) in
  fun k t -> X.bytes_inverse k; X.bytes_inverse t; f (X.from_bytes k) (X.from_bytes t)

private let algorithms (bound:nat) (e:S.traffic_epoch) (d:S.traffic_direction) :
  GTot (a:C.aead_alg -> Tot (row bound e d a)) =
  let aes = table bound e d C.AEAD_AES128_GCM in let cha = table bound e d C.AEAD_CHACHA20_POLY1305 in
  fun a -> match a with | C.AEAD_AES128_GCM -> aes | C.AEAD_CHACHA20_POLY1305 -> cha

let concrete (bound:nat) : GTot (tables bound) =
  let hw = algorithms bound S.TrafficHandshake S.TrafficWrite in let hr = algorithms bound S.TrafficHandshake S.TrafficRead in
  let aw = algorithms bound S.TrafficApplication S.TrafficWrite in let ar = algorithms bound S.TrafficApplication S.TrafficRead in
  fun e d -> match e,d with | S.TrafficHandshake,S.TrafficRead -> hr | S.TrafficHandshake,S.TrafficWrite -> hw
    | S.TrafficApplication,S.TrafficRead -> ar | S.TrafficApplication,S.TrafficWrite -> aw

let parent (h:S.handshake_state) (e:S.traffic_epoch) = match e with
  | S.TrafficHandshake -> h.hs_keys.ks_handshake_secret | S.TrafficApplication -> h.hs_keys.ks_master_secret

let selected (bound:nat) (ep:E.local) = match ep.pc with | E.Server (Clock.Tick n) ->
  let h = ep.conn.cs_model.model_handshake in
  n > 0 && B.length h.hs_transcript <= bound &&
  (match Sch.installation_kind ep.conn with | None -> false | Some kind ->
    match I.label kind with | None -> false | Some (epoch,_) -> match parent h epoch with
      | Some key -> B.length key = 32 | None -> false)
  | _ -> false

let raw (#bound:nat) (f:tables bound) (ep:E.local{selected bound ep}) (av cap:nat) :
  Tot (out:(Clock.cursor & N.quantum S.connection_state N.Server av cap){
    (let E.Server (Clock.Tick n) = ep.pc in I.quantum ep.conn n av cap == Some out) /\
    (snd out).attempts == []}) =
  let E.Server (Clock.Tick n) = ep.pc in let h = ep.conn.cs_model.model_handshake in
  let Some kind = Sch.installation_kind ep.conn in let Some (epoch,dir) = I.label kind in
  let Some base = parent h epoch in let a = S.negotiated_aead_alg h in
  let v = f epoch dir a base h.hs_transcript in
  let ev = {S.install_role=S.ServerEndpoint;install_payload={S.install_epoch=epoch;install_direction=dir;install_material=v}} in
  (match epoch,dir with | S.TrafficHandshake,S.TrafficRead | S.TrafficHandshake,S.TrafficWrite
    | S.TrafficApplication,S.TrafficRead | S.TrafficApplication,S.TrafficWrite -> assert (I.event ep.conn == Some ev));
  let after = M.installed_traffic_keys_for_role_state ep.conn ev in let pc = Clock.boundary (n-1) after in
  pc,{N.local'=after;consumed=0;emitted=B.empty;attempts=[];draws=[];milestones=[];outcome=Clock.public_status pc}

let issue (#bound:nat) (f:tables bound) (ep:E.local{selected bound ep}) (av cap:nat) =
  E.retain_server ep (raw f ep av cap)

let native (#bound:nat) (f:tables bound) (ep:E.local{selected bound ep /\ E.synchronized ep /\ Step.enabled ep.conn})
  (av cap:nat) : Lemma (issue f ep av cap == E.server_install ep av cap) =
  let E.Server (Clock.Tick n) = ep.pc in let r = Step.issue ep.conn n av cap in
  assert (r == raw f ep av cap)

module D = SSProve.Distribution
module L = FStar.List.Tot

let dispatch (#bound:nat) (f:tables bound) (tail:N.kernel E.local) : N.kernel E.local =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (d:N.law (N.quantum E.local role (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (d:N.law (N.quantum E.local r (B.length input) cap){
      D.supported d (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> if work > 0 && selected bound ep then D.Return (issue f ep (B.length input) cap)
      else tail.drive N.Server ep hist input cap work
    | N.Client -> tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}

let scheduled (#bound:nat) (f:tables bound) (tail:N.kernel E.local) (b:N.limits) (w:N.world E.local)
  (i:N.sid) (c:N.cell E.local{w.at i == Some c /\ c.side == N.Server /\ c.live /\ selected bound c.local /\
    E.synchronized c.local /\ Step.enabled c.local.conn}) (o cap:nat{cap <= w.output_left /\ w.work_left > 0}) :
  Lemma (let n = min o (B.length c.pending) in let work = min b.per_drive w.work_left in
    let a = N.Drive i o cap in N.step b (dispatch f tail) w a ==
      N.drive_answer w i c n cap work a (E.server_install c.local n cap)) =
  let n = min o (B.length c.pending) in native f c.local n cap;
  N.scheduled_drive b (dispatch f tail) w i c o cap

let handshake_next (#bound:nat) (f:tables bound) (ep:E.local{selected bound ep /\ Step.enabled ep.conn /\
  ep.conn.cs_model.model_control == S.ControlHandshaking S.HsServerHelloSent /\
  None? ep.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic /\
  None? ep.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic})
  (n:pos{n > 1 /\ ep.pc == E.Server (Clock.Tick n)}) (av cap:nat) :
  Lemma (let q = issue f ep av cap in selected bound q.local' /\
    Sch.installation_kind q.local'.conn == Some TLS13.Impl.Server.Types.LocalInstallClientHandshakeTrafficKeys /\
    q.local'.pc == E.Server (Clock.Tick (n-1)) /\ q.draws == [] /\ q.milestones == []) =
  let Some ev = I.event ep.conn in let out = raw f ep av cap in
  let after = M.installed_traffic_keys_for_role_state ep.conn ev in
  assert (ev.install_payload.install_epoch == S.TrafficHandshake /\ ev.install_payload.install_direction == S.TrafficWrite);
  assert ((snd out).local' == after /\ fst out == Clock.boundary (n-1) after);
  assert (Sch.installation_kind after == Some TLS13.Impl.Server.Types.LocalInstallClientHandshakeTrafficKeys)

module Flight = Atlas.KeySchedule.ActiveEndpointClassicalFlight
module Classical = Atlas.KeySchedule.ActiveClassicalFlight
module In = Atlas.KeySchedule.ActiveServerHelloIngress
module RNG = Atlas.KeySchedule.RandomTrace
module DH = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module SZ = FStar.SizeT

let kernel (#bound:nat) (f:tables bound) (reader:In.reader) (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t)
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (x:DH.functions) (p:H.p256_public_function) (cf:Classical.functions)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) =
  dispatch f (Flight.kernel reader pub d fuel time tail policy x p cf ())

let flight (#bound:nat) (f:tables bound) (reader:In.reader) (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t)
  (tail:N.kernel E.local) (policy:RNG.failure_policy) (x:DH.functions) (p:H.p256_public_function) (cf:Classical.functions)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (w:N.world E.local)
  (i:N.sid) (c:N.cell E.local{w.at i == Some c /\ c.side == N.Server /\ c.live /\ Classical.selected d c.local})
  (o cap:nat{cap <= w.output_left /\ w.work_left > 0}) :
  Lemma (let k = kernel f reader pub d fuel time tail policy x p cf () in let a = N.Drive i o cap in
    let n = min o (B.length c.pending) in let work = min b.per_drive w.work_left in
    N.step b k w a == D.bind (Classical.law d cf x p policy w.rng c.local n cap work) (N.drive_answer w i c n cap work a)) =
  let old = Flight.kernel reader pub d fuel time tail policy x p cf () in
  let E.Server (Clock.Tick _) = c.local.pc in
  assert (c.local.conn.cs_model.model_control == S.ControlHandshaking S.HsClientHelloReceived);
  assert (not (selected bound c.local));
  N.scheduled_drive b old w i c o cap; N.scheduled_drive b (dispatch f old) w i c o cap;
  Flight.scheduled reader pub d fuel time tail policy x p cf () b w i c o cap

let after_flight (bound:nat) (d:N.directory) (cf:Classical.functions) (x:DH.functions) (p:H.p256_public_function)
  (ep:E.local{Classical.selected d ep /\ None? ep.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic})
  (av cap:nat) (draw:Classical.draw) :
  Lemma (let q = Classical.issue d cf x p ep av cap draw in
    q.outcome == N.Running /\ B.length q.local'.conn.cs_model.model_handshake.hs_transcript <= bound ==>
    selected bound q.local' /\ Sch.installation_kind q.local'.conn == Some TLS13.Impl.Server.Types.LocalInstallServerHandshakeTrafficKeys) =
  let E.Server (Clock.Tick n) = ep.pc in let st = ep.conn in
  let out = Classical.result d cf x p st n av cap draw in
  let q = E.retain_server ep out in
  if q.outcome = N.Running then (
    let Clock.Tick _ = fst out in
    assert (q.local'.conn == (snd out).local');
    assert (Sch.installation_kind q.local'.conn == Some TLS13.Impl.Server.Types.LocalInstallServerHandshakeTrafficKeys))
