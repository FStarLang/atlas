module Atlas.KeySchedule.ActiveAppClientOfferDH

module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module W = Atlas.KeySchedule.ActivePairOfferWait
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module OW = Atlas.KeySchedule.ActiveAppOriginWalk
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Setup = Atlas.KeySchedule.ActiveClientSetupLaw
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module SZ = FStar.SizeT

let deriving (x:W.local) = match x.progress with
  | W.Received sh _ _ _ -> Some? (CS.server_hello_kex sh) | _ -> false

let selected (p:U.profile) (x:W.local{deriving x}) (ep:Ep.local{U.aligned p x ep}) :
  Lemma (Derive.selected ep /\ Atlas.KeySchedule.ActiveClientDHStep.enabled ep.conn /\
    not (Atlas.KeySchedule.ActiveEndpointStartup.select ep)) =
  let W.Received sh raw _ _ = x.progress in
  assert ((W.prior p.cfg x).projection == Some (Atlas.KeySchedule.ActivePairReceiveState.view ep.conn));
  assert (ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloReceived);
  assert (Atlas.KeySchedule.ClientDerivationPrefix.pending ep.conn)

let native (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x})
  (name:TLS13.Types.hostname) (x:W.local{deriving x}) (ep:Ep.local{U.aligned (f.profiles name) x ep})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires Derive.selected ep)
    (ensures (End.kernel keys bs f clock tail ()).drive N.Client ep hist input cap work ==
      D.Return (Derive.issue f.hello f.x ep (B.length input) cap)) =
  let p = f.profiles name in selected p x ep;
  End.client keys bs f clock tail () ep hist input cap work;
  Setup.derive p f.hello f.x f.protected.installs (End.checks f tail) ep hist input cap work [] B.empty;
  Derive.native f.hello f.x ep [] B.empty (B.length input) cap

// Unlike the primary X25519 exponent, the auxiliary P-256 scalar is
// already in the controller's startup receipt, not the strategy's log.
let alternate (f:Atlas.KeySchedule.ActiveClassicalFlight.functions) (x:W.local) =
  match x.progress with | W.Received sh _ _ offer ->
    (match CS.server_hello_kex sh with | Some (|Cr.KexP256,peer|) ->
      Some (match CS.start_kex_private offer Cr.KexP256 with | None -> None | Some sk -> f.p256 sk peer)
     | _ -> None) | _ -> None

let secret (p:U.profile) (x:W.local) (ep:Ep.local{U.aligned p x ep})
  (f:Atlas.KeySchedule.ActiveClassicalFlight.functions) (dh:Atlas.KeySchedule.X25519.functions)
  (v:option Cr.kex_shared_secret{alternate f x == Some v}) :
  Lemma (requires Derive.selected ep) (ensures Derive.shared f dh ep == v) =
  let W.Received sh _ _ offer = x.progress in let Some (|g,peer|) = CS.server_hello_kex sh in
  let Some s = ep.conn.cs_model.model_handshake.hs_start in
  assert (g == Cr.KexP256 /\ Atlas.KeySchedule.ActivePairStartupGame.erase s == offer);
  match CS.start_kex_private offer Cr.KexP256 with | None | Some _ -> ()

private let take_length (bs:B.bytes) (n:nat{n <= B.length bs}) :
  Lemma (B.length (B.take n bs) == n) = ()

#push-options "--z3rlimit 40"
let alternate_turn (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (name:TLS13.Types.hostname) (id:N.sid)
  (start:nat) (origin:option Turn.image) (z:OW.state e{Turn.tracks (f.profiles name) id start origin (fst (fst z)).world})
  (offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (img:Turn.image{Turn.replay (f.profiles name) id start origin (F.control e z).base.log == Some img})
  (v:option Cr.kex_shared_secret{alternate f.hello img.cursor == Some v}) :
  GTot (u:OW.state e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    snd (fst u) == snd (fst z) /\ snd u == snd z /\ F.control e u ==
      Turn.observed e.index (F.control e z) id offered cap (N.Output B.empty (if Some? v then N.Running else N.Failure)) /\
    (match (fst (fst u)).world.at id with | None -> False | Some c ->
      c.pending == img.pending /\ (match v with | None -> True | Some key ->
        c.local.conn.cs_model.model_handshake.hs_keys.ks_shared_secret == Some (key <: Cr.kex_shared_secret_any)))}) =
  let p = f.profiles name in let st = fst (fst z) in let w = st.world in
  assert (Turn.agrees p (Some img) (w.at id)); let Some c = w.at id in
  let x = img.cursor in let W.Received sh _ _ _ = x.progress in let Some (|g,_|) = CS.server_hello_kex sh in
  assert (deriving x); selected p x c.local;
  let av = min offered (B.length c.pending) in let input = B.take av c.pending in let work = min e.limits.per_drive w.work_left in
  take_length c.pending av;
  native keys bs f clock tail () name x c.local w.rng input cap work;
  secret p x c.local f.hello f.x v;
  let q = Derive.issue f.hello f.x c.local av cap in
  let Ep.Client (Atlas.KeySchedule.ActiveClientClock.Tick ticks) = c.local.pc in
  (match v with | None -> assert (q.outcome == N.Failure) | Some _ -> assert (q.outcome == N.Running));
  assert (N.Output q.emitted q.outcome == N.Output B.empty (if Some? v then N.Running else N.Failure));
  let act = N.Drive id offered cap in
  assert (e.kernel.drive c.side c.local w.rng input cap work == D.Return #(N.quantum Ep.local c.side av cap) q);
  T.driven_step e.limits e.kernel st id offered cap c;
  let post = T.driven e.kernel st id c av cap work act q in
  assert (T.step e.limits e.kernel st act == D.Return post);
  Atlas.KeySchedule.ActiveSessionChain.drive_table w id c av cap work q;
  let u = Turn.frame e z id offered cap c q in
  assert (fst (fst u) == post);
  u
#pop-options

// A ServerHello whose chosen group carries no share: the client's DH step
// fails, and the session reports a public failure.
let refusing (x:W.local) = match x.progress with
  | W.Received sh _ _ _ -> None? (CS.server_hello_kex sh) | _ -> false

let refused (p:U.profile) (x:W.local{refusing x}) (ep:Ep.local{U.aligned p x ep}) :
  Lemma (Derive.refused ep /\ not (Atlas.KeySchedule.ActiveEndpointStartup.select ep)) =
  let W.Received sh raw _ _ = x.progress in
  assert ((W.prior p.cfg x).projection == Some (Atlas.KeySchedule.ActivePairReceiveState.view ep.conn));
  assert (ep.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloReceived);
  assert (Atlas.KeySchedule.ClientDerivationPrefix.pending ep.conn)

let refusal (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid})
  (name:TLS13.Types.hostname) (x:W.local{refusing x}) (ep:Ep.local{U.aligned (f.profiles name) x ep})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (Derive.ready ep /\ (End.kernel keys bs f clock tail ()).drive N.Client ep hist input cap work ==
      D.Return (Derive.issue f.hello f.x ep (B.length input) cap) /\
    (Derive.issue f.hello f.x ep (B.length input) cap).outcome == N.Failure /\
    (Derive.issue f.hello f.x ep (B.length input) cap).emitted == B.empty) =
  let p = f.profiles name in refused p x ep;
  End.client keys bs f clock tail () ep hist input cap work;
  Setup.refuse p f.hello f.x f.protected.installs (End.checks f tail) ep hist input cap work

#push-options "--z3rlimit 40"
let refused_turn (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (name:TLS13.Types.hostname) (id:N.sid)
  (start:nat) (origin:option Turn.image) (z:OW.state e{Turn.tracks (f.profiles name) id start origin (fst (fst z)).world})
  (offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (img:Turn.image{Turn.replay (f.profiles name) id start origin (F.control e z).base.log == Some img /\ refusing img.cursor}) :
  GTot (u:OW.state e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    snd (fst u) == snd (fst z) /\ snd u == snd z /\ F.control e u ==
      Turn.observed e.index (F.control e z) id offered cap (N.Output B.empty N.Failure)}) =
  let p = f.profiles name in let st = fst (fst z) in let w = st.world in
  assert (Turn.agrees p (Some img) (w.at id)); let Some c = w.at id in
  let x = img.cursor in
  let av = min offered (B.length c.pending) in let input = B.take av c.pending in let work = min e.limits.per_drive w.work_left in
  take_length c.pending av;
  refusal keys bs f clock tail () name x c.local w.rng input cap work;
  let q = Derive.issue f.hello f.x c.local av cap in
  assert (N.Output q.emitted q.outcome == N.Output B.empty N.Failure);
  let act = N.Drive id offered cap in
  assert (e.kernel.drive c.side c.local w.rng input cap work == D.Return #(N.quantum Ep.local c.side av cap) q);
  T.driven_step e.limits e.kernel st id offered cap c;
  let post = T.driven e.kernel st id c av cap work act q in
  assert (T.step e.limits e.kernel st act == D.Return post);
  Atlas.KeySchedule.ActiveSessionChain.drive_table w id c av cap work q;
  let u = Turn.frame e z id offered cap c q in
  assert (fst (fst u) == post);
  u
#pop-options
