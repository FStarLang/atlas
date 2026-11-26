module Atlas.KeySchedule.ActiveStartupRealization

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module O = Atlas.KeySchedule.ActiveStartupOrigin
module Replay = Atlas.KeySchedule.ActiveStartupReplay
module P = Atlas.KeySchedule.ActiveTraceProjection
module Client = Atlas.KeySchedule.ActiveClientSession
module Init = Atlas.KeySchedule.ActiveClientStart
module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHelloSampling
module Samples = Atlas.KeySchedule.ClientStartupSampling
module R = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module H = TLS13.Impl.Client.HandshakeTrace
module HL = TLS13.Impl.ConnectionState.LocalHandshake
module CM = TLS13.Impl.ConnectionState.Model
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

let p256 () : GTot (p:Hello.p256_public_function{Hello.realizes_p256 p}) =
  let tab = Atlas.KeySchedule.Finite.tabulate 32
    (fun sk -> C.p256_public_from_private (Atlas.KeySchedule.Encoding.to_bytes sk)) (B.zeros 65) in
  let p (sk:C.p256_private) = tab (Atlas.KeySchedule.Encoding.from_bytes sk) in
  let law sk : Lemma (p sk == C.p256_public_from_private sk) = Atlas.KeySchedule.Encoding.bytes_inverse sk in
  FStar.Classical.forall_intro law; p

private let shares (s:H.step) (v:CS.handshake_start{O.sampled s v}) :
  Lemma (CS.handshake_start_key_share_consistent v) =
  match s.action with | H.Local r _ _ ->
    eliminate exists (w:CS.handshake_start).
      s.after == CM.started_handshake_state s.before w /\ CM.can_start_handshake s.before w /\
      Some? w.start_client_hybrid_private == TLS13.KEX.client_offers_hybrid /\
      (not TLS13.KEX.client_offers_hybrid ==> w.start_client_hybrid_public == CS.start_hybrid_absent) /\
      HL.start_draws v == HL.start_draws w /\ HL.successful_draws (HL.start_draws v)
    with (assert (w == v))
  | _ -> false_elim ()

private let draw (ticks:pos) (ep:E.local{Replay.ready ticks ep}) (n cap:nat)
  (f:X.functions) (pub:Hello.p256_public_function) (actual:X.functions{X.realizes actual})
  (p:Hello.p256_public_function{Hello.realizes_p256 p}) (s:Samples.outcome) :
  Lemma (let out = Init.emit f pub ep.conn ticks n cap s in
    Client.action ep.conn (snd out) ==> out == Init.emit actual p ep.conn ticks n cap s) =
  let r,x,y = Init.unpack s in let out = Init.emit f pub ep.conn ticks n cap s in
  match r,x,y with | Some random,Some sk,Some aux ->
    if Client.action ep.conn (snd out) then (
      let v = Init.start f pub ep.conn.cs_model.model_config random sk aux in
      assert (O.stored (snd out).local' == Some v);
      O.receipt ep.conn (snd out);
      eliminate exists (step:H.step). H.valid step /\ step.before == ep.conn /\ step.after == (snd out).local' /\ O.sampled step v
      with (shares step v);
      FStar.Seq.lemma_eq_elim (f.public sk) (C.x25519_public_from_private sk);
      FStar.Seq.lemma_eq_elim (pub aux) (C.p256_public_from_private aux);
      assert (v == Init.start actual p ep.conn.cs_model.model_config random sk aux))
  | _,_,_ -> ()

private let rec remap (#s #t #u:Type0) (d:D.dist s) (f g:s -> t) (pack:t -> u) (ok:u -> prop) :
  Lemma (requires D.supported (D.map pack (D.map f d)) ok /\ (forall v. ok (pack (f v)) ==> f v == g v))
    (ensures D.map pack (D.map f d) == D.map pack (D.map g d)) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> remap l f g pack ok; remap r f g pack ok | _ -> ()

private let expand (ticks:pos) (ep:E.local{Replay.ready ticks ep}) (n cap:nat)
  (hist:N.rng_history) (policy:R.failure_policy) (f:X.functions) (pub:Hello.p256_public_function) :
  Lemma (E.client_start ep policy hist f pub n cap == D.map (E.retain ep #n #cap)
    (D.map (Init.emit f pub ep.conn ticks n cap) (Init.sample policy hist))) =
  let E.Client (Atlas.KeySchedule.ActiveClientClock.Tick t) = ep.pc in assert (t == ticks);
  let run = Init.run policy hist f pub ep.conn ticks n cap in
  assert (E.client_start ep policy hist f pub n cap == D.map (E.retain ep #n #cap) run);
  assert (run == D.map (Init.emit f pub ep.conn ticks n cap) (Init.sample policy hist))

let law (ticks:pos) (ep:E.local{Replay.ready ticks ep}) (input:B.bytes) (cap work:nat)
  (k:N.kernel E.local{P.implements k E.project Client.contract}) (hist:N.rng_history) (policy:R.failure_policy)
  (f:X.functions) (pub:Hello.p256_public_function) (actual:X.functions{X.realizes actual})
  (p:Hello.p256_public_function{Hello.realizes_p256 p}) :
  Lemma (requires k.drive N.Client ep hist input cap work == E.client_start ep policy hist f pub (B.length input) cap)
    (ensures k.drive N.Client ep hist input cap work == E.client_start ep policy hist actual p (B.length input) cap) =
  let n = B.length input in
  let ok (q:N.quantum E.local N.Client n cap) = Client.action ep.conn (P.quantum E.project q) in
  let one v : Lemma (ok (E.retain ep (Init.emit f pub ep.conn ticks n cap v)) ==>
    Init.emit f pub ep.conn ticks n cap v == Init.emit actual p ep.conn ticks n cap v) = draw ticks ep n cap f pub actual p v in
  FStar.Classical.forall_intro one; P.implementation_at E.project Client.contract k N.Client ep hist input cap work;
  expand ticks ep n cap hist policy f pub; expand ticks ep n cap hist policy actual p;
  let drive = k.drive N.Client ep hist input cap work in
  D.supported_mono drive (fun q -> Client.contract N.Client (E.project ep) hist input cap work (P.quantum E.project q)) ok;
  remap (Init.sample policy hist) (Init.emit f pub ep.conn ticks n cap) (Init.emit actual p ep.conn ticks n cap)
    (E.retain ep #n #cap) ok

let dispatch (k:N.kernel E.local{P.implements k E.project Client.contract /\ O.startup_phase k})
  (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat)
  (actual:X.functions{X.realizes actual}) (p:Hello.p256_public_function{Hello.realizes_p256 p}) :
  Lemma (let d = k.drive N.Client ep hist input cap work in
    D.supported d (Replay.frame N.Client ep) \/
    (exists (ticks:pos) (x:E.local{Replay.ready ticks x})
      (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (trace:RT.trace).
      ep == x /\ RT.public_history trace == hist /\ d == E.client_start x policy hist actual p (B.length input) cap)) =
  let d = k.drive N.Client ep hist input cap work in
  O.dispatch k N.Client ep hist input cap work;
  if not (D.supported d (Replay.frame N.Client ep)) then
    eliminate exists (ticks:pos) (x:E.local{Replay.ready ticks x}) (f:X.functions) (pub:Hello.p256_public_function)
      (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (trace:RT.trace).
      ep == x /\ RT.public_history trace == hist /\ d == E.client_start x policy hist f pub (B.length input) cap
    with (law ticks x input cap work k hist policy f pub actual p;
      introduce exists (n:pos) (v:E.local{Replay.ready n v})
        (src:R.source) (pol:R.failure_policy{R.per_call src pol}) (h:RT.trace).
        ep == v /\ RT.public_history h == hist /\ d == E.client_start v pol hist actual p (B.length input) cap
      with ticks x rng policy trace and ())
