module Atlas.KeySchedule.ActivePairControllerGame

open FStar.Real
module V = Atlas.KeySchedule.ActivePairAdaptiveScore
module Flight = Atlas.KeySchedule.ActivePairAdaptiveFlight
module Rep = Atlas.KeySchedule.ActivePairControllerReplay
module Reads = Atlas.KeySchedule.ActivePairAdaptiveReads
module Gen = Atlas.KeySchedule.ActivePairPrivateGenerate
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore
module Sel = Atlas.KeySchedule.ActivePairAdaptiveSelection
module K = Atlas.KeySchedule.ActivePairKeyGame
module G = Atlas.KeySchedule.ActivePairHelloGame
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module Start = Atlas.KeySchedule.ActivePairStartupGame
module PD = Atlas.KeySchedule.ActivePairPrivateDH
module R = Atlas.KeySchedule.ActiveFocusedRefresh
module N = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module F = TLS.OutputFunctionality
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module O = SSProve.Oracle
module I = Atlas.KeySchedule.ActivePairIdealPrefix

#set-options "--z3rlimit 10"

type continuation = G.receipt -> N.nodes -> Sc.resume
noeq type flight = {weight:D.weight; build:G.builder; ready:bool; room:bool; cap:nat; fuel:pos; go:continuation}
let resume (x:nat) (go:continuation) (out:G.receipt) : Atlas.KeySchedule.Adaptive.answer -> Atlas.KeySchedule.Adaptive.answer -> Atlas.KeySchedule.Adaptive.code =
  fun kc ks -> match out.issued with | None -> Sel.miss | Some (y,raw) ->
    let r = N.make_nodes x y (Enc.from_bytes raw) [] in Rep.replay r (go out r) kc ks

let pack (x:nat) (v:flight) : K.limited 0 =
  let bounded (out:G.receipt) (kc ks:Atlas.KeySchedule.Adaptive.answer) : Lemma (Q.bounded (resume x v.go out kc ks) 0) =
    match out.issued with | None -> () | Some (y,raw) ->
      let r = N.make_nodes x y (Enc.from_bytes raw) [] in
      Atlas.KeySchedule.ActiveTrafficFinished.no_calls #TLS.Core.request #TLS.Core.response
        (D.map I.bit (SSProve.Stopped.run (v.go out r kc ks) F.step (Rep.recorded r kc ks))) in
  FStar.Classical.forall_intro_3 bounded;
  {K.weight=v.weight; build=v.build; ready=v.ready; room=v.room; cap=v.cap; fuel=v.fuel; resume=resume x v.go}

let wrap (x:nat) (v:option flight) : option (K.limited 0) = match v with | None -> None | Some a -> Some (pack x a)
type wait = Start.receipt -> D.dist (option flight)
let share (o:Start.receipt) : option nat = match o.offer with | None -> None | Some s -> Some (DH.encode s.start_client_key_share_public)
let at_share (w:wait) (o:Start.receipt) (key:option nat) : D.dist (option (K.limited 0)) =
  match key with | None -> D.Return None | Some pk -> D.map (wrap pk) (w o)
let next (w:wait) (o:Start.receipt) : D.dist (option (K.limited 0)) =
  at_share w o (share o)

let chosen (w:wait) (o:Start.receipt) (x:nat{share o == Some x}) :
  Lemma (next w o == D.map (wrap x) (w o)) =
  assert (at_share w o (Some x) == D.map (wrap x) (w o)) by (FStar.Tactics.trefl ())

let within (c:real) (v:option flight) = match v with | None -> True | Some a ->
  forall (out:G.receipt) (r:N.nodes). Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) (a.go out r)) F.initial <=. c

let bounded (m:V.model) (x:nat) (v:option flight) (c:real) :
  Lemma (requires within c v) (ensures Flight.obligation m x c (wrap x v)) =
  match v with | None -> () | Some a ->
    let one (random:R.nonce) (y:nat) :
      Lemma (let out = G.finish a.build a.ready a.room a.cap a.fuel random y in
        match out.issued with | None -> True | Some (_,raw) ->
          let b = Enc.from_bytes raw in Gen.matches m.parse x y b ==>
            Reads.after_reads m (N.make_nodes x y b []) (resume x a.go) out F.initial c) =
      let out = G.finish a.build a.ready a.room a.cap a.fuel random y in
      match out.issued with | None -> () | Some (pk,raw) ->
        assert (pk == y);
        let r = N.make_nodes x y (Enc.from_bytes raw) [] in
        let per (st:TLS.OutputSimulator.state) :
          Lemma (Gen.probability (Sc.ideal (Sc.client r) (Sc.server r) (Reads.go m (resume x a.go) out st)) F.initial <=. c) =
          let same (u v:TLS.Secrets.secret) :
            Lemma (Rep.inner r (Reads.go m (resume x a.go) out st) u v == Rep.inner r (Rep.simulated m r (a.go out r) st) u v) = () in
          Rep.ext r (Reads.go m (resume x a.go) out st) (Rep.simulated m r (a.go out r) st) same;
          Rep.ideal m r (a.go out r) st in
        FStar.Classical.forall_intro per in
    FStar.Classical.forall_intro_2 one

let supported (m:V.model{Atlas.KeySchedule.X25519.realizes m.f})
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config)
  (w:wait) (c:real{0.0R <=. c}) :
  Lemma (requires forall o. D.supported (w o) (within c))
    (ensures Sel.supported m p cfg (next w) F.initial c) =
  let each (random client aux:PD.seed) :
    Lemma (let x = DH.encode (m.f.public client) in let o = Start.issued p cfg (Some random) (Some x) (Some aux) in
      D.supported (next w o) (Flight.obligation #0 m x c)) =
    let x = DH.encode (m.f.public client) in let o = Start.issued p cfg (Some random) (Some x) (Some aux) in
    DH.roundtrip (m.f.public client);
    assert (Some? o.offer /\ (Some?.v o.offer).start_client_key_share_public == m.f.public client);
    chosen w o x;
    let ok = Flight.obligation #0 m x c in
    let sub (v:option flight{within c v}) : Lemma (ok (wrap x v)) = bounded m x v c in
    FStar.Classical.forall_intro sub;
    D.supported_mono (w o) (within c) (fun v -> ok (wrap x v));
    D.supported_map (w o) (wrap x) ok in
  FStar.Classical.forall_intro_3 each;
  Flight.selection m p cfg (next w) c
