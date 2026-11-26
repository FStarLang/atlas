module Atlas.KeySchedule.ActivePairUniformRefresh

open FStar.Real
module Mass = Atlas.KeySchedule.ActivePairRefreshMass
module Sel = Atlas.KeySchedule.ActivePairRefreshSelect
module Key = Atlas.KeySchedule.ActivePairHandshakeKeys
module G = Atlas.KeySchedule.ActiveGhostScore
module E = Atlas.KeySchedule.Entropy
module N = Atlas.KeySchedule.ActiveHandshake
module U = Atlas.KeySchedule.ActivePairRefresh
module H = Atlas.KeySchedule.ActiveCollisionReport
module T = Atlas.KeySchedule.ActiveChronology
module Local = Atlas.KeySchedule.ActiveBufferedEndpoint
module A = Atlas.KeySchedule.ActiveAuthBranches
module M = Atlas.KeySchedule.ActiveMixedRefresh
module Hello = Atlas.KeySchedule.ActivePairHello
module Game = Atlas.KeySchedule.ActivePairHelloGame
module Draw = Atlas.KeySchedule.ActiveRefreshProgram
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module RNG = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module Ex = Atlas.KeySchedule.DHExecution
module F = Atlas.KeySchedule.ActiveFocusedDH
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module Prim = Atlas.KeySchedule.Primitives
module Tr = Atlas.KeySchedule.Transcript
module Bound = TLS13.Impl.ConnectionState.Bounds
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module L = FStar.List.Tot
module D = SSProve.Distribution
module S = SSProve.Stopped

private let weight () : Lemma (D.weight_value (Sel.fresh [] 128) == 0.0R) =
  assert (D.weight_value (Sel.fresh [] 128) == of_int 0 /. of_int 1) by (FStar.Tactics.trefl ())

private let measure (leaf:Draw.draw -> GTot real) :
  Lemma (G.expect (RNG.ideal_source Sel.fresh [] 128) leaf == G.expect (E.sample 128) (fun v -> leaf (Some v))) =
  Mass.attempt (RNG.ideal_source Sel.fresh) Sel.fresh [] leaf;
  assert (RT.public_history [] == []); weight ()

let uniform (p:TLS.Crypto.primitives{Prim.agrees Bound.max_transcript_len p}) (f:X.functions{X.realizes f})
  (parse:TLS.Check.transcript{Tr.agrees Bound.max_transcript_len parse})
  (src:A.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat) (x:C.x25519_private)
  (build:Game.builder{forall r pk. build r pk == Hello.produce (Hello.header_of ep.conn) r pk})
  (k:Key.resume) (miss:Atlas.KeySchedule.Adaptive.code) (test:S.result (bool & TLS.Components.state) -> Tot real) :
  Lemma (requires Hello.classical ep.conn x /\ not (BH.uses_hybrid_flight ep.conn))
    (ensures (let prog = Key.turn (Sel.fresh [] 128) build (SH.ready ep.conn) (SH.send_room ep.conn)
      cap fuel (DH.encode (f.public x)) k miss in
      D.expect (S.run prog (F.step p f parse) (Ex.written f x TLS.Components.initial)) test ==
      G.expect (E.sample 128) (fun v -> Key.leaf p f parse src fuel ep av cap x k miss test (Some v)))) =
  let rng = RNG.ideal_source Sel.fresh in
  Key.exact p f parse src fuel ep av cap x build rng Sel.fresh [] k miss test;
  assert (RT.public_history [] == []);
  measure (Key.leaf p f parse src fuel ep av cap x k miss test)

let rec positive (#s:Type0) (d:D.dist s) (f:s -> Tot real) :
  Lemma (requires forall z. 0.0R <=. f z) (ensures 0.0R <=. D.expect d f) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> positive l f; positive r f | _ -> ()

let leaf_nonnegative (p:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript)
  (src:A.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat) (x:C.x25519_private)
  (k:Key.resume) (miss:Atlas.KeySchedule.Adaptive.code) (test:S.result (bool & TLS.Components.state) -> Tot real) (d:Draw.draw) :
  Lemma (requires forall z. 0.0R <=. test z) (ensures 0.0R <=. Key.leaf p f parse src fuel ep av cap x k miss test d) =
  let s = Ex.written f x TLS.Components.initial in let step = F.step p f parse in
  match d with | None -> positive (S.run miss step s) test | Some v ->
    let y = Game.exponent v in let out = Game.native src fuel ep av cap d in
    match out.issued with | None -> positive (S.run miss step (Ex.written f y s)) test | Some (server,raw) ->
      let t = Atlas.KeySchedule.Encoding.from_bytes raw in
      let nodes = Atlas.KeySchedule.NoPSKExecution.make_nodes (DH.encode (f.public x)) server t t in
      DH.honest_shared f x y;
      let m = Atlas.KeySchedule.Derivations.atlas (Some?.v (f.shared x (f.public y))) raw raw in
      let kc,ks = Key.answers nodes m in
      positive (S.run (k out kc ks) step (Atlas.KeySchedule.Plan.finish p (Ex.combined f x y)
        (Atlas.KeySchedule.NoPSKExecution.handshake_witnesses nodes m))) test

// Only issued receipts need a controller simulation. In particular an RNG
// failure and the reserved ServerHello random are not charged as successes.
let compare (b:N.limits) (kernel:N.kernel Local.local) (a:N.strategy) (remaining:nat)
  (h:H.hash) (i j:nat{i < j}) (server offered cap:nat)
  (st:T.state Local.local{L.length st.past == j /\ cap <= st.world.output_left}) (c:U.cell st server)
  (src:A.source) (ticks:pos) (ep:M.endpoint src ticks{ep == c.local})
  (p:TLS.Crypto.primitives{Prim.agrees Bound.max_transcript_len p}) (f:X.functions{X.realizes f})
  (parse:TLS.Check.transcript{Tr.agrees Bound.max_transcript_len parse}) (x:C.x25519_private)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RT.trace)
  (run:Draw.draw -> Tot (N.quantum Local.local N.Server (min offered (B.length c.pending)) cap))
  (k:Key.resume) (miss:Atlas.KeySchedule.Adaptive.code) (test:S.result (bool & TLS.Components.state) -> Tot real) :
  Lemma (requires (let av = min offered (B.length c.pending) in
    Hello.classical ep.conn x /\ not (BH.uses_hybrid_flight ep.conn) /\ (forall z. 0.0R <=. test z) /\
    (forall d. run d == M.issue src ticks ep av cap d) /\
    (forall v. Some? (Game.native src ticks ep av cap (Some v)).issued ==>
      U.after b kernel a remaining h i j server offered cap st c (run (Some v)) <=.
      Key.leaf p f parse src ticks ep av cap x k miss test (Some v))))
    (ensures (let prog = Key.turn (Sel.fresh [] 128) (Hello.builder (Hello.header_of ep.conn))
      (SH.ready ep.conn) (SH.send_room ep.conn) cap ticks (DH.encode (f.public x)) k miss in
      U.draw_score run rng hist (U.after b kernel a remaining h i j server offered cap st c) <=.
      D.expect (S.run prog (F.step p f parse) (Ex.written f x TLS.Components.initial)) test)) =
  let av = min offered (B.length c.pending) in let build = Hello.builder (Hello.header_of ep.conn) in
  let native v = U.after b kernel a remaining h i j server offered cap st c (run (Some v)) in
  let core v = Key.leaf p f parse src ticks ep av cap x k miss test (Some v) in
  Mass.scored b kernel a remaining h i j server offered cap st c src ticks ep f x rng policy hist run;
  let one (v:B.bytes_of_len 128) : Lemma (native v <=. core v +. 0.0R) =
    if None? (Game.native src ticks ep av cap (Some v)).issued then (
      Game.agrees src ticks ep av cap f x build (Some v);
      U.unissued b kernel a remaining h i j server offered cap st c (run (Some v));
      let pre = Ex.written f (Game.exponent v) (Ex.written f x TLS.Components.initial) in
      positive (S.run miss (F.step p f parse) pre) test) in
  FStar.Classical.forall_intro one;
  D.supported_all (E.sample 128) (fun v -> native v <=. core v +. 0.0R);
  G.plus (E.sample 128) native core 0.0R;
  uniform p f parse src ticks ep av cap x build k miss test
