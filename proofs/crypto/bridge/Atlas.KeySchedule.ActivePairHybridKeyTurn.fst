module Atlas.KeySchedule.ActivePairHybridKeyTurn

(* The hybrid twin of [ActivePairHandshakeKeys.turn]/[exact]/[leaf], with the
   δ coupling.

   [hturn] is the Core program of the server's hybrid flight turn: Core's
   responder Generate(30 + client) draws the server key, the receipt is
   produced, and on an issued ServerHello the program runs Combine and the
   no-PSK handshake schedule, then resumes with both handshake keys.

   [hexact]: in the checked Core game started from the client's written
   exponent, the program's value is the expectation, over the real 128-byte
   draw, of [hcore]: the resumption at the Core material, which is the
   client's real key schedule on its 64-byte secret
   ([ActivePairHybridHandshakeKeys.client_material]).

   [hreal] resumes at the server's real key schedule on its own 64-byte
   secret.  The two leaves agree off [HybridPairDelta.pair_bad]
   ([hcoupled]), so for scores in [0,1] they differ by at most the
   probability of a decapsulation failure for the client's key
   ([hdelta]: ≤ [HybridPairDelta.bad_given f csk], whose average over the
   client's key is ≤ δ by [HybridPairDelta.pair_bad_probability]). *)

open FStar.Real
module A = Atlas.KeySchedule.Adaptive
module Exec = Atlas.KeySchedule.AdaptiveExecution
module F = Atlas.KeySchedule.ActiveFocusedHybridDH
module FR = Atlas.KeySchedule.ActiveFocusedHybridRefresh
module G = Atlas.KeySchedule.ActivePairHelloGame
module HG = Atlas.KeySchedule.ActivePairHybridHelloGame
module HK = Atlas.KeySchedule.ActivePairHybridHandshakeKeys
module HC = Atlas.KeySchedule.ActivePairHybridCheckpoint
module K0 = Atlas.KeySchedule.ActivePairHandshakeKeys
module Hello = Atlas.KeySchedule.ActivePairHello
module HDX = Atlas.KeySchedule.HybridDHExecution
module Share = Atlas.KeySchedule.HybridServerShare
module Delta = Atlas.KeySchedule.HybridPairDelta
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module Enc = Atlas.KeySchedule.Encoding
module N = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module MA = Atlas.KeySchedule.DerivationsAny
module Plan = Atlas.KeySchedule.Plan
module Prim = Atlas.KeySchedule.Primitives
module Tr = Atlas.KeySchedule.Transcript
module Core = TLS.Core
module BC = TLS.Components
module KS = TLS.Store
module C = TLS13.Crypto.Spec
module KX = TLS13.Crypto.Kex.Spec
module O = SSProve.Oracle
module S = SSProve.Stopped
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module L = FStar.List.Tot
module Seq = FStar.Seq
module TB = TLS13.Bytes
module Sentinel = TLS13.Wire.Generated.ServerHello_body
module Bound = TLS13.Impl.ConnectionState.Bounds
module RNG = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module Ghost = Atlas.KeySchedule.ActiveGhostScore
module U = Atlas.KeySchedule.Entropy

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

type resume = HK.resume G.receipt

let hroute (client:K.client_share) (out:G.receipt) (k:resume) (miss:A.code) : A.code =
  match out.G.issued with
  | None -> miss
  | Some (server,t) -> HK.route (DH.encode_bytes client) server (Enc.from_bytes t) out k

let hsent (build:HG.hbuilder) (ready room:bool) (cap:nat) (fuel:pos) (client:K.client_share)
  (k:resume) (miss:A.code) : FR.next bool =
  fun r pk _ -> hroute client (HG.hfinish build ready room cap fuel r pk) k miss

let hturn (w:D.weight) (build:HG.hbuilder) (ready room:bool) (cap:nat) (fuel:pos) (client:K.client_share)
  (k:resume) (miss:A.code) : A.code =
  FR.refresh w miss client (hsent build ready room cap fuel client k miss)

(* The builder's transcripts are no-PSK transcripts binding the Core
   hybrid pair (discharged for the driver's builder by [authorized]). *)
let compatible_builder (parse:TLS.Check.transcript) (build:HG.hbuilder) (ready room:bool)
  (client:K.client_share) : prop =
  forall (r:C.secret) (server:K.server_share).
    (ready && room && r <> Sentinel.serverHello_body_cst) ==>
    (let raw = (build r server).Hello.transcript in
     TB.length raw <= Bound.max_transcript_len /\
     N.compatible parse (DH.encode_bytes client) (DH.response_encode client server)
       (Enc.from_bytes raw) (Enc.from_bytes raw))

(* The leaf for a draw, at a material choice [mat ssk server raw]. *)
let hleaf_at (p:TLS.Crypto.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript) (s0:BC.state)
  (csk:K.client_private) (build:HG.hbuilder) (ready room:bool) (cap:nat) (fuel:pos)
  (k:resume) (miss:A.code) (test:S.result (bool & BC.state) -> Tot real)
  (mat:K.server_private -> K.server_share -> TB.bytes -> GTot Mat.material)
  (d:option (TB.bytes_of_len 128)) : GTot real =
  let client = f.X.kem.K.client_public csk in
  let step = F.step p f pq parse in
  match d with
  | None -> D.expect (S.run miss step (HDX.written_initiator f csk s0)) test
  | Some v ->
    let ssk : K.server_private = Seq.slice v 64 128 in
    match KX.kex_server_share C.KexX25519MLKEM768 ssk client with
    | None -> 0.0R
    | Some server ->
      let out = HG.hfinish build ready room cap fuel (Seq.slice v 0 32) (DH.response_encode client server) in
      match out.G.issued with
      | None -> D.expect (S.run miss step (HDX.pair_written_at s0 f csk ssk server)) test
      | Some (_,raw) ->
        let u = HDX.client_pub f csk in let y = HDX.response f csk server in
        let t = Enc.from_bytes raw in let nodes = N.make_nodes u y t t in
        let m = mat ssk server raw in
        let kc,ks = K0.answers nodes m in
        D.expect (S.run (k out kc ks) step
          (Plan.finish p (HDX.pair_combined_at s0 f csk ssk server) (N.handshake_witnesses nodes m))) test

(* Core's material: the schedule on the installed (client) secret. *)
let core_material (p:TLS.Crypto.primitives) (f:X.functions) (csk:K.client_private)
  (_:K.server_private) (server:K.server_share) (raw:TB.bytes) : GTot Mat.material =
  let t = Enc.from_bytes raw in
  Mat.no_psk p (DH.client_secret f f.X.kem csk server) t t

(* The server's real material: its own 64-byte secret's schedule. *)
let real_material (p:TLS.Crypto.primitives) (f:X.functions) (csk:K.client_private)
  (ssk:K.server_private) (server:K.server_share) (raw:TB.bytes) : GTot Mat.material =
  match KX.kex_server_shared C.KexX25519MLKEM768 ssk (f.X.kem.K.client_public csk) with
  | Some w -> MA.atlas_any w raw raw
  | None -> core_material p f csk ssk server raw

let hcore p f pq parse s0 csk build ready room cap fuel k miss test =
  hleaf_at p f pq parse s0 csk build ready room cap fuel k miss test (core_material p f csk)

let hreal p f pq parse s0 csk build ready room cap fuel k miss test =
  hleaf_at p f pq parse s0 csk build ready room cap fuel k miss test (real_material p f csk)

(* The δ event on the draw. *)
let dbad (f:X.functions) (csk:K.client_private) (d:option (TB.bytes_of_len 128)) : bool =
  match d with None -> false | Some v -> Delta.pair_bad f csk (Seq.slice v 64 128)

module J = TLS.MappingCorrespondence
module MDH = Atlas.KeySchedule.MultiDH

private let one_draw (p:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (pq:bool) (parse:TLS.Check.transcript) (s0:BC.state)
  (csk:K.client_private) (build:HG.hbuilder) (ready room:bool) (cap:nat) (fuel:pos)
  (k:resume) (miss:A.code) (test:S.result (bool & BC.state) -> Tot real) (d:option (TB.bytes_of_len 128)) :
  Lemma (requires HDX.clean s0 /\ compatible_builder parse build ready room (f.X.kem.K.client_public csk))
    (ensures (let client = f.X.kem.K.client_public csk in
      FR.draw_value p f pq parse (HDX.written_initiator f csk s0) miss client
        (hsent build ready room cap fuel client k miss) test d ==
      hcore p f pq parse s0 csk build ready room cap fuel k miss test d)) =
  let client = f.X.kem.K.client_public csk in
  match d with
  | None -> ()
  | Some v ->
    let ssk : K.server_private = Seq.slice v 64 128 in
    let r : C.secret = Seq.slice v 0 32 in
    match KX.kex_server_share C.KexX25519MLKEM768 ssk client with
    | None -> ()
    | Some server ->
      let y = DH.response_encode client server in
      assert (J.write_exponent (HDX.written_initiator f csk s0) y (DH.encode_bytes ssk) ==
        HDX.pair_written_at s0 f csk ssk server);
      MDH.response_roundtrip client server;
      let out = HG.hfinish build ready room cap fuel r y in
      match out.G.issued with
      | None -> ()
      | Some (_,raw) ->
        assert (raw == (build r server).Hello.transcript);
        HK.route_real p f pq parse s0 csk ssk server (Enc.from_bytes raw) out k test

let hexact (p:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (pq:bool) (parse:TLS.Check.transcript) (s0:BC.state)
  (csk:K.client_private) (build:HG.hbuilder) (ready room:bool) (cap:nat) (fuel:pos)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RT.trace)
  (k:resume) (miss:A.code) (test:S.result (bool & BC.state) -> Tot real) :
  Lemma (requires HDX.clean s0 /\ compatible_builder parse build ready room (f.X.kem.K.client_public csk))
    (ensures (let client = f.X.kem.K.client_public csk in
      let prog = hturn (policy (RT.public_history hist) 128) build ready room cap fuel client k miss in
      D.expect (S.run prog (F.step p f pq parse) (HDX.written_initiator f csk s0)) test ==
        Ghost.expect (rng hist 128) (hcore p f pq parse s0 csk build ready room cap fuel k miss test))) =
  let client = f.X.kem.K.client_public csk in
  let s = HDX.written_initiator f csk s0 in
  let cont = hsent build ready room cap fuel client k miss in
  Share.honest_initiator f csk;
  FR.exact p f pq parse s rng policy hist miss client cont test;
  let obs = FR.draw_value p f pq parse s miss client cont test in
  let target = hcore p f pq parse s0 csk build ready room cap fuel k miss test in
  let each (d:option (TB.bytes_of_len 128)) : Lemma (target d == obs d) =
    one_draw p f pq parse s0 csk build ready room cap fuel k miss test d in
  FStar.Classical.forall_intro each;
  D.supported_all (rng hist 128) (fun d -> target d == obs d);
  Ghost.agrees (rng hist 128) target obs

(* ---------------------------------------------------------------------- *)
(* The δ coupling.                                                          *)

let hcoupled (p:TLS.Crypto.primitives{Prim.agrees Bound.max_transcript_len p})
  (f:X.functions{X.realizes f}) (pq:bool) (parse:TLS.Check.transcript) (s0:BC.state)
  (csk:K.client_private) (build:HG.hbuilder) (ready room:bool) (cap:nat) (fuel:pos)
  (k:resume) (miss:A.code) (test:S.result (bool & BC.state) -> Tot real) (d:option (TB.bytes_of_len 128)) :
  Lemma (requires HDX.clean s0 /\ compatible_builder parse build ready room (f.X.kem.K.client_public csk) /\ not (dbad f csk d))
    (ensures hcore p f pq parse s0 csk build ready room cap fuel k miss test d ==
      hreal p f pq parse s0 csk build ready room cap fuel k miss test d) =
  let client = f.X.kem.K.client_public csk in
  match d with
  | None -> ()
  | Some v ->
    let ssk : K.server_private = Seq.slice v 64 128 in
    let r : C.secret = Seq.slice v 0 32 in
    Share.kex_share f.X.kem ssk client;
    Share.kex_shared f.X.kem ssk client;
    match KX.kex_server_share C.KexX25519MLKEM768 ssk client with
    | None -> ()
    | Some server ->
      let y = DH.response_encode client server in
      MDH.response_roundtrip client server;
      let out = HG.hfinish build ready room cap fuel r y in
      match out.G.issued with
      | None -> ()
      | Some (_,raw) ->
        assert (raw == (build r server).Hello.transcript);
        HK.server_material Bound.max_transcript_len p f csk ssk raw raw;
        assert (core_material p f csk ssk server raw == real_material p f csk ssk server raw)

private let mix (pr a b c e g h:real) : Lemma
  (requires 0.0R <=. pr /\ pr <=. 1.0R /\ a <=. b +. c /\ e <=. g +. h)
  (ensures pr *. a +. (1.0R -. pr) *. e <=. (pr *. b +. (1.0R -. pr) *. g) +. (pr *. c +. (1.0R -. pr) *. h)) = ()

let rec ghost_up_to_bad (#a:Type0) (d:D.dist a) (u v:a -> GTot real) (bad:a -> Tot bool) :
  Lemma (requires forall x. 0.0R <=. u x /\ u x <=. 1.0R /\ 0.0R <=. v x /\ v x <=. 1.0R /\
      (not (bad x) ==> u x == v x))
    (ensures Ghost.expect d u <=. Ghost.expect d v +. D.probability d bad) (decreases d) =
  match d with
  | D.Return _ | D.Abort -> ()
  | D.Choice l r -> ghost_up_to_bad l u v bad; ghost_up_to_bad r u v bad
  | D.Weighted w l r ->
    ghost_up_to_bad l u v bad; ghost_up_to_bad r u v bad;
    mix (D.weight_value w) (Ghost.expect l u) (Ghost.expect l v) (D.probability l bad)
      (Ghost.expect r u) (Ghost.expect r v) (D.probability r bad)

let unit (#a:Type0) (test:a -> Tot real) : prop = forall x. 0.0R <=. test x /\ test x <=. 1.0R

private let leaf_unit (p:TLS.Crypto.primitives) (f:X.functions) (pq:bool) (parse:TLS.Check.transcript) (s0:BC.state)
  (csk:K.client_private) (build:HG.hbuilder) (ready room:bool) (cap:nat) (fuel:pos)
  (k:resume) (miss:A.code) (test:S.result (bool & BC.state) -> Tot real)
  (mat:K.server_private -> K.server_share -> TB.bytes -> GTot Mat.material) (d:option (TB.bytes_of_len 128)) :
  Lemma (requires unit test)
    (ensures (let x = hleaf_at p f pq parse s0 csk build ready room cap fuel k miss test mat d in 0.0R <=. x /\ x <=. 1.0R)) =
  let client = f.X.kem.K.client_public csk in
  let step = F.step p f pq parse in
  match d with
  | None -> D.expect_bounds (S.run miss step (HDX.written_initiator f csk s0)) test
  | Some v ->
    let ssk : K.server_private = Seq.slice v 64 128 in
    match KX.kex_server_share C.KexX25519MLKEM768 ssk client with
    | None -> ()
    | Some server ->
      let out = HG.hfinish build ready room cap fuel (Seq.slice v 0 32) (DH.response_encode client server) in
      match out.G.issued with
      | None -> D.expect_bounds (S.run miss step (HDX.pair_written_at s0 f csk ssk server)) test
      | Some (_,raw) ->
        let u = HDX.client_pub f csk in let y = HDX.response f csk server in
        let t = Enc.from_bytes raw in let nodes = N.make_nodes u y t t in
        let m = mat ssk server raw in
        let kc,ks = K0.answers nodes m in
        D.expect_bounds (S.run (k out kc ks) step
          (Plan.finish p (HDX.pair_combined_at s0 f csk ssk server) (N.handshake_witnesses nodes m))) test

private let const_expect (n:nat) (c:real) : Lemma (D.expect (U.sample n) (fun _ -> c) == c) =
  U.normalized n;
  D.expect_scale (U.sample n) c (fun _ -> 1.0R);
  D.expect_ext (U.sample n) (fun _ -> c *. 1.0R) (fun _ -> c)

private let shrink (wv c:real) : Lemma (requires 0.0R <=. wv /\ wv <=. 1.0R /\ 0.0R <=. c)
  (ensures wv *. 0.0R +. (1.0R -. wv) *. c <=. c) = ()

(* The probability of the δ event under the server's draw. *)
let dbad_probability (f:X.functions) (csk:K.client_private)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RT.trace) :
  Lemma (D.probability (rng hist 128) (dbad f csk) <=. Delta.bad_given f csk) =
  let w = policy (RT.public_history hist) 128 in
  let bad = D.indicator (Delta.pair_bad f csk) in
  let test (_ _:TB.bytes_of_len 32) (ssk:TB.bytes_of_len 64) : real = bad ssk in
  assert (D.probability (rng hist 128) (dbad f csk) ==
    D.probability (RNG.ideal_source policy hist 128) (dbad f csk));
  D.expect_ext (RNG.ideal_source policy hist 128) (D.indicator (dbad f csk))
    (fun result -> match result with | None -> 0.0R | Some bytes ->
      test (Seq.slice bytes 0 32) (Seq.slice bytes 32 64) (Seq.slice bytes 64 128));
  assert (RNG.ideal_source policy hist 128 == U.attempt 128 w);
  Atlas.KeySchedule.EntropyPartition.server_attempt w 0.0R test;
  let c = Delta.bad_given f csk in
  D.expect_bounds (U.sample 64) bad;
  let leaf (r seed:TB.bytes_of_len 32) : Lemma (D.expect (U.sample 64) (test r seed) == c) =
    D.expect_ext (U.sample 64) (test r seed) bad;
    assert (c == D.expect (U.sample 64) bad) in
  FStar.Classical.forall_intro_2 leaf;
  let inner (r:TB.bytes_of_len 32) : Lemma (D.expect (U.sample 32) (fun seed -> D.expect (U.sample 64) (test r seed)) == c) =
    D.expect_ext (U.sample 32) (fun seed -> D.expect (U.sample 64) (test r seed)) (fun _ -> c);
    const_expect 32 c in
  FStar.Classical.forall_intro inner;
  D.expect_ext (U.sample 32) (fun r -> D.expect (U.sample 32) (fun seed -> D.expect (U.sample 64) (test r seed))) (fun _ -> c);
  const_expect 32 c;
  let wv = D.weight_value w in
  assert (D.expect (U.sample 32) (fun r -> D.expect (U.sample 32) (fun seed -> D.expect (U.sample 64) (test r seed))) == c);
  assert (D.probability (rng hist 128) (dbad f csk) == wv *. 0.0R +. (1.0R -. wv) *. c);
  shrink wv c

(* The δ coupling: for scores in [0,1], the real leaf's expectation is
   within [bad_given f csk] of the Core leaf's, in both directions. *)
let hdelta (p:TLS.Crypto.primitives{Prim.agrees Bound.max_transcript_len p})
  (f:X.functions{X.realizes f}) (pq:bool) (parse:TLS.Check.transcript) (s0:BC.state)
  (csk:K.client_private) (build:HG.hbuilder) (ready room:bool) (cap:nat) (fuel:pos)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RT.trace)
  (k:resume) (miss:A.code) (test:S.result (bool & BC.state) -> Tot real) :
  Lemma (requires HDX.clean s0 /\ unit test /\ compatible_builder parse build ready room (f.X.kem.K.client_public csk))
    (ensures (
      let core = Ghost.expect (rng hist 128) (hcore p f pq parse s0 csk build ready room cap fuel k miss test) in
      let real = Ghost.expect (rng hist 128) (hreal p f pq parse s0 csk build ready room cap fuel k miss test) in
      real <=. core +. Delta.bad_given f csk /\ core <=. real +. Delta.bad_given f csk)) =
  let u = hcore p f pq parse s0 csk build ready room cap fuel k miss test in
  let v = hreal p f pq parse s0 csk build ready room cap fuel k miss test in
  let facts (d:option (TB.bytes_of_len 128)) : Lemma
    (0.0R <=. u d /\ u d <=. 1.0R /\ 0.0R <=. v d /\ v d <=. 1.0R /\ (not (dbad f csk d) ==> u d == v d)) =
    leaf_unit p f pq parse s0 csk build ready room cap fuel k miss test (core_material p f csk) d;
    leaf_unit p f pq parse s0 csk build ready room cap fuel k miss test (real_material p f csk) d;
    if not (dbad f csk d) then hcoupled p f pq parse s0 csk build ready room cap fuel k miss test d in
  FStar.Classical.forall_intro facts;
  ghost_up_to_bad (rng hist 128) u v (dbad f csk);
  ghost_up_to_bad (rng hist 128) v u (dbad f csk);
  dbad_probability f csk rng policy hist

let hroute_budget (client:K.client_share) (o:G.receipt) (k:resume) (miss:A.code) (n:nat) :
  Lemma (requires Q.bounded miss n /\ (forall a b. Q.bounded (k o a b) n))
    (ensures Q.bounded (hroute client o k miss) (n+10)) =
  match o.G.issued with
  | None -> Q.monotone miss n (n+10)
  | Some (server,t) ->
    let u = DH.encode_bytes client in
    let bytes = Enc.from_bytes t in let nodes = N.make_nodes u server bytes [] in
    A.outputs_bounded (Plan.address nodes.N.client_handshake) (Plan.address nodes.N.server_handshake) (k o) n;
    Plan.bounded (A.handshake_commands nodes);
    assert (L.length (A.handshake_commands nodes) == 7)
      by (FStar.Tactics.norm [delta_only [`%A.handshake_commands; `%L.length]; iota; zeta]);
    Q.bind (Plan.program (A.handshake_commands nodes)) (HK.read nodes o k) 7 (n+2);
    Q.call (Core.Combine u server) (HK.combined u server bytes o k) (n+9)

let hbudget (w:D.weight) (build:HG.hbuilder) (ready room:bool) (cap:nat) (fuel:pos) (client:K.client_share)
  (k:resume) (miss:A.code) (n:nat) :
  Lemma (requires Q.bounded miss n /\ (forall o a b. Q.bounded (k o a b) n))
    (ensures Q.bounded (hturn w build ready room cap fuel client k miss) (n+11)) =
  let each (o:G.receipt) : Lemma (Q.bounded (hroute client o k miss) (n+10)) =
    hroute_budget client o k miss n in
  FStar.Classical.forall_intro each;
  Q.monotone miss n (n+10);
  FR.budget w miss client (hsent build ready room cap fuel client k miss) (n+10)

module M = Atlas.KeySchedule.ActiveMixedRefresh
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module HSF = Atlas.KeySchedule.HybridServerFlight

(* The driver's hybrid builder is compatible on an honest endpoint. *)
let authorized (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel)
  (f:X.functions) (csk:K.client_private)
  (parse:TLS.Check.transcript{Tr.agrees Bound.max_transcript_len parse}) (build:HG.hbuilder) :
  Lemma (requires HSF.honest_hello f ep.E.conn csk /\
      (forall r sh. build r sh == HG.hproduce (Hello.header_of ep.E.conn) r sh))
    (ensures compatible_builder parse build (SH.ready ep.E.conn) (HG.hroom ep.E.conn) (f.X.kem.K.client_public csk)) =
  let st = ep.E.conn in
  let client = f.X.kem.K.client_public csk in
  let each (r:C.secret) (server:K.server_share) : Lemma
    ((SH.ready st && HG.hroom st && r <> Sentinel.serverHello_body_cst) ==>
     (let raw = (build r server).Hello.transcript in
      TB.length raw <= Bound.max_transcript_len /\
      N.compatible parse (DH.encode_bytes client) (DH.response_encode client server)
        (Enc.from_bytes raw) (Enc.from_bytes raw))) =
    if SH.ready st && HG.hroom st && r <> Sentinel.serverHello_body_cst then
      HC.hauthorizes st client r server parse in
  FStar.Classical.forall_intro_2 each
