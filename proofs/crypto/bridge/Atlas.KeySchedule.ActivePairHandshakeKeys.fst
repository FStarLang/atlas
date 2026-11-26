module Atlas.KeySchedule.ActivePairHandshakeKeys

open FStar.Real
module A = Atlas.KeySchedule.Adaptive
module Exec = Atlas.KeySchedule.AdaptiveExecution
module F = Atlas.KeySchedule.ActiveFocusedDH
module G = Atlas.KeySchedule.ActivePairHelloGame
module Hello = Atlas.KeySchedule.ActivePairHello
module R = Atlas.KeySchedule.ActiveFocusedRefresh
module M = Atlas.KeySchedule.ActiveMixedRefresh
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Write = Atlas.KeySchedule.ActiveServerHelloWrite
module Ex = Atlas.KeySchedule.DHExecution
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module Enc = Atlas.KeySchedule.Encoding
module N = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module Plan = Atlas.KeySchedule.Plan
module Core = TLS.Core
module B = TLS.Components
module K = TLS.Store
module C = TLS13.Crypto.Spec
module O = SSProve.Oracle
module S = SSProve.Stopped
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module L = FStar.List.Tot
module Sentinel = TLS13.Wire.Generated.ServerHello_body
module Tr = Atlas.KeySchedule.Transcript
module Bound = TLS13.Impl.ConnectionState.Bounds

type resume = G.receipt -> A.answer -> A.answer -> A.code

let read (nodes:N.nodes) (out:G.receipt) (k:resume) (_:unit) =
  A.outputs (Plan.address nodes.client_handshake) (Plan.address nodes.server_handshake) (k out)

let keys (client server:nat) (bytes:TLS.Types.bytes) (out:G.receipt) (k:resume) =
  let nodes = N.make_nodes client server bytes [] in
  O.bind (Plan.program (A.handshake_commands nodes)) (read nodes out k)

let combined (client server:nat) (raw:TLS13.Bytes.bytes) (out:G.receipt) (k:resume) (_:TLS.Handles.handle) =
  keys client server (Enc.from_bytes raw) out k

let route (client:nat) (out:G.receipt) (k:resume) (miss:A.code) =
  match out.issued with | None -> miss | Some (server,t) ->
    O.Call (Core.Combine client server) (combined client server t out k)

let sent (build:G.builder) (ready room:bool) (cap:nat) (fuel:pos) (client:nat) (k:resume) (miss:A.code)
  (random:R.nonce) (server:nat) (_:R.aux) =
  route client (G.finish build ready room cap fuel random server) k miss

let turn (w:D.weight) (build:G.builder) (ready room:bool) (cap:nat) (fuel:pos) (client:nat) (k:resume) (miss:A.code) =
  R.refresh w miss (sent build ready room cap fuel client k miss)

private let installed (p:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript)
  (x y:C.x25519_private) (t:TLS.Types.bytes) (out:G.receipt) (k:resume) (test:S.result (bool & B.state) -> Tot real) :
  Lemma (requires N.compatible parse (DH.encode (f.public x)) (DH.encode (f.public y)) t t)
    (ensures (let u = DH.encode (f.public x) in let v = DH.encode (f.public y) in
      let s = Ex.combined f x y in let m = Mat.no_psk p (DH.shared f (DH.encode x) v) t t in
      let r = N.make_nodes u v t t in let middle = Plan.finish p s (N.handshake_witnesses r m) in
      D.expect (S.run (keys u v t out k) (F.step p f parse) s) test ==
      D.expect (S.run (k out (Exec.answer (Plan.address r.client_handshake) {K.value=m.client_handshake;honest=true})
        (Exec.answer (Plan.address r.server_handshake) {K.value=m.server_handshake;honest=true}))
        (F.step p f parse) middle) test)) =
  let u = DH.encode (f.public x) in let v = DH.encode (f.public y) in let s = Ex.combined f x y in
  let ss = DH.shared f (DH.encode x) v in let m = Mat.no_psk p ss t t in
  let r = N.make_nodes u v t t in let old = N.make_nodes u v t [] in let es = N.handshake_witnesses r m in
  N.initialized p f x y; N.materialized p s u v ss t t r; N.authorized parse u v t t r; N.commands_match r m;
  Exec.shapes u v t t old r m;
  FStar.List.Tot.Properties.append_mem_forall es (N.application_witnesses r m);
  let each (e:Plan.entry) : Lemma (L.mem e es ==> Plan.authorized parse e.operation) =
    if L.mem e es then Plan.operation_member e (N.witnesses r m) in
  FStar.Classical.forall_intro each;
  Exec.outputs p parse (DH.completion f) (Plan.finish p s es) (Plan.address old.client_handshake) (Plan.address old.server_handshake)
    {K.value=m.client_handshake;honest=true} {K.value=m.server_handshake;honest=true} (k out);
  Exec.plan_then p parse (DH.completion f) s es (A.handshake_commands old) (read old out k) test

let route_real (p:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript)
  (x y:C.x25519_private) (out:G.receipt) (k:resume) (miss:A.code) (test:S.result (bool & B.state) -> Tot real) :
  Lemma (requires (match out.issued with | None -> True | Some (v,t) -> v == DH.encode (f.public y) /\
    N.compatible parse (DH.encode (f.public x)) v (Enc.from_bytes t) (Enc.from_bytes t)))
    (ensures (let u = DH.encode (f.public x) in let v = DH.encode (f.public y) in
      let pre = Ex.written f y (Ex.written f x B.initial) in let step = F.step p f parse in
      D.expect (S.run (route u out k miss) step pre) test == (match out.issued with
      | None -> D.expect (S.run miss step pre) test
      | Some (_,raw) -> let t = Enc.from_bytes raw in let r = N.make_nodes u v t t in
        let m = Mat.no_psk p (DH.shared f (DH.encode x) v) t t in
        D.expect (S.run (k out (Exec.answer (Plan.address r.client_handshake) {K.value=m.client_handshake;honest=true})
          (Exec.answer (Plan.address r.server_handshake) {K.value=m.server_handshake;honest=true})) step
          (Plan.finish p (Ex.combined f x y) (N.handshake_witnesses r m))) test))) =
  match out.issued with | None -> () | Some (_,raw) ->
  let t = Enc.from_bytes raw in let u = DH.encode (f.public x) in let v = DH.encode (f.public y) in
  let pre = Ex.written f y (Ex.written f x B.initial) in let op = Core.Combine u v in
  Ex.combine_initialized p f x y;
  S.run_invoke op (Plan.handler p (DH.completion f)) pre;
  S.call_normal #Core.request #bool #B.state #Core.response op (combined u v raw out k)
    (F.step p f parse) pre (Ex.combined f x y) (TLS.Handles.dh_handle u v);
  assert (route u out k miss == O.Call op (combined u v raw out k));
  installed p f parse x y t out k test

module Prim = Atlas.KeySchedule.Primitives
module Draw = Atlas.KeySchedule.ActiveRefreshProgram
module RNG = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Seq = FStar.Seq
module Ghost = Atlas.KeySchedule.ActiveGhostScore

// This reference interpreter only uses the two exponents in the proof of
// the real game. The checked program above has neither exponent.
let answers (nodes:N.nodes) (m:Mat.material) =
  Exec.answer (Plan.address nodes.client_handshake) {K.value=m.client_handshake;honest=true},
  Exec.answer (Plan.address nodes.server_handshake) {K.value=m.server_handshake;honest=true}

let leaf (p:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript)
  (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat) (x:C.x25519_private)
  (k:resume) (miss:A.code) (test:S.result (bool & B.state) -> Tot real) (d:Draw.draw) : GTot real =
  let s = Ex.written f x B.initial in let step = F.step p f parse in
  match d with | None -> D.expect (S.run miss step s) test | Some v ->
  let y = Seq.slice v 32 64 in let pre = Ex.written f y s in
  let out = G.native src fuel ep av cap d in
  match out.issued with | None -> D.expect (S.run miss step pre) test | Some (server,raw) ->
    let client = DH.encode (f.public x) in let t = Enc.from_bytes raw in
    let nodes = N.make_nodes client server t t in
    DH.honest_shared f x y;
    let m = Mat.atlas (Some?.v (f.shared x (f.public y))) raw raw in
    let kc,ks = answers nodes m in
    D.expect (S.run (k out kc ks) step (Plan.finish p (Ex.combined f x y) (N.handshake_witnesses nodes m))) test

let exact (p:TLS.Crypto.primitives{Prim.agrees Bound.max_transcript_len p}) (f:X.functions{X.realizes f})
  (parse:TLS.Check.transcript{Tr.agrees Bound.max_transcript_len parse})
  (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat) (x:C.x25519_private)
  (build:G.builder{forall r pk. build r pk == Hello.produce (Hello.header_of ep.conn) r pk})
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RT.trace)
  (k:resume) (miss:A.code) (test:S.result (bool & B.state) -> Tot real) :
  Lemma (requires Hello.classical ep.conn x /\ not (BH.uses_hybrid_flight ep.conn))
    (ensures (let prog = turn (policy (RT.public_history hist) 128) build (Write.ready ep.conn) (Write.send_room ep.conn)
      cap fuel (DH.encode (f.public x)) k miss in
      D.expect (S.run prog (F.step p f parse) (Ex.written f x B.initial)) test ==
        Ghost.expect (rng hist 128) (leaf p f parse src fuel ep av cap x k miss test))) =
  let ready = Write.ready ep.conn in let room = Write.send_room ep.conn in let u = DH.encode (f.public x) in
  let cont = sent build ready room cap fuel u k miss in let s = Ex.written f x B.initial in
  let step = F.step p f parse in let obs = R.draw_value p f parse s miss cont test in
  let target = leaf p f parse src fuel ep av cap x k miss test in
  let each (d:Draw.draw) : Lemma (obs d == target d) =
    G.agrees src fuel ep av cap f x build d;
    match d with | None -> () | Some v ->
      G.sizes v;
      let r = Seq.slice v 0 32 in let y = Seq.slice v 32 64 in let pk = f.public y in
      let out = G.finish build ready room cap fuel r (DH.encode pk) in
      DH.roundtrip pk;
      (if ready && room && r <> Sentinel.serverHello_body_cst then (
        Atlas.KeySchedule.ActivePairCheckpoint.authorizes ep.conn x r pk parse;
        let raw = (build r pk).transcript in
        DH.honest_shared f x y;
        Mat.correspondence Bound.max_transcript_len p (Some?.v (f.shared x pk)) raw raw));
      route_real p f parse x y out k miss test in
  FStar.Classical.forall_intro each;
  R.measured p f parse s rng policy hist miss cont test;
  assert (D.expect (S.run (R.refresh (policy (RT.public_history hist) 128) miss cont) step s) test ==
    D.expect (rng hist 128) obs);
  D.supported_all (rng hist 128) (fun d -> target d == obs d);
  Ghost.agrees (rng hist 128) target obs

let route_budget (client:nat) (o:G.receipt) (k:resume) (miss:A.code) (n:nat) :
  Lemma (requires Q.bounded miss n /\ (forall a b. Q.bounded (k o a b) n))
    (ensures Q.bounded (route client o k miss) (n+10)) =
    match o.issued with | None -> Q.monotone miss n (n+10) | Some (server,t) ->
    let bytes = Enc.from_bytes t in let nodes = N.make_nodes client server bytes [] in
    A.outputs_bounded (Plan.address nodes.client_handshake) (Plan.address nodes.server_handshake) (k o) n;
    Plan.bounded (A.handshake_commands nodes);
    assert (L.length (A.handshake_commands nodes) == 7)
      by (FStar.Tactics.norm [delta_only [`%A.handshake_commands; `%L.length]; iota; zeta]);
    Q.bind (Plan.program (A.handshake_commands nodes)) (read nodes o k) 7 (n+2);
    Q.call (Core.Combine client server) (combined client server t o k) (n+9)

let budget (w:D.weight) (build:G.builder) (ready room:bool) (cap:nat) (fuel:pos) (client:nat)
  (k:resume) (miss:A.code) (n:nat) :
  Lemma (requires Q.bounded miss n /\ (forall o a b. Q.bounded (k o a b) n))
    (ensures Q.bounded (turn w build ready room cap fuel client k miss) (n+11)) =
  let each (o:G.receipt) : Lemma (Q.bounded (route client o k miss) (n+10)) =
    route_budget client o k miss n in
  FStar.Classical.forall_intro each;
  Q.monotone miss n (n+10);
  R.budget w miss (sent build ready room cap fuel client k miss) (n+10)
