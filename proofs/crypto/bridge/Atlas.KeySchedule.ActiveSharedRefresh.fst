module Atlas.KeySchedule.ActiveSharedRefresh

open FStar.Real
module Prior = Atlas.KeySchedule.ActiveSharedPreplay
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module Hello = Atlas.KeySchedule.ActivePairHello
module M = Atlas.KeySchedule.ActiveMixedRefresh
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module RNG = Atlas.KeySchedule.RandomTrace
module E = Atlas.KeySchedule.Entropy
module Factor = Atlas.KeySchedule.EntropyFactor
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module X = Atlas.KeySchedule.X25519
module DB = TLS.Components
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module L = FStar.List.Tot
module BH = TLS13.Impl.Server.Driver.BufferedHandshake

type draw = option (B.bytes_of_len 128)
let hit (f:X.functions) (s:DB.state) (d:draw) = match d with
  | None -> false
  | Some v -> Prior.hits (Prior.public f) (Prior.prior s) (Flight.exponent v)

let risk (f:X.functions) (s:DB.state) =
  Prior.charge #C.x25519_private (E.sample 32) (Prior.public f) (Prior.prior s)

let only_seed (ok:C.x25519_private -> Tot real) (_:B.bytes_of_len 32) (seed:C.x25519_private) (_:B.bytes_of_len 64) = ok seed
let observe_seed (ok:C.x25519_private -> Tot real) (d:draw) = match d with | None -> 0.0R | Some v -> ok (Flight.exponent v)

let seed_mean (w:D.weight) (ok:C.x25519_private -> Tot real) :
  Lemma (D.expect (E.attempt 128 w) (observe_seed ok) == (1.0R -. D.weight_value w) *. D.expect (E.sample 32) ok) =
  E.normalized 32; E.normalized 64;
  let row (r:B.bytes_of_len 32) : Lemma (D.expect #(B.bytes_of_len 32) (E.sample 32)
    (fun seed -> D.expect (E.sample 64) (only_seed ok r seed)) == D.expect #(B.bytes_of_len 32) (E.sample 32) ok) =
    let one (seed:C.x25519_private) : Lemma (D.expect (E.sample 64) (only_seed ok r seed) == ok seed) =
      D.expect_ext (E.sample 64) (only_seed ok r seed) (fun _ -> ok seed);
      Factor.constant (E.sample 64) (ok seed) in
    FStar.Classical.forall_intro one;
    D.expect_ext #(B.bytes_of_len 32) (E.sample 32) (fun seed -> D.expect (E.sample 64) (only_seed ok r seed)) ok in
  FStar.Classical.forall_intro row;
  D.expect_ext #(B.bytes_of_len 32) (E.sample 32) (fun r -> D.expect #(B.bytes_of_len 32) (E.sample 32)
    (fun seed -> D.expect (E.sample 64) (only_seed ok r seed))) (fun _ -> D.expect #(B.bytes_of_len 32) (E.sample 32) ok);
  Factor.constant #(B.bytes_of_len 32) (E.sample 32) (D.expect #(B.bytes_of_len 32) (E.sample 32) ok);
  Atlas.KeySchedule.EntropyPartition.server_attempt w 0.0R (only_seed ok);
  D.expect_ext (E.attempt 128 w) (fun d -> match d with | None -> 0.0R | Some v ->
    only_seed ok (FStar.Seq.slice v 0 32) (FStar.Seq.slice v 32 64) (FStar.Seq.slice v 64 128)) (observe_seed ok)

private let hit_mean (w:D.weight) (f:X.functions) (s:DB.state) :
  Lemma (D.probability #draw (E.attempt 128 w) (hit f s) == (1.0R -. D.weight_value w) *.
    D.probability #C.x25519_private (E.sample 32) (Prior.hits (Prior.public f) (Prior.prior s))) =
  let ok = D.indicator #C.x25519_private (Prior.hits (Prior.public f) (Prior.prior s)) in
  seed_mean w (D.indicator #C.x25519_private (Prior.hits (Prior.public f) (Prior.prior s)));
  let one (v:draw) : Lemma (observe_seed ok v == D.indicator (hit f s) v) = match v with | None | Some _ -> () in
  FStar.Classical.forall_intro one;
  D.expect_ext #draw (E.attempt 128 w)
    (observe_seed (D.indicator #C.x25519_private (Prior.hits (Prior.public f) (Prior.prior s)))) (D.indicator (hit f s))

private let discount (w:D.weight) (v:real{0.0R <=. v}) : Lemma ((1.0R -. D.weight_value w) *. v <=. v) = ()
private let transfer (w:D.weight) (a b x y:real) :
  Lemma (requires a == b /\ b == (1.0R -. D.weight_value w) *. x /\ x == y)
    (ensures a == (1.0R -. D.weight_value w) *. y) = ()

let attempted (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions) (s:DB.state)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RNG.trace) :
  Lemma (let w = policy (TLS13.Crypto.RandomTrace.public_history hist) 128 in
    D.probability #draw (rng hist 128) (hit f s) ==
      (1.0R -. D.weight_value w) *. D.probability (Prior.generated p parse f s) Prior.event /\
    D.probability #draw (rng hist 128) (hit f s) <=. risk f s) =
  let w = policy (TLS13.Crypto.RandomTrace.public_history hist) 128 in
  hit_mean w f s;
  assert (D.probability #draw (rng hist 128) (hit f s) == D.probability #draw (E.attempt 128 w) (hit f s));
  Prior.exposure p parse f s; D.probability_bounds (Prior.generated p parse f s) Prior.event;
  transfer (policy (TLS13.Crypto.RandomTrace.public_history hist) 128)
    (D.probability #draw (rng hist 128) (hit f s)) (D.probability #draw (E.attempt 128 w) (hit f s))
    (D.probability #C.x25519_private (E.sample 32) (Prior.hits (Prior.public f) (Prior.prior s)))
    (D.probability (Prior.generated p parse f s) Prior.event);
  discount w (D.probability (Prior.generated p parse f s) Prior.event)

// A refresh draw hitting any listed share, not just the DH-log endpoints.
let guard (s:DB.state) (xs:list nat) = L.append (Prior.prior s) xs
let guarded_hit (f:X.functions) (s:DB.state) (xs:list nat) (d:draw) = match d with
  | None -> false
  | Some v -> Prior.hits (Prior.public f) (guard s xs) (Flight.exponent v)
let guarded_risk (f:X.functions) (s:DB.state) (xs:list nat) =
  Prior.charge #C.x25519_private (E.sample 32) (Prior.public f) (guard s xs)

let widen (f:X.functions) (s:DB.state) (xs:list nat) (d:draw) : Lemma (hit f s d ==> guarded_hit f s xs d) =
  match d with | None -> () | Some v -> L.append_mem (Prior.prior s) xs (Prior.public f (Flight.exponent v))

let attempted_guard (f:X.functions) (s:DB.state) (xs:list nat)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RNG.trace) :
  Lemma (D.probability #draw (rng hist 128) (guarded_hit f s xs) <=. guarded_risk f s xs) =
  let w = policy (TLS13.Crypto.RandomTrace.public_history hist) 128 in
  let ys = guard s xs in
  let ok = D.indicator #C.x25519_private (Prior.hits (Prior.public f) ys) in
  seed_mean w ok;
  let one (v:draw) : Lemma (observe_seed ok v == D.indicator (guarded_hit f s xs) v) = match v with | None | Some _ -> () in
  FStar.Classical.forall_intro one;
  D.expect_ext #draw (E.attempt 128 w) (observe_seed ok) (D.indicator (guarded_hit f s xs));
  assert (D.probability #draw (rng hist 128) (guarded_hit f s xs) == D.probability #draw (E.attempt 128 w) (guarded_hit f s xs));
  Prior.bound #C.x25519_private (E.sample 32) (Prior.public f) ys;
  D.probability_bounds #C.x25519_private (E.sample 32) (Prior.hits (Prior.public f) ys);
  discount w (D.probability #C.x25519_private (E.sample 32) (Prior.hits (Prior.public f) ys))

let issued (s:DB.state) (r:Flight.receipt) =
  match r.issued with | None -> false | Some (pk,_) -> L.mem pk (Prior.prior s)

private let subevent (#a:Type0) (d:D.dist a) (small:a -> GTot bool) (big:a -> Tot bool) :
  Lemma (requires forall v. small v ==> big v)
    (ensures G.probability d small <=. D.probability d big) =
  D.supported_all d (fun v -> G.indicator small v <=. D.indicator big v +. 0.0R);
  G.plus d (G.indicator small) (D.indicator big) 0.0R;
  D.supported_all d (fun v -> D.indicator big v == D.indicator big v);
  G.agrees d (D.indicator big) (D.indicator big)

let peer_preplay (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions{X.realizes f}) (s:DB.state)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RNG.trace)
  (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat) (peer:C.x25519_public) :
  Lemma (requires Hello.peer_selected ep.conn peer /\ not (BH.uses_hybrid_flight ep.conn))
    (ensures G.probability #draw (rng hist 128) (fun d -> issued s (Flight.native src fuel ep av cap d)) <=. risk f s) =
  let one (v:draw) : Lemma (issued s (Flight.native src fuel ep av cap v) ==> hit f s v) =
    Flight.peer_receipt src fuel ep av cap f peer (Hello.builder (Hello.header_of ep.conn)) v;
    match v with | None -> () | Some material ->
      let random = FStar.Seq.slice material 0 32 in
      if random = TLS13.Wire.Generated.ServerHello_body.serverHello_body_cst then () else () in
  FStar.Classical.forall_intro one;
  subevent #draw (rng hist 128) (fun v -> issued s (Flight.native src fuel ep av cap v)) (hit f s);
  attempted p parse f s rng policy hist

let native (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions{X.realizes f}) (s:DB.state)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RNG.trace)
  (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (av cap:nat) (client:C.x25519_private) :
  Lemma (requires Hello.classical ep.conn client /\ not (BH.uses_hybrid_flight ep.conn))
    (ensures G.probability #draw (rng hist 128) (fun d -> issued s (Flight.native src fuel ep av cap d)) <=. risk f s) =
  peer_preplay p parse f s rng policy hist src fuel ep av cap (f.public client)

module Stop = SSProve.Stopped
module Step = Atlas.KeySchedule.ActiveFocusedDH
module Refresh = Atlas.KeySchedule.ActiveFocusedRefresh
module Ex = Atlas.KeySchedule.DHExecution
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module DH = Atlas.KeySchedule.DH
module O = SSProve.Oracle
module Seq = FStar.Seq

type end_of_turn = Stop.result (Flight.receipt & DB.state)
let endpoint (f:X.functions) (s:DB.state) (build:Flight.builder) (ready room:bool)
  (cap:nat) (fuel:pos) (v:draw) : end_of_turn =
  match v with
  | None -> Stop.Normal (Flight.failed,s)
  | Some material ->
    let random = Seq.slice material 0 32 in let seed = Flight.exponent material in
    Stop.Normal (Flight.finish build ready room cap fuel random (DH.encode (f.public seed)),Ex.written f seed s)

// The marginal includes the private store, so an adaptive suffix can run
// from the actual Generate write, even when no ServerHello was issued.
let marginal (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions) (s:DB.state)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RNG.trace)
  (build:Flight.builder) (ready room:bool) (cap:nat) (fuel:pos) :
  Lemma (D.equivalent #end_of_turn (D.map #draw #end_of_turn (endpoint f s build ready room cap fuel) (rng hist 128))
    (Stop.run (Flight.turn (policy (TLS13.Crypto.RandomTrace.public_history hist) 128) build ready room cap fuel)
      (Step.step p f parse) s)) =
  let k = Flight.sent build ready room cap fuel in let fail : Step.code Flight.receipt = O.Ret Flight.failed in
  let one (obs:end_of_turn -> Tot real) : Lemma
    (D.expect #end_of_turn (D.map #draw #end_of_turn (endpoint f s build ready room cap fuel) (rng hist 128)) obs ==
     D.expect (Stop.run (Flight.turn (policy (TLS13.Crypto.RandomTrace.public_history hist) 128) build ready room cap fuel)
       (Step.step p f parse) s) obs) =
    Refresh.measured p f parse s rng policy hist (O.Ret Flight.failed) (Flight.sent build ready room cap fuel) obs;
    let each (v:draw) : Lemma (obs (endpoint f s build ready room cap fuel v) ==
      Refresh.draw_value p f parse s fail k obs v) = match v with | None | Some _ -> () in
    FStar.Classical.forall_intro each;
    D.expect_map_as #draw #end_of_turn (rng hist 128) (endpoint f s build ready room cap fuel) obs
      (Refresh.draw_value p f parse s (O.Ret Flight.failed) (Flight.sent build ready room cap fuel) obs) in
  FStar.Classical.forall_intro one

module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module Local = Atlas.KeySchedule.ActiveBufferedEndpoint
module Pair = Atlas.KeySchedule.ActivePairRefresh

private let rec pushed (#a #b #c:Type0) (d:D.dist a) (f:a -> Tot b) (g:b -> Tot c) :
  Lemma (D.map (fun x -> g (f x)) d == D.map g (D.map f d)) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> pushed l f g; pushed r f g | _ -> ()

private let mapped_equal (#a #b:Type0) (x:D.dist a) (y:D.dist a{x == y}) (f:a -> Tot b) :
  Lemma (D.map f x == D.map f y) = ()

let advance (b:N.limits) (k:N.kernel Local.local) (sid offered cap:nat)
  (st:T.state Local.local{cap <= st.world.output_left}) (c:N.cell Local.local{st.world.at sid == Some c /\ c.live})
  (q:N.quantum Local.local c.side (min offered (B.length c.pending)) cap) : T.state Local.local =
  T.driven k st sid c (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left)
    (N.Drive sid offered cap) q

private let scheduled (b:N.limits) (k:N.kernel Local.local) (sid offered cap:nat)
  (st:T.state Local.local{cap <= st.world.output_left /\ st.world.work_left > 0}) (c:N.cell Local.local{st.world.at sid == Some c /\ c.live}) :
  Lemma (D.map #(N.quantum Local.local c.side (min offered (B.length c.pending)) cap) #(T.state Local.local)
    (advance b k sid offered cap st c)
    (k.drive c.side c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left))
    == T.step b k st (N.Drive sid offered cap)) =
  T.driven_step b k st sid offered cap c;
  D.bind_ext #(N.quantum Local.local c.side (min offered (B.length c.pending)) cap) #(T.state Local.local)
    (k.drive c.side c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left))
    (T.drive_result k st sid c (min offered (B.length c.pending)) cap (min b.per_drive st.world.work_left) (N.Drive sid offered cap))
    (fun q -> D.Return (advance b k sid offered cap st c q))

let native_marginal (#v:Type0) (b:N.limits) (k:N.kernel Local.local) (sid offered cap:nat)
  (st:T.state Local.local{cap <= st.world.output_left /\ st.world.work_left > 0}) (c:N.cell Local.local{st.world.at sid == Some c /\ c.live})
  (run:v -> Tot (N.quantum Local.local c.side (min offered (B.length c.pending)) cap)) (d:D.dist v) :
  Lemma (requires (let n = min offered (B.length c.pending) in
    D.map #v #(N.quantum Local.local c.side n cap) run d ==
      k.drive c.side c.local st.world.rng (B.take n c.pending) cap (min b.per_drive st.world.work_left)))
    (ensures D.map #v #(T.state Local.local) (fun v -> advance b k sid offered cap st c (run v)) d == T.step b k st (N.Drive sid offered cap)) =
  scheduled b k sid offered cap st c;
  mapped_equal #(N.quantum Local.local c.side (min offered (B.length c.pending)) cap) #(T.state Local.local)
    (D.map #v #(N.quantum Local.local c.side (min offered (B.length c.pending)) cap) run d)
    (k.drive c.side c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left))
    (advance b k sid offered cap st c);
  pushed #v #(N.quantum Local.local c.side (min offered (B.length c.pending)) cap) #(T.state Local.local)
    d run (advance b k sid offered cap st c)

let coupled (b:N.limits) (k:N.kernel Local.local) (sid offered cap:nat)
  (st:T.state Local.local{cap <= st.world.output_left /\ st.world.work_left > 0}) (c:Pair.cell st sid)
  (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel{ep == c.local}) (client:C.x25519_private)
  (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions{X.realizes f}) (s:DB.state)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy})
  (hist:RNG.trace{TLS13.Crypto.RandomTrace.public_history hist == st.world.rng})
  (run:draw -> Tot (N.quantum Local.local c.side (min offered (B.length c.pending)) cap)) (build:Flight.builder) :
  Lemma (requires Hello.classical ep.conn client /\ not (BH.uses_hybrid_flight ep.conn) /\
    (forall r pk. build r pk == Hello.produce (Hello.header_of ep.conn) r pk) /\
    (let n = min offered (B.length c.pending) in
      (forall v. run v == M.issue src fuel ep n cap v) /\
      D.map #draw #(N.quantum Local.local c.side n cap) run (rng hist 128) ==
      k.drive c.side c.local st.world.rng (B.take n c.pending) cap (min b.per_drive st.world.work_left)))
    (ensures (let d = rng hist 128 in let n = min offered (B.length c.pending) in
      let ready = SH.ready ep.conn in let room = SH.send_room ep.conn in
      D.map #draw #(T.state Local.local) (fun v -> advance b k sid offered cap st c (run v)) d == T.step b k st (N.Drive sid offered cap) /\
      D.equivalent #end_of_turn (D.map #draw #end_of_turn (endpoint f s build ready room cap fuel) d)
        (Stop.run (Flight.turn (policy st.world.rng 128) build ready room cap fuel) (Step.step p f parse) s) /\
      (forall v. match endpoint f s build ready room cap fuel v with | Stop.Win -> False
        | Stop.Normal (receipt,_) -> receipt == Flight.native src fuel ep n cap v /\
          receipt.reply == N.Output (run v).emitted (run v).outcome) /\
      D.probability #draw d (hit f s) <=. risk f s)) =
  native_marginal #draw b k sid offered cap st c run (rng hist 128);
  marginal p parse f s rng policy hist build (SH.ready ep.conn) (SH.send_room ep.conn) cap fuel;
  attempted p parse f s rng policy hist;
  let n = min offered (B.length c.pending) in
  introduce forall (v:draw). (match endpoint f s build (SH.ready ep.conn) (SH.send_room ep.conn) cap fuel v with
    | Stop.Win -> False | Stop.Normal (receipt,_) -> receipt == Flight.native src fuel ep n cap v /\
      receipt.reply == N.Output (run v).emitted (run v).outcome) with (
    Flight.agrees src fuel ep n cap f client build v;
    match v with | None | Some _ -> ())
