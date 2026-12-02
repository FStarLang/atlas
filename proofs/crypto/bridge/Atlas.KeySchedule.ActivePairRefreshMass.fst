module Atlas.KeySchedule.ActivePairRefreshMass

open FStar.Real
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module E = Atlas.KeySchedule.Entropy
module RNG = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module Enc = Atlas.KeySchedule.Encoding
module Fin = Atlas.KeySchedule.Finite
module R = Atlas.KeySchedule.ActiveRefreshProgram
module M = Atlas.KeySchedule.ActiveMixedRefresh
module A = Atlas.KeySchedule.ActiveAuthBranches
module U = Atlas.KeySchedule.ActivePairRefresh
module Hello = Atlas.KeySchedule.ActivePairHello
module Game = Atlas.KeySchedule.ActivePairHelloGame
module X = Atlas.KeySchedule.X25519
module C = TLS13.Crypto.Spec
module H = Atlas.KeySchedule.ActiveCollisionReport
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module Local = Atlas.KeySchedule.ActiveBufferedEndpoint
module L = FStar.List.Tot
module BH = TLS13.Impl.Server.Driver.BufferedHandshake

#set-options "--z3rlimit 10"

private let weighted (n:nat) (w:D.weight) (test:option (B.bytes_of_len n) -> Tot real) :
  Lemma (D.expect (E.attempt n w) test == D.weight_value w *. test None +.
    (1.0R -. D.weight_value w) *. D.expect (E.sample n) (fun x -> test (Some x))) =
  D.expect_map_as #(B.bytes_of_len n) #(option (B.bytes_of_len n)) (E.sample n) (fun x -> Some x) test (fun x -> test (Some x));
  assert (E.attempt n w == D.Weighted w (D.Return None) (D.map #(B.bytes_of_len n) #(option (B.bytes_of_len n))
    (fun x -> Some x) (E.sample n))) by (FStar.Tactics.trefl ())

// The private continuation need not be a total SSProve distinguisher.
// Tabulate just its score on the finite draw to apply the source law.
let attempt (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RT.trace)
  (f:R.draw -> GTot real) :
  Lemma (let w = D.weight_value (policy (RT.public_history hist) 128) in
    G.expect (rng hist 128) f == w *. f None +. (1.0R -. w) *. G.expect (E.sample 128) (fun x -> f (Some x))) =
  let tab = Fin.tabulate 128 (fun s -> if L.length s = 128 then f (Some (Enc.to_bytes s)) else 0.0R) 0.0R in
  let no = f None in
  let test (v:R.draw) = match v with | Some s -> tab (Enc.from_bytes s) | None -> no in
  let one (v:R.draw) : Lemma (f v == test v) = match v with | Some s -> Enc.bytes_inverse s | None -> () in
  FStar.Classical.forall_intro one;
  let d = rng hist 128 in let ideal = RNG.ideal_source policy hist 128 in
  D.supported_all d (fun v -> f v == test v); G.agrees d f test;
  eliminate forall (t:RT.trace) (n:nat). D.equivalent (rng t n) (RNG.ideal_source policy t n) with hist 128;
  eliminate forall obs. D.expect d obs == D.expect ideal obs with test;
  let sample = E.sample 128 in
  D.supported_all sample (fun x -> f (Some x) == test (Some x));
  G.agrees sample (fun x -> f (Some x)) (fun x -> test (Some x));
  let w = policy (RT.public_history hist) 128 in
  weighted 128 w test

private let rec nonnegative (#s:Type0) (d:D.dist s) (v:s -> GTot real) :
  Lemma (requires forall x. 0.0R <=. v x) (ensures 0.0R <=. G.expect d v) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> nonnegative l v; nonnegative r v | _ -> ()

private let scaled (w:D.weight) (x:real{0.0R <=. x}) :
  Lemma ((1.0R -. D.weight_value w) *. x <=. x) = ()

private let rec same (#s:Type0) (d:D.dist s) (f g:s -> GTot real) :
  Lemma (requires forall v. f v == g v) (ensures G.expect d f == G.expect d g) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> same l f g; same r f g | _ -> ()

private let factor (#n #cap:nat) (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy})
  (hist:RT.trace) (run:R.draw -> Tot (N.quantum Local.local N.Server n cap))
  (score:N.quantum Local.local N.Server n cap -> GTot real) :
  Lemma (requires score (run None) == 0.0R)
    (ensures U.draw_score run rng hist score == (1.0R -. D.weight_value (policy (RT.public_history hist) 128)) *.
      G.expect (E.sample 128) (fun v -> score (run (Some v)))) =
  let obs v = score (run v) in
  assert (U.draw_score run rng hist score == G.expect (rng hist 128) (fun v -> score (run v)));
  same (rng hist 128) (fun v -> score (run v)) obs; attempt rng policy hist obs;
  same (E.sample 128) (fun v -> obs (Some v)) (fun v -> score (run (Some v)))

let scored (b:N.limits) (k:N.kernel Local.local) (a:N.strategy) (remaining:nat)
  (h:H.hash) (i j:nat{i<j}) (server offered cap:nat)
  (st:T.state Local.local{L.length st.past == j /\ cap <= st.world.output_left})
  (c:U.cell st server) (src:A.source) (ticks:pos) (ep:M.endpoint src ticks{ep == c.local})
  (f:X.functions{X.realizes f}) (client:C.x25519_private)
  (rng:RNG.source) (policy:RNG.failure_policy{RNG.per_call rng policy}) (hist:RT.trace)
  (run:R.draw -> Tot (N.quantum Local.local N.Server (min offered (B.length c.pending)) cap)) :
  Lemma (requires Hello.classical ep.conn client /\ not (BH.uses_hybrid_flight ep.conn) /\
    (forall v. run v == M.issue src ticks ep (min offered (B.length c.pending)) cap v))
    (ensures (let score = U.after b k a remaining h i j server offered cap st c in
      let success = G.expect (E.sample 128) (fun v -> score (run (Some v))) in
      U.draw_score run rng hist score == (1.0R -. D.weight_value (policy (RT.public_history hist) 128)) *. success /\
      U.draw_score run rng hist score <=. success)) =
  let n = min offered (B.length c.pending) in let score = U.after b k a remaining h i j server offered cap st c in
  Game.agrees src ticks ep n cap f client (Hello.builder (Hello.header_of ep.conn)) None;
  U.unissued b k a remaining h i j server offered cap st c (run None);
  factor rng policy hist run (U.after b k a remaining h i j server offered cap st c);
  let pos (v:B.bytes_of_len 128) : Lemma (0.0R <=. score (run (Some v))) =
    let q = run (Some v) in let work = min b.per_drive st.world.work_left in
    let u = T.driven k st server c n cap work (N.Drive server offered cap) q in
    nonnegative (T.run b k a remaining u) (G.indicator (Atlas.KeySchedule.ActivePairAuthentication.hit h (i,j))) in
  FStar.Classical.forall_intro pos;
  nonnegative (E.sample 128) (fun v -> score (run (Some v)));
  same (E.sample 128) (fun v -> score (run (Some v))) (fun v -> U.after b k a remaining h i j server offered cap st c (run (Some v)));
  scaled (policy (RT.public_history hist) 128) (G.expect (E.sample 128)
    (fun v -> U.after b k a remaining h i j server offered cap st c (run (Some v))))

module Select = Atlas.KeySchedule.ActivePairRefreshSelect
module Wait = Atlas.KeySchedule.ActivePairRefreshWait
module Pre = Atlas.KeySchedule.ActivePreplay
module Pos = Atlas.KeySchedule.ActivePairPositions
module Cut = Atlas.KeySchedule.ActivePairCut
module Gate = Atlas.KeySchedule.ActivePairGate
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Shadow = Atlas.KeySchedule.ActivePairFlightSuffix
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module SH = Atlas.KeySchedule.ActiveServerHelloWrite

private let other (#s:Type0) (w:N.world s) (blank:s) (client:N.sid) (server:N.sid{client <> server}) :
  Lemma ((Shadow.table client client blank (Mon.erase w)).at server == w.at server) =
  match w.at server with | None -> () | Some c ->
    assert (Shadow.hide (Shadow.pair client client) blank server c.local == c.local)

let available (b:N.limits) (k:N.kernel Local.local) (a:N.strategy) (remaining:nat)
  (h:H.hash) (i j:nat{i<j}) (server offered cap:nat)
  (st:T.state Local.local{L.length st.past == j /\ cap <= st.world.output_left}) (c:U.cell st server)
  (src:A.source) (ticks:pos) (ep:M.endpoint src ticks{ep == c.local}) (f:X.functions{X.realizes f})
  (x:C.x25519_private) (run:R.draw -> Tot (N.quantum Local.local N.Server (min offered (B.length c.pending)) cap)) :
  Lemma (requires Hello.classical ep.conn x /\ not (BH.uses_hybrid_flight ep.conn) /\
    (forall v. run v == M.issue src ticks ep (min offered (B.length c.pending)) cap v) /\
    0.0R <. G.expect (E.sample 128) (fun v -> U.after b k a remaining h i j server offered cap st c (run (Some v))))
    (ensures SH.ready ep.conn /\ SH.send_room ep.conn) =
  if not (SH.ready ep.conn && SH.send_room ep.conn) then (
    let n = min offered (B.length c.pending) in
    let score v = U.after b k a remaining h i j server offered cap st c (run (Some v)) in
    let zero v : Lemma (score v <=. 0.0R) =
      Game.agrees src ticks ep n cap f x (Hello.builder (Hello.header_of ep.conn)) (Some v);
      U.unissued b k a remaining h i j server offered cap st c (run (Some v)) in
    FStar.Classical.forall_intro zero;
    D.supported_all (E.sample 128) (fun v -> score v <=. 0.0R); G.upper (E.sample 128) score 0.0R;
    same (E.sample 128) score (fun v -> U.after b k a remaining h i j server offered cap st c (run (Some v))))

private let guessed (#s:Type0) (w:N.world s) (blank:s) (client:N.sid) (ch:option N.action) (r:nat) :
  Lemma (Wait.visible client blank (Wait.Guessed w ch r) ==
    Wait.Guessed (Shadow.table client client blank (Mon.erase w)) ch r) = ()

#push-options "--z3rlimit_factor 4"
let selected (b:N.limits) (k:N.kernel Local.local) (a:N.strategy) (remaining:nat)
  (h:H.hash) (i j:nat{i<j}) (client server:N.sid{client <> server}) (offered cap:nat)
  (st:T.state Local.local{L.length st.past == j /\ cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:U.cell st server) (f:X.functions{X.realizes f}) (x:C.x25519_private)
  (blank:Local.local) (policy:RNG.failure_policy) :
  Lemma (requires (let n = min offered (B.length c.pending) in
    Pre.dispatch k c.local st.world.rng (B.take n c.pending) cap (min b.per_drive st.world.work_left) /\
    Pos.ticket i (Proj.trace Local.project st.past) == Some (f.public x) /\
    0.0R <. Cut.charged b k a h i j (Cut.Pending st (Some (N.Drive server offered cap)) remaining)))
    (ensures (let n = min offered (B.length c.pending) in
      let choice = Some (N.Drive server offered cap) in
      let visible = Wait.visible client blank (Wait.Guessed st.world choice remaining) in
      match Select.select client blank (Some (f.public x)) policy visible with | None -> False | Some plan ->
        plan.server == server /\ plan.header == Hello.header_of c.local.conn /\ plan.ready /\ plan.room /\
        plan.certificate == Select.certificate c.local.conn /\
        TLS13.Impl.Server.Types.server_state_core_correct c.local.conn /\
        (match plan.cut with | Atlas.KeySchedule.ActivePairInterleaving.DriveAt w sid o cap' r ->
          w.public_log == st.world.public_log /\ sid == server /\ o == offered /\ cap' == cap /\ r == remaining
         | _ -> False) /\
        plan.ingress.ahead == c.local.ahead /\ plan.ingress.physical == c.local.physical /\
        (exists (src:A.source) (ticks:pos) (ep:M.endpoint src ticks)
          (run:R.draw -> Tot (N.quantum Local.local N.Server n cap)) (w:D.weight).
          c.local == ep /\ ticks == plan.ticks /\ (forall v. run v == M.issue src ticks ep n cap v) /\
          (let score = U.after b k a remaining h i j server offered cap st c in
           let success = G.expect (E.sample 128) (fun v -> score (run (Some v))) in
           Cut.charged b k a h i j (Cut.Pending st choice remaining) == (1.0R -. D.weight_value w) *. success /\
           Cut.charged b k a h i j (Cut.Pending st choice remaining) <=. success)))) =
  let n = min offered (B.length c.pending) in let ch = Some (N.Drive server offered cap) in
  let value = Cut.charged b k a h i j (Cut.Pending st ch remaining) in
  let score = U.after b k a remaining h i j server offered cap st c in
  assert (Gate.eligible (i,j) st ch);
  assert (Pos.gate (Some (f.public x)) N.Server c.local.conn);
  Pos.selected c.local.conn x;
  U.positive b k a remaining h i j server offered cap st c;
  eliminate exists (src:A.source) (ticks:pos) (ep:M.endpoint src ticks) (run:R.draw -> Tot (N.quantum Local.local N.Server n cap))
    (rng:RNG.source) (pol:RNG.failure_policy{RNG.per_call rng pol}) (hist:RT.trace).
    c.local == ep /\ (forall v. run v == M.issue src ticks ep n cap v) /\ RT.public_history hist == st.world.rng /\
    G.probability (T.follow b k st (T.run b k a remaining) ch) (Atlas.KeySchedule.ActivePairAuthentication.hit h (i,j)) ==
      U.draw_score run rng hist score
  with (
    let shadow = Shadow.table client client blank (Mon.erase st.world) in
    other st.world blank client server;
    Select.selected client server blank policy src ticks ep shadow c offered cap remaining x f None;
    scored b k a remaining h i j server offered cap st c src ticks ep f x rng pol hist run;
    let visible = Wait.visible client blank (Wait.Guessed st.world ch remaining) in
    guessed st.world blank client ch remaining;
    let Some plan = Select.select client blank (Some (f.public x)) policy visible in
    let success = G.expect (E.sample 128) (fun v -> score (run (Some v))) in
    assert (value == G.probability (T.follow b k st (T.run b k a remaining) ch) (Atlas.KeySchedule.ActivePairAuthentication.hit h (i,j)));
    same (rng hist 128) (fun v -> score (run v)) (fun v -> U.after b k a remaining h i j server offered cap st c (run v));
    same (E.sample 128) (fun v -> score (run (Some v))) (fun v -> U.after b k a remaining h i j server offered cap st c (run (Some v)));
    assert (value == U.draw_score run rng hist (U.after b k a remaining h i j server offered cap st c));
    available b k a remaining h i j server offered cap st c src ticks ep f x run;
    introduce exists (source:A.source) (t:pos) (e:M.endpoint source t)
      (g:R.draw -> Tot (N.quantum Local.local N.Server n cap)) (w:D.weight).
      c.local == e /\ t == plan.ticks /\ (forall v. g v == M.issue source t e n cap v) /\
      (let s = G.expect (E.sample 128) (fun v -> score (g (Some v))) in value == (1.0R -. D.weight_value w) *. s /\ value <=. s)
    with src ticks ep run (pol (RT.public_history hist) 128) and ())
#pop-options
