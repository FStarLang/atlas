module Atlas.KeySchedule.ActiveClientPrediction

open FStar.Real
module B = TLS13.Bytes
module D = SSProve.Distribution
module W = SSProve.Word
module E = Atlas.KeySchedule.Entropy
module R = Atlas.KeySchedule.RandomTrace
module S = Atlas.KeySchedule.ClientStartupSampling
module RT = TLS13.Crypto.RandomTrace
module L = FStar.List.Tot
module KEX = TLS13.KEX

unfold let nonce = B.bytes_of_len 32
let hit (xs:list nonce) (v:option nonce) = match v with | None -> false | Some n -> L.mem n xs

private let discount (w:D.weight) (p:real{0.0R <=. p}) : Lemma ((1.0R -. D.weight_value w) *. p <=. p) = ()

private let rec union (w:D.weight) (xs:list nonce)
  : Lemma (D.probability #(option nonce) (E.attempt 32 w) (hit xs) <=.
      of_int (L.length xs) *. W.point_mass 256) (decreases xs) =
  let d = E.attempt 32 w in
  match xs with
  | [] ->
    let zero (v:option nonce) : Lemma (D.indicator #(option nonce) (hit xs) v == 0.0R *. 1.0R) =
      match v with | None | Some _ -> () in
    FStar.Classical.forall_intro zero;
    D.expect_ext #(option nonce) d (D.indicator #(option nonce) (hit xs)) (fun _ -> 0.0R *. 1.0R);
    D.expect_scale #(option nonce) d 0.0R (fun _ -> 1.0R);
    assert (of_int (L.length xs) == 0.0R)
  | x::tail ->
    union w tail;
    let eq (v:option nonce) = v = Some x in
    SSProve.Game.union_bound #(option nonce) d eq (hit tail);
    let test (v:option nonce) : Lemma (hit xs v == (eq v || hit tail v)) =
      match v with | None | Some _ -> () in
    FStar.Classical.forall_intro test;
    D.expect_ext #(option nonce) d (D.indicator (hit xs)) (D.indicator (fun v -> eq v || hit tail v));
    E.success_point 32 w x;
    W.point_mass_bounds 256;
    discount w (W.point_mass 256);
    D.expect_ext #(option nonce) d (D.indicator #(option nonce) eq) (D.indicator #(option nonce) (fun v -> v = Some x));
    assert (D.probability #(option nonce) d eq <=. W.point_mass 256);
    assert (of_int (L.length xs) *. W.point_mass 256 == W.point_mass 256 +. of_int (L.length tail) *. W.point_mass 256)

let first (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace) (xs:list nonce)
  : Lemma (D.probability #(option nonce) (rng h 32) (hit xs) <=. of_int (L.length xs) *. W.point_mass 256) =
  let w = policy (RT.public_history h) 32 in
  let f = D.indicator #(option nonce) (hit xs) in
  assert (D.expect (rng h 32) f == D.expect (R.ideal_source policy h 32) f);
  union w xs

private let upper (#a:Type0) (d:D.dist a) (f:a -> Tot real) (c:real{0.0R <=. c})
  : Lemma (requires forall x. f x <=. c /\ c <=. 1.0R)
    (ensures D.expect d f <=. c) =
  D.supported_all d (fun x -> f x <=. c);
  D.expect_mono d f (fun _ -> c);
  D.expect_ext d (fun _ -> c) (fun _ -> c *. 1.0R);
  D.expect_scale d c (fun _ -> 1.0R);
  D.expect_bounds d (fun _ -> 1.0R)

// The second and third draws may depend on the first. Scoring is permitted
// to depend on all three; only the earlier predictions must be fixed.
let startup (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace)
  (xs:list nonce) (score:S.outcome -> Tot bool)
  : Lemma (requires not TLS13.KEX.client_offers_hybrid /\ (forall r own aux.
      not TLS13.KEX.client_offers_hybrid ==> (score (S.observed (S.classical_samples r own aux)) ==> hit xs r)))
    (ensures D.probability (S.run rng h) score <=. of_int (L.length xs) *. W.point_mass 256) =
  let test = D.indicator score in
  let f (r own aux:option nonce) = test (S.observed (S.classical_samples r own aux)) in
  let inner (r own:option nonce) = D.expect (rng (S.after_classical_draw (S.after_classical_draw h r) own) 32) (f r own) in
  let middle (r:option nonce) = D.expect (rng (S.after_classical_draw h r) 32) (inner r) in
  let one (r:option nonce) : Lemma (middle r <=. D.indicator (hit xs) r) =
    let c = D.indicator (hit xs) r in
    let two (own:option nonce) : Lemma (inner r own <=. c /\ c <=. 1.0R) =
      upper (rng (S.after_classical_draw (S.after_classical_draw h r) own) 32) (f r own) c in
    FStar.Classical.forall_intro two;
    upper (rng (S.after_classical_draw h r) 32) (inner r) c in
  FStar.Classical.forall_intro one;
  D.supported_all (rng h 32) (fun r -> middle r <=. D.indicator (hit xs) r);
  D.expect_mono (rng h 32) middle (D.indicator (hit xs));
  S.classical_expectation rng h test;
  let same (random:option nonce) : Lemma (D.expect (rng (S.after_classical_draw h random) 32) (fun own ->
      D.expect (rng (S.after_classical_draw (S.after_classical_draw h random) own) 32) (fun aux ->
        test (S.observed (S.classical_samples random own aux)))) == middle random) =
    let two (own:option nonce) : Lemma (
      D.expect (rng (S.after_classical_draw (S.after_classical_draw h random) own) 32) (fun aux ->
        test (S.observed (S.classical_samples random own aux))) == inner random own) =
      D.expect_ext (rng (S.after_classical_draw (S.after_classical_draw h random) own) 32)
        (fun aux -> test (S.observed (S.classical_samples random own aux))) (f random own) in
    FStar.Classical.forall_intro two;
    D.expect_ext (rng (S.after_classical_draw h random) 32) (fun own ->
      D.expect (rng (S.after_classical_draw (S.after_classical_draw h random) own) 32) (fun aux ->
        test (S.observed (S.classical_samples random own aux)))) (inner random) in
  FStar.Classical.forall_intro same;
  D.expect_ext (rng h 32) (fun random -> D.expect (rng (S.after_classical_draw h random) 32) (fun own ->
    D.expect (rng (S.after_classical_draw (S.after_classical_draw h random) own) 32) (fun aux ->
      test (S.observed (S.classical_samples random own aux))))) middle;
  assert (D.probability (S.run rng h) score == D.expect #(option nonce) (rng h 32) middle);
  assert (D.expect #(option nonce) (rng h 32) middle <=. D.probability #(option nonce) (rng h 32) (hit xs));
  first rng policy h xs

module Start = Atlas.KeySchedule.ActiveClientStart
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module Cut = Atlas.KeySchedule.ActiveCut
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module Q = TLS13.Impl.ConnectionState.Queries
module X = Atlas.KeySchedule.X25519
module Hello = Atlas.KeySchedule.ClientHelloSampling
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Sem = TLS13.Wire.Semantics

let candidate (t:FC.tick) : GTot (option nonce) =
  match t with | Cut.Quiet _ -> None | Cut.Ran _ cell _ _ _ q ->
    match cell.side,HR.emitted t,q.local'.cs_model.model_handshake.hs_client_hello with
    | N.Server,Some _,Some ch -> Some (Sem.clientHello_random ch)
    | _ -> None

let rec prior (ts:list FC.tick) : GTot (xs:list nonce{L.length xs <= L.length ts}) =
  match ts with | [] -> [] | t::tail ->
    match candidate t with | None -> prior tail | Some v -> v::prior tail

let rec contains (later older:list FC.tick) (t:FC.tick) (n:nonce{candidate t == Some n})
  : Lemma (L.mem n (prior (L.append later (t::older)))) (decreases later) =
  match later with | [] -> () | h::tail ->
    contains tail older t n; (match candidate h with | Some _ | None -> ())

private let selected (xs:list nonce) (st:CS.connection_state) : Tot bool =
  match st.cs_model.model_handshake.hs_start with | None -> false | Some s -> L.mem s.start_client_random xs

private let charge (p x y k:real) : Lemma
  (requires p <=. x *. k /\ x <=. y /\ 0.0R <=. k) (ensures p <=. y *. k) = ()

unfold type result (av cap:nat) = Atlas.KeySchedule.ActiveClientClock.cursor & N.quantum CS.connection_state N.Client av cap
let matches (#av #cap:nat) (xs:list nonce) (pair:result av cap) = selected xs (snd pair).local'

private let law (before:CS.connection_state{Q.client_start_ready before /\ not TLS13.KEX.client_offers_hybrid})
  (x:X.functions) (p:Hello.p256_public_function) (fuel:pos) (av cap:nat)
  (policy:R.failure_policy) (h:N.rng_history) (event:result av cap -> Tot bool)
  : Lemma (D.probability #(result av cap) (Start.run policy h x p before fuel av cap) event ==
      D.probability #S.outcome (Start.sample policy h) (fun o -> event (Start.emit x p before fuel av cap o))) =
  let d = Start.run policy h x p before fuel av cap in
  assert (d == D.map #S.outcome #(result av cap) (Start.emit x p before fuel av cap) (Start.sample policy h));
  D.expect_map_as #S.outcome #(result av cap) (Start.sample policy h) (Start.emit x p before fuel av cap)
    (D.indicator #(result av cap) event) (D.indicator #S.outcome (fun o -> event (Start.emit x p before fuel av cap o)))

private let table (before:CS.connection_state{Q.client_start_ready before /\ not TLS13.KEX.client_offers_hybrid /\
    before.cs_model.model_handshake.hs_start == None})
  (x:X.functions) (p:Hello.p256_public_function) (fuel:pos) (av cap:nat)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace) (xs:list nonce)
  : Lemma (let d = Start.run policy (RT.public_history h) x p before fuel av cap in
    D.probability #(result av cap) d (matches #av #cap xs) <=.
      of_int (L.length xs) *. W.point_mass 256) =
  let score (o:S.outcome) = matches #av #cap xs (Start.emit x p before fuel av cap o) in
  let one (r own aux:option nonce) : Lemma (score (S.observed (S.classical_samples r own aux)) ==> hit xs r) =
    match r,own,aux with | Some _,Some _,Some _ | _,_,_ -> () in
  FStar.Classical.forall_intro (fun r -> FStar.Classical.forall_intro_2 (one r));
  startup rng policy h xs score;
  Start.sampling rng policy h;
  let sample = Start.sample policy (RT.public_history h) in
  assert (D.probability (S.run rng h) score == D.probability sample score);
  law before x p fuel av cap policy (RT.public_history h) (matches #av #cap xs);
  D.expect_ext #S.outcome sample
    (D.indicator #S.outcome (fun o -> matches #av #cap xs (Start.emit x p before fuel av cap o))) (D.indicator #S.outcome score)

let native (before:CS.connection_state{Q.client_start_ready before /\ not TLS13.KEX.client_offers_hybrid /\
    before.cs_model.model_handshake.hs_start == None})
  (x:X.functions) (p:Hello.p256_public_function) (fuel:pos) (av cap:nat)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace) (ts:list FC.tick)
  : Lemma (let d = Start.run policy (RT.public_history h) x p before fuel av cap in
    D.probability #(result av cap) d (matches #av #cap (prior ts)) <=.
      of_int (L.length ts) *. W.point_mass 256) =
  table before x p fuel av cap rng policy h (prior ts);
  W.point_mass_bounds 256;
  charge (D.probability #(result av cap) (Start.run policy (RT.public_history h) x p before fuel av cap)
      (matches #av #cap (prior ts))) (of_int (L.length (prior ts))) (of_int (L.length ts)) (W.point_mass 256)

(* ---- Both builds: the startup draws of [ClientStartupOffer]. ---- *)

module Offer = Atlas.KeySchedule.ClientStartupOffer
module StartOffer = Atlas.KeySchedule.ActiveClientStartOffer

let offer_startup (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace)
  (xs:list nonce) (score:S.outcome -> Tot bool)
  : Lemma (requires forall r own aux hy. score (S.observed (Offer.samples r own aux hy)) ==> hit xs r)
    (ensures D.probability (S.run rng h) score <=. of_int (L.length xs) *. W.point_mass 256) =
  let test = D.indicator score in
  let leaf = Offer.leaf rng h test in
  let a3 (r own:option nonce) = S.after_classical_draw (S.after_classical_draw h r) own in
  let inner (r own:option nonce) = D.expect (rng (a3 r own) 32) (leaf r own) in
  let middle (r:option nonce) = D.expect (rng (S.after_classical_draw h r) 32) (inner r) in
  let one (r:option nonce) : Lemma (middle r <=. D.indicator (hit xs) r) =
    let c = D.indicator (hit xs) r in
    let three (own aux:option nonce) : Lemma (leaf r own aux <=. c /\ c <=. 1.0R) =
      if KEX.client_offers_hybrid then
        upper (rng (S.after_classical_draw (a3 r own) aux) 96)
          (fun hy -> test (S.observed (Offer.samples r own aux hy))) c
      else () in
    let two (own:option nonce) : Lemma (inner r own <=. c /\ c <=. 1.0R) =
      FStar.Classical.forall_intro (three own);
      upper (rng (a3 r own) 32) (leaf r own) c in
    FStar.Classical.forall_intro two;
    upper (rng (S.after_classical_draw h r) 32) (inner r) c in
  FStar.Classical.forall_intro one;
  D.supported_all (rng h 32) (fun r -> middle r <=. D.indicator (hit xs) r);
  D.expect_mono (rng h 32) middle (D.indicator (hit xs));
  Offer.expectation rng h test;
  assert (Offer.level3 rng h leaf ==
    D.expect (rng h 32) (fun r ->
      D.expect (rng (S.after_classical_draw h r) 32) (fun o ->
        D.expect (rng (S.after_classical_draw (S.after_classical_draw h r) o) 32) (fun a -> leaf r o a))))
    by (FStar.Tactics.norm [delta_only [`%Offer.level3]]; FStar.Tactics.trefl ());
  let same (r:option nonce) : Lemma (
      D.expect (rng (S.after_classical_draw h r) 32) (fun o ->
        D.expect (rng (S.after_classical_draw (S.after_classical_draw h r) o) 32) (fun a -> leaf r o a)) ==
      middle r) =
    let two (o:option nonce) : Lemma (
        D.expect (rng (S.after_classical_draw (S.after_classical_draw h r) o) 32) (fun a -> leaf r o a) ==
        inner r o) =
      D.expect_ext (rng (a3 r o) 32) (fun a -> leaf r o a) (leaf r o) in
    FStar.Classical.forall_intro two;
    D.expect_ext (rng (S.after_classical_draw h r) 32)
      (fun o -> D.expect (rng (S.after_classical_draw (S.after_classical_draw h r) o) 32) (fun a -> leaf r o a))
      (inner r) in
  FStar.Classical.forall_intro same;
  D.expect_ext (rng h 32) (fun r ->
    D.expect (rng (S.after_classical_draw h r) 32) (fun o ->
      D.expect (rng (S.after_classical_draw (S.after_classical_draw h r) o) 32) (fun a -> leaf r o a))) middle;
  assert (D.probability (S.run rng h) score == D.expect #(option nonce) (rng h 32) middle);
  first rng policy h xs

#push-options "--fuel 6"
private let samples_random (r own aux:option nonce) (hy:option (B.bytes_of_len 96))
  : Lemma (let r',_,_,_ = StartOffer.unpack (S.observed (Offer.samples r own aux hy)) in r' == r)
  =
  let r',own',aux',hy' = StartOffer.unpack (S.observed (Offer.samples r own aux hy)) in
  Offer.samples_draws r own aux hy;
  Offer.samples_draws r' own' aux' hy';
  assert (StartOffer.samples r' own' aux' hy' == Offer.samples r' own' aux' hy')
#pop-options

private let offer_law (before:CS.connection_state{Q.client_start_ready before})
  (x:X.functions) (p:Hello.p256_public_function) (fuel:pos) (av cap:nat)
  (policy:R.failure_policy) (h:N.rng_history) (event:result av cap -> Tot bool)
  : Lemma (D.probability #(result av cap) (StartOffer.run policy h x p before fuel av cap) event ==
      D.probability #S.outcome (Start.sample policy h) (fun o -> event (StartOffer.emit x p before fuel av cap o))) =
  let d = StartOffer.run policy h x p before fuel av cap in
  assert (d == D.map #S.outcome #(result av cap) (StartOffer.emit x p before fuel av cap) (Start.sample policy h));
  D.expect_map_as #S.outcome #(result av cap) (Start.sample policy h) (StartOffer.emit x p before fuel av cap)
    (D.indicator #(result av cap) event) (D.indicator #S.outcome (fun o -> event (StartOffer.emit x p before fuel av cap o)))

private let offer_table (before:CS.connection_state{Q.client_start_ready before /\
    before.cs_model.model_handshake.hs_start == None})
  (x:X.functions) (p:Hello.p256_public_function) (fuel:pos) (av cap:nat)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace) (xs:list nonce)
  : Lemma (let d = StartOffer.run policy (RT.public_history h) x p before fuel av cap in
    D.probability #(result av cap) d (matches #av #cap xs) <=.
      of_int (L.length xs) *. W.point_mass 256) =
  let score (o:S.outcome) = matches #av #cap xs (StartOffer.emit x p before fuel av cap o) in
  let one (r own aux:option nonce) (hy:option (B.bytes_of_len 96))
    : Lemma (score (S.observed (Offer.samples r own aux hy)) ==> hit xs r) =
    samples_random r own aux hy;
    let r',own',aux',hy' = StartOffer.unpack (S.observed (Offer.samples r own aux hy)) in
    match r',own',aux',StartOffer.filler hy' with | Some _,Some _,Some _,Some _ | _,_,_,_ -> () in
  FStar.Classical.forall_intro (fun r -> FStar.Classical.forall_intro_3 (one r));
  offer_startup rng policy h xs score;
  Start.sampling rng policy h;
  let sample = Start.sample policy (RT.public_history h) in
  assert (D.probability (S.run rng h) score == D.probability sample score);
  offer_law before x p fuel av cap policy (RT.public_history h) (matches #av #cap xs);
  D.expect_ext #S.outcome sample
    (D.indicator #S.outcome (fun o -> matches #av #cap xs (StartOffer.emit x p before fuel av cap o))) (D.indicator #S.outcome score)

let offer_native (before:CS.connection_state{Q.client_start_ready before /\
    before.cs_model.model_handshake.hs_start == None})
  (x:X.functions) (p:Hello.p256_public_function) (fuel:pos) (av cap:nat)
  (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (h:RT.trace) (ts:list FC.tick)
  : Lemma (let d = StartOffer.run policy (RT.public_history h) x p before fuel av cap in
    D.probability #(result av cap) d (matches #av #cap (prior ts)) <=.
      of_int (L.length ts) *. W.point_mass 256) =
  offer_table before x p fuel av cap rng policy h (prior ts);
  W.point_mass_bounds 256;
  charge (D.probability #(result av cap) (StartOffer.run policy (RT.public_history h) x p before fuel av cap)
      (matches #av #cap (prior ts))) (of_int (L.length (prior ts))) (of_int (L.length ts)) (W.point_mass 256)
