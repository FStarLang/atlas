module Atlas.KeySchedule.ActiveAppTurnRisk

open FStar.Real
module R = Atlas.KeySchedule.ActiveAppShareRisk
module Pri = Atlas.KeySchedule.ActiveSharedPreplay
module J = Atlas.KeySchedule.ActiveSharedRefresh
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module X = Atlas.KeySchedule.X25519
module St = Atlas.KeySchedule.ActiveClientStart
module Samp = Atlas.KeySchedule.ClientStartupSampling
module E = Atlas.KeySchedule.Entropy
module DB = TLS.Components
module D = SSProve.Distribution
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module RNG = Atlas.KeySchedule.RandomTrace
module Shared = Atlas.KeySchedule.ActiveSharedStartup
module Stop = SSProve.Stopped

// A prior DH root need not have led to a Finished production. Charge the
// actual log if a later startup would make that root appear honest.
let stale (db:DB.state) (out:Shared.end_of_turn) =
  match out with | Stop.Win -> false | Stop.Normal (receipt,_) ->
    match receipt.offer with | None -> false | Some v ->
      FStar.List.Tot.mem (Atlas.KeySchedule.DH.encode v.start_client_key_share_public) (Pri.prior db)

let startup_receipt (f:X.functions) (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function)
  (cfg:TLS13.Spec.StateMachine.connection_config) (db:DB.state) (policy:RNG.failure_policy)
  (h:Atlas.KeySchedule.ActiveHandshake.rng_history) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let native = St.sample policy h in let out = Shared.endpoint f p cfg db in
    D.probability #Shared.end_of_turn (D.map #Samp.outcome #Shared.end_of_turn out native) (stale db) <=. J.risk f db) =
  [@@FStar.Attributes.inline_let_vc] let native = St.sample policy h in
  [@@FStar.Attributes.inline_let_vc] let out (o:Samp.outcome) = Shared.endpoint f p cfg db o in
  [@@FStar.Attributes.inline_let_vc] let event (o:Samp.outcome) = stale db (out o) in
  let each (r own aux:St.draw) : Lemma (let o = Samp.observed (Samp.classical_samples r own aux) in
    event o ==> R.sampled (Pri.hits (Pri.public f) (Pri.prior db)) own) =
    let o = Samp.observed (Samp.classical_samples r own aux) in
    assert (St.unpack o == (r,own,aux));
    match r,own,aux with | Some _,Some sk,Some _ -> Atlas.KeySchedule.DH.roundtrip (f.public sk) | _,_,_ -> () in
  FStar.Classical.forall_intro_3 each;
  calc (<=.) {
    D.probability #Shared.end_of_turn (D.map #Samp.outcome #Shared.end_of_turn out native) (stale db);
    == { D.expect_map_as #Samp.outcome #Shared.end_of_turn native out (D.indicator #Shared.end_of_turn (stale db)) (D.indicator #Samp.outcome event) }
      D.probability #Samp.outcome (St.sample policy h) event;
    <=. { R.sampling_test (Pri.hits (Pri.public f) (Pri.prior db)) policy h event () }
      D.probability #(B.bytes_of_len 32) (E.sample 32) (Pri.hits (Pri.public f) (Pri.prior db));
    == { assert (D.probability #(B.bytes_of_len 32) (E.sample 32) (Pri.hits (Pri.public f) (Pri.prior db)) ==
      D.probability #C.x25519_private (E.sample 32) (Pri.hits (Pri.public f) (Pri.prior db))) by (FStar.Tactics.trefl ()) }
      D.probability #C.x25519_private (E.sample 32) (Pri.hits (Pri.public f) (Pri.prior db));
    <=. { Pri.bound #C.x25519_private (E.sample 32) (Pri.public f) (Pri.prior db) }
      Pri.charge #C.x25519_private (E.sample 32) (Pri.public f) (Pri.prior db);
    == {} J.risk f db;
  }

let checked_startup (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config)
  (db:DB.state) (policy:RNG.failure_policy) (h:Atlas.KeySchedule.ActiveHandshake.rng_history)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let cmd = Atlas.KeySchedule.ActiveFocusedStartup.startup policy h (Atlas.KeySchedule.ActivePairStartupGame.send p cfg) in
    D.probability #Shared.end_of_turn (Stop.run cmd (Atlas.KeySchedule.ActiveFocusedDH.step pr f parse) db) (stale db) <=. J.risk f db) =
  Shared.marginal pr parse f p cfg db policy h ();
  startup_receipt f p cfg db policy h ();
  eliminate forall (test:Shared.end_of_turn -> Tot real).
    D.expect #Shared.end_of_turn (D.map #Samp.outcome #Shared.end_of_turn (Shared.endpoint f p cfg db) (St.sample policy h)) test ==
    D.expect #Shared.end_of_turn (Stop.run (Atlas.KeySchedule.ActiveFocusedStartup.startup policy h (Atlas.KeySchedule.ActivePairStartupGame.send p cfg))
      (Atlas.KeySchedule.ActiveFocusedDH.step pr f parse) db) test with (D.indicator #Shared.end_of_turn (stale db))

let disagreement (f:X.functions) (peer:C.x25519_public) (seed:C.x25519_private) =
  Flight.probe f peer <> Some? (f.shared seed peer)

let refresh (f:X.functions) (peer:C.x25519_public) (w:D.weight) :
  Lemma (D.probability #J.draw (E.attempt 128 w) (Flight.probe_mismatch f peer) ==
    (1.0R -. D.weight_value w) *. D.expect (E.sample 32) (D.indicator #C.x25519_private (disagreement f peer))) =
  [@@FStar.Attributes.inline_let_vc] let test = D.indicator #C.x25519_private (disagreement f peer) in
  J.seed_mean w test;
  let each (d:J.draw) : Lemma (J.observe_seed test d == D.indicator (Flight.probe_mismatch f peer) d) =
    match d with | None | Some _ -> () in
  FStar.Classical.forall_intro each;
  D.expect_ext #J.draw (E.attempt 128 w) (J.observe_seed test) (D.indicator #J.draw (Flight.probe_mismatch f peer))

module Guard = Atlas.KeySchedule.X25519CurveGuard

// Classification is proof evidence, not a filter on the peer's wire bytes.
let classified_draw (f:X.functions{X.realizes f}) (peer:C.x25519_public{Guard.classified peer}) (d:J.draw) :
  Lemma (not (Flight.probe_mismatch f peer d)) =
  match d with | None -> () | Some v ->
    let sk = Flight.exponent v in
    Guard.check f sk peer;
    assert (f.shared sk peer == C.x25519_shared sk peer);
    assert (Flight.probe f peer == Guard.public_check f peer)

private let rec impossible (#a:Type0) (event:a -> Tot bool) (d:D.dist a) :
  Lemma (requires forall x. not (event x)) (ensures D.probability d event == 0.0R) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> impossible event l; impossible event r

let classified_refresh (f:X.functions{X.realizes f}) (peer:C.x25519_public{Guard.classified peer}) (d:D.dist J.draw) :
  Lemma (D.probability #J.draw d (Flight.probe_mismatch f peer) == 0.0R) =
  FStar.Classical.forall_intro (classified_draw f peer);
  impossible #J.draw (Flight.probe_mismatch f peer) d

// A fresh exponent may overwrite a resident one. Charge a new public which
// lands on a DH-row endpoint or on an extra protected key (the client
// shares issued so far, BDEFKK's share-uniqueness condition), whether or
// not the native offer around it succeeds.
let protected (xs:list nat) (db:DB.state) = FStar.List.Tot.append (Pri.prior db) xs

let moved (db s:DB.state) (k:nat) = s.DB.exponents k <> db.DB.exponents k

let clash (xs:list nat) (db:DB.state) (out:Shared.end_of_turn) =
  match out with | Stop.Win -> false | Stop.Normal (_,s) -> FStar.List.Tot.existsb (moved db s) xs

let exposed (xs:list nat) (db:DB.state) (out:Shared.end_of_turn) =
  stale db out || clash (protected xs db) db out

let charge (f:X.functions) (xs:list nat) (db:DB.state) =
  Pri.charge #C.x25519_private (E.sample 32) (Pri.public f) (protected xs db)

let rec witness (p:nat -> bool) (xs:list nat) :
  Lemma (requires FStar.List.Tot.existsb p xs) (ensures exists k. FStar.List.Tot.mem k xs /\ p k) =
  match xs with | k::tl -> if p k then () else witness p tl

let rec member_append (k:nat) (xs ys:list nat) :
  Lemma (FStar.List.Tot.mem k (FStar.List.Tot.append xs ys) <==> FStar.List.Tot.mem k xs \/ FStar.List.Tot.mem k ys) =
  match xs with | [] -> () | _::tl -> member_append k tl ys

let exposed_receipt (f:X.functions) (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function)
  (cfg:TLS13.Spec.StateMachine.connection_config) (xs:list nat) (db:DB.state) (policy:RNG.failure_policy)
  (h:Atlas.KeySchedule.ActiveHandshake.rng_history) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let native = St.sample policy h in let out = Shared.endpoint f p cfg db in
    D.probability #Shared.end_of_turn (D.map #Samp.outcome #Shared.end_of_turn out native) (exposed xs db) <=. charge f xs db) =
  [@@FStar.Attributes.inline_let_vc] let native = St.sample policy h in
  [@@FStar.Attributes.inline_let_vc] let out (o:Samp.outcome) = Shared.endpoint f p cfg db o in
  [@@FStar.Attributes.inline_let_vc] let event (o:Samp.outcome) = exposed xs db (out o) in
  let ys = protected xs db in
  let each (r own aux:St.draw) : Lemma (let o = Samp.observed (Samp.classical_samples r own aux) in
    event o ==> R.sampled (Pri.hits (Pri.public f) ys) own) =
    let o = Samp.observed (Samp.classical_samples r own aux) in
    assert (St.unpack o == (r,own,aux));
    match own with
    | None -> assert (Atlas.KeySchedule.ActiveFocusedStartup.state f db own == db);
      (match r,own,aux with | _,_,_ -> ());
      if FStar.List.Tot.existsb (moved db db) ys then witness (moved db db) ys
    | Some sk ->
      Atlas.KeySchedule.DH.roundtrip (f.public sk);
      let s = Atlas.KeySchedule.ActiveFocusedStartup.state f db own in
      assert (s == Atlas.KeySchedule.DHExecution.written f sk db);
      (match r,own,aux with | Some _,Some _,Some _ ->
        member_append (Atlas.KeySchedule.DH.encode (f.public sk)) (Pri.prior db) xs | _,_,_ -> ());
      if FStar.List.Tot.existsb (moved db s) ys then witness (moved db s) ys in
  FStar.Classical.forall_intro_3 each;
  calc (<=.) {
    D.probability #Shared.end_of_turn (D.map #Samp.outcome #Shared.end_of_turn out native) (exposed xs db);
    == { D.expect_map_as #Samp.outcome #Shared.end_of_turn native out (D.indicator #Shared.end_of_turn (exposed xs db)) (D.indicator #Samp.outcome event) }
      D.probability #Samp.outcome (St.sample policy h) event;
    <=. { R.sampling_test (Pri.hits (Pri.public f) ys) policy h event () }
      D.probability #(B.bytes_of_len 32) (E.sample 32) (Pri.hits (Pri.public f) ys);
    == { assert (D.probability #(B.bytes_of_len 32) (E.sample 32) (Pri.hits (Pri.public f) ys) ==
      D.probability #C.x25519_private (E.sample 32) (Pri.hits (Pri.public f) ys)) by (FStar.Tactics.trefl ()) }
      D.probability #C.x25519_private (E.sample 32) (Pri.hits (Pri.public f) ys);
    <=. { Pri.bound #C.x25519_private (E.sample 32) (Pri.public f) ys }
      Pri.charge #C.x25519_private (E.sample 32) (Pri.public f) ys;
  }

let checked_exposed (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config)
  (xs:list nat) (db:DB.state) (policy:RNG.failure_policy) (h:Atlas.KeySchedule.ActiveHandshake.rng_history)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (let cmd = Atlas.KeySchedule.ActiveFocusedStartup.startup policy h (Atlas.KeySchedule.ActivePairStartupGame.send p cfg) in
    D.probability #Shared.end_of_turn (Stop.run cmd (Atlas.KeySchedule.ActiveFocusedDH.step pr f parse) db) (exposed xs db) <=. charge f xs db) =
  Shared.marginal pr parse f p cfg db policy h ();
  exposed_receipt f p cfg xs db policy h ();
  eliminate forall (test:Shared.end_of_turn -> Tot real).
    D.expect #Shared.end_of_turn (D.map #Samp.outcome #Shared.end_of_turn (Shared.endpoint f p cfg db) (St.sample policy h)) test ==
    D.expect #Shared.end_of_turn (Stop.run (Atlas.KeySchedule.ActiveFocusedStartup.startup policy h (Atlas.KeySchedule.ActivePairStartupGame.send p cfg))
      (Atlas.KeySchedule.ActiveFocusedDH.step pr f parse) db) test with (D.indicator #Shared.end_of_turn (exposed xs db))
