module Atlas.KeySchedule.ActiveAppShareRisk

open FStar.Real
module D = SSProve.Distribution
module Cr = TLS13.Crypto.Spec
module N = Atlas.KeySchedule.ActiveHandshake
module X = Atlas.KeySchedule.X25519
module S = Atlas.KeySchedule.ClientStartupSampling
module R = Atlas.KeySchedule.RandomTrace
module E = Atlas.KeySchedule.Entropy
module F = Atlas.KeySchedule.EntropyFactor
module L = FStar.List.Tot
module O = Atlas.KeySchedule.ActiveAppShareOrigin
module Start = Atlas.KeySchedule.ActiveClientStart
module Shared = Atlas.KeySchedule.ActiveSharedStartup
module Game = Atlas.KeySchedule.ActivePairStartupGame
module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module Cut = Atlas.KeySchedule.ActiveCut
module P = Atlas.KeySchedule.ActiveTraceProjection
module B = TLS13.Bytes

let hit (f:X.functions) (xs:list Cr.x25519_public) (sk:Cr.x25519_private) = L.mem (f.public sk) xs
let risk (f:X.functions) (xs:list Cr.x25519_public) = D.probability #(B.bytes_of_len 32) (E.sample 32) (hit f xs)
let drawn (f:X.functions) (xs:list Cr.x25519_public) (own:Start.draw) =
  match own with | None -> false | Some sk -> hit f xs sk

let point (f:X.functions) (x:Cr.x25519_public) (sk:B.bytes_of_len 32) = f.public sk = x
let rec charge (d:D.dist (B.bytes_of_len 32)) (f:X.functions) (xs:list Cr.x25519_public) : Tot real (decreases xs) =
  match xs with | [] -> 0.0R | x::tl -> D.probability d (point f x) +. charge d f tl

let rec image_bound (d:D.dist (B.bytes_of_len 32)) (f:X.functions) (xs:list Cr.x25519_public) :
  Lemma (D.probability #(B.bytes_of_len 32) d (hit f xs) <=. charge d f xs) (decreases xs) =
  match xs as ys returns squash (D.probability #(B.bytes_of_len 32) d (hit f ys) <=. charge d f ys) with
  | [] -> D.expect_ext #(B.bytes_of_len 32) d (D.indicator #(B.bytes_of_len 32) (hit f [])) (fun _ -> 0.0R);
    F.constant #(B.bytes_of_len 32) d 0.0R
  | x::tl ->
    SSProve.Game.union_bound #(B.bytes_of_len 32) d (point f x) (hit f tl);
    assert (charge d f (x::tl) == D.probability #(B.bytes_of_len 32) d (point f x) +. charge d f tl) by (FStar.Tactics.trefl ());
    D.expect_ext #(B.bytes_of_len 32) d (D.indicator #(B.bytes_of_len 32) (hit f (x::tl)))
      (D.indicator #(B.bytes_of_len 32) (fun sk -> point f x sk || hit f tl sk));
    image_bound d f tl

private let bounded (#a:Type0) (d:D.dist a{D.mass d == 1.0R}) (test:a -> Tot real) (c:real) :
  Lemma (requires forall v. test v <=. c) (ensures D.expect d test <=. c) =
  D.supported_all d (fun v -> test v <=. c);
  D.expect_mono d test (fun _ -> c); F.constant d c

private let weighted (#a:Type0) (w:D.weight) (d:D.dist a) (ev:option a -> Tot bool) :
  Lemma (requires not (ev None))
    (ensures D.probability (D.Weighted w (D.Return None) (D.map (fun x -> Some x) d)) ev
      == (1.0R -. D.weight_value w) *. D.expect (D.map (fun x -> Some x) d) (D.indicator ev)) = ()

private let discount (#a:Type0) (w:D.weight) (d:D.dist a) (ev:option a -> Tot bool) (test:a -> Tot bool) :
  Lemma (requires not (ev None) /\ (forall x. ev (Some x) == test x))
    (ensures D.probability (D.Weighted w (D.Return None) (D.map (fun x -> Some x) d)) ev <=. D.probability d test) =
  weighted w d ev;
  D.expect_map_as d (fun x -> Some x) (D.indicator ev) (D.indicator test);
  D.probability_bounds d test

private let attempt (n:nat) (w:D.weight) (ev:option (B.bytes_of_len n) -> Tot bool) (test:B.bytes_of_len n -> Tot bool) :
  Lemma (requires not (ev None) /\ (forall x. ev (Some x) == test x))
    (ensures D.probability (E.attempt n w) ev <=. D.probability (E.sample n) test) =
  discount w (E.sample n) ev test

let sampled (test:Cr.x25519_private -> Tot bool) (own:Start.draw) =
  match own with | None -> false | Some sk -> test sk

let sampling_test (key_test:Cr.x25519_private -> Tot bool) (policy:R.failure_policy) (h:N.rng_history)
  (event:S.outcome -> bool) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (requires forall r own aux. event (S.observed (S.classical_samples r own aux)) ==> sampled key_test own)
    (ensures D.probability #S.outcome (Start.sample policy h) event <=. D.probability #(B.bytes_of_len 32) (E.sample 32) key_test) =
  [@@FStar.Attributes.inline_let_vc] let rng = R.ideal_source policy in
  [@@FStar.Attributes.inline_let_vc] let hist = Start.representative h in
  [@@FStar.Attributes.inline_let_vc] let test = D.indicator event in
  [@@FStar.Attributes.inline_let_vc] let tail r own aux = test (S.observed (S.classical_samples r own aux)) in
  [@@FStar.Attributes.inline_let_vc] let after = S.after_classical_draw in
  [@@FStar.Attributes.inline_let_vc] let inner r own = D.expect (rng (after (after hist r) own) 32) (tail r own) in
  [@@FStar.Attributes.inline_let_vc] let second r = D.expect (rng (after hist r) 32) (inner r) in
  [@@FStar.Attributes.inline_let_vc] let cost = D.probability #(B.bytes_of_len 32) (E.sample 32) key_test in
  let one (r:Start.draw) : Lemma (second r <=. cost) =
    let two (own:Start.draw) : Lemma (inner r own <=. D.indicator (sampled key_test) own) =
      let t = after (after hist r) own in E.attempt_normalized 32 (policy (TLS13.Crypto.RandomTrace.public_history t) 32);
      bounded (rng t 32) (tail r own) (D.indicator (sampled key_test) own) in
    FStar.Classical.forall_intro two;
    [@@FStar.Attributes.inline_let_vc] let t = after hist r in
    [@@FStar.Attributes.inline_let_vc] let d = rng t 32 in
    D.supported_all d (fun own -> inner r own <=. D.indicator (sampled key_test) own);
    calc (<=.) {
      second r;
      <=. { D.expect_mono #Start.draw d (inner r) (D.indicator (sampled key_test)) } D.probability #Start.draw d (sampled key_test);
      <=. { attempt 32 (policy (TLS13.Crypto.RandomTrace.public_history t) 32) (sampled key_test) key_test } cost;
    } in
  FStar.Classical.forall_intro one; E.attempt_normalized 32 (policy (TLS13.Crypto.RandomTrace.public_history hist) 32);
  let same (r:Start.draw) : Lemma (D.expect (rng (after hist r) 32) (fun own ->
    D.expect (rng (after (after hist r) own) 32) (fun aux -> test (S.observed (S.classical_samples r own aux)))) == second r) =
    let two (own:Start.draw) : Lemma (D.expect (rng (after (after hist r) own) 32)
      (fun aux -> test (S.observed (S.classical_samples r own aux))) == inner r own) =
      D.expect_ext (rng (after (after hist r) own) 32) (fun aux -> test (S.observed (S.classical_samples r own aux))) (tail r own) in
    FStar.Classical.forall_intro two;
    D.expect_ext (rng (after hist r) 32) (fun own -> D.expect (rng (after (after hist r) own) 32)
      (fun aux -> test (S.observed (S.classical_samples r own aux)))) (inner r) in
  FStar.Classical.forall_intro same;
  D.expect_ext (rng hist 32) (fun r -> D.expect (rng (after hist r) 32) (fun own ->
    D.expect (rng (after (after hist r) own) 32) (fun aux -> test (S.observed (S.classical_samples r own aux))))) second;
  calc (<=.) {
    D.probability (Start.sample policy h) event;
    == {} D.expect (S.run rng hist) test;
    == { S.classical_expectation rng hist test }
      D.expect #Start.draw (rng hist 32) second;
    <=. { bounded #Start.draw (rng hist 32) second cost } cost;
  }

let sampling (f:X.functions) (xs:list Cr.x25519_public) (policy:R.failure_policy) (h:N.rng_history)
  (event:S.outcome -> bool) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (requires forall r own aux. event (S.observed (S.classical_samples r own aux)) ==> drawn f xs own)
    (ensures D.probability (Start.sample policy h) event <=. risk f xs) =
  introduce forall r own aux. event (S.observed (S.classical_samples r own aux)) ==> sampled (hit f xs) own with
    (match own with | None | Some _ -> ());
  sampling_test (hit f xs) policy h event ()

let startup (ticks:pos) (ep:Game.endpoint ticks) (f:X.functions) (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function)
  (id:N.sid) (cell:N.cell EP.local{cell.local == ep /\ cell.side == N.Client}) (av:nat) (input:B.bytes_of_len av) (cap work:nat)
  (ts:list (Cut.tick EP.local)) (policy:R.failure_policy) (h:N.rng_history) :
  Lemma (let prior = P.trace EP.project ts in
    let event (q:N.quantum EP.local N.Client av cap) = O.retroactive (P.tick EP.project (Cut.Ran id cell input cap work q)) prior in
    D.probability (EP.client_start ep policy h f p av cap) event <=. risk f (O.prior_shares prior)) =
  [@@FStar.Attributes.inline_let_vc] let prior = P.trace EP.project ts in
  [@@FStar.Attributes.inline_let_vc] let xs = O.prior_shares prior in
  [@@FStar.Attributes.inline_let_vc] let emit = Shared.quantum ticks ep f p av cap in
  [@@FStar.Attributes.inline_let_vc] let event (q:N.quantum EP.local N.Client av cap) = O.retroactive (P.tick EP.project (Cut.Ran id cell input cap work q)) prior in
  [@@FStar.Attributes.inline_let_vc] let test o = event (emit o) in
  let one (r own aux:Start.draw) : Lemma (test (S.observed (S.classical_samples r own aux)) ==> drawn f xs own) =
    let o = S.observed (S.classical_samples r own aux) in
    assert (Start.unpack o == (r,own,aux));
    match r,own,aux with | Some _,Some _,Some _ -> () | _,_,_ -> () in
  FStar.Classical.forall_intro_3 one;
  calc (<=.) {
    D.probability (EP.client_start ep policy h f p av cap) event;
    == { Shared.native ticks ep f p av cap policy h } D.probability (D.map emit (Start.sample policy h)) event;
    == { D.expect_map_as (Start.sample policy h) emit (D.indicator event) (D.indicator test) } D.probability (Start.sample policy h) test;
    <=. { sampling f xs policy h test () } risk f xs;
  }

module T = Atlas.KeySchedule.ActiveChronology
module Drive = Atlas.KeySchedule.ActiveSharedRefresh
module Endpoints = Atlas.KeySchedule.ActiveClassicalEndpoints
module Select = Atlas.KeySchedule.ActiveEndpointStartup
module U = Atlas.KeySchedule.ActiveCredentialUnion
module A = Atlas.KeySchedule.ActiveAliases

let latest (st:T.state EP.local) =
  match st.past with | [] -> false | tick::prior -> O.retroactive (P.tick EP.project tick) (P.trace EP.project prior)

let scheduled (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos) (keys:U.provisioning count)
  (bs:list (A.binding keys)) (f:Endpoints.parameters pub time n) (clock:FStar.SizeT.t) (tail:N.kernel EP.local)
  (b:N.limits) (sid offered cap:nat) (st:T.state EP.local{cap <= st.world.output_left /\ st.world.work_left > 0})
  (c:N.cell EP.local{st.world.at sid == Some c /\ c.live /\ c.side == N.Client}) (ticks:pos)
  (ep:Game.endpoint ticks{ep == c.local /\ Select.select ep}) :
  Lemma (let k = Endpoints.kernel keys bs f clock tail () in
    D.probability (T.step b k st (N.Drive sid offered cap)) latest <=.
    risk f.x (O.prior_shares (P.trace EP.project st.past))) =
  let k = Endpoints.kernel keys bs f clock tail () in
  match c.side with | N.Server -> false_elim () | N.Client ->
  let av = min offered (B.length c.pending) in
  let input:B.bytes_of_len av = B.take av c.pending in
  let work = min b.per_drive st.world.work_left in let h = st.world.rng in
  [@@FStar.Attributes.inline_let_vc] let d = EP.client_start ep f.policy h f.x f.p256 av cap in
  [@@FStar.Attributes.inline_let_vc] let event (q:N.quantum EP.local N.Client av cap) =
    O.retroactive (P.tick EP.project (Cut.Ran sid c input cap work q)) (P.trace EP.project st.past) in
  let move = Drive.advance b k sid offered cap st c in
  assert (k.drive c.side c.local h input cap work == d);
  T.driven_step b k st sid offered cap c;
  D.bind_ext d (T.drive_result k st sid c av cap work (N.Drive sid offered cap)) (fun q -> D.Return (move q));
  calc (<=.) {
    D.probability (T.step b k st (N.Drive sid offered cap)) latest;
    == {} D.probability (D.map move d) latest;
    == { D.expect_map_as d move (D.indicator latest) (D.indicator event) } D.probability d event;
    <=. { startup ticks ep f.x f.p256 sid c av input cap work st.past f.policy h }
      risk f.x (O.prior_shares (P.trace EP.project st.past));
  }
