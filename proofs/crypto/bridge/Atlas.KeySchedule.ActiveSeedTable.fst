module Atlas.KeySchedule.ActiveSeedTable

// Every native client scalar issued so far is still resident in Core at its
// own public, every resident exponent is a slot, and every DH row holds the
// shared value of an exponent resident at one of its endpoints. Together
// these make Core's DH value for a client share the client's own native
// X25519 result against any peer value, honest or not.

module FC = Atlas.KeySchedule.ActiveFinishedCut
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module C = TLS13.Crypto.Spec
module DB = TLS.Components
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module S = Atlas.KeySchedule.ActiveSharedSchedule
module Pri = Atlas.KeySchedule.ActiveSharedPreplay
module Combine = Atlas.KeySchedule.ActiveAppPeerCombine
module L = FStar.List.Tot

module SO = Atlas.KeySchedule.ActiveStartupOrigin
module O = Atlas.KeySchedule.ActiveAppShareOrigin
module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module CS = TLS13.Spec.StateMachine

// The scalar a client tick issues, read at the same point as O.issued.
let cseed (t:FC.tick) : option C.x25519_private =
  match t with | Cut.Quiet _ -> None | Cut.Ran _ c _ _ _ q ->
    if c.side = N.Client && None? (SO.stored c.local) then
      (match SO.stored q.local' with | Some v -> v.CS.start_client_key_share_private | None -> None)
    else None

let quiet (t:FC.tick) : Lemma (requires O.issued t == None) (ensures cseed t == None) = ()

let rec owned (f:X.functions) (ts:list FC.tick) (db:DB.state) : prop =
  match ts with | [] -> True | t::past -> owned f past db /\
    (match cseed t with | Some sk -> db.exponents (Slot.key f sk) == Some (DH.encode sk) /\ O.issued t == Some (f.public sk)
     | None -> True)

// The shares issued along a trace, as Core public keys.
let rec shares (ts:list FC.tick) : list nat =
  match ts with | [] -> [] | t::past ->
    match O.issued t with | Some pk -> DH.encode pk::shares past | None -> shares past

// No resident exponent is overwritten or removed.
let kept (before after:DB.state) = forall a. Some? (before.exponents a) ==> after.exponents a == before.exponents a

let rec carry (f:X.functions) (ts:list FC.tick) (before after:DB.state) :
  Lemma (requires owned f ts before /\ kept before after) (ensures owned f ts after) (decreases ts) =
  match ts with | [] -> () | _::past -> carry f past before after

let rec resident (f:X.functions) (ts:list FC.tick) (db:DB.state) (t:FC.tick) (sk:C.x25519_private) :
  Lemma (requires owned f ts db /\ L.memP t ts /\ cseed t == Some sk)
    (ensures db.exponents (Slot.key f sk) == Some (DH.encode sk)) (decreases ts) =
  match ts with | [] -> () | t'::past -> FStar.Classical.move_requires (resident f past db t) sk

let good (f:X.functions) (s:DB.state) (x y:nat) (v:TLS.Secrets.secret) =
  (exists e. s.exponents x == Some e /\ v == DH.shared f e y) \/
  (exists e. s.exponents y == Some e /\ v == DH.shared f e x)

let rows (f:X.functions) (s:DB.state) =
  forall (x y:nat). match S.key s (H.dh_handle x y) with | Some row -> good f s x y row.K.value | None -> True

let initial (f:X.functions) : Lemma (owned f [] DB.initial /\ rows f DB.initial /\ Slot.populated f DB.initial) =
  assert (forall (x y:nat). S.key DB.initial (H.dh_handle x y) == None) by
    (FStar.Tactics.norm [delta_only [`%S.key;`%DB.initial;`%DB.initial_store;`%H.dh_handle;`%H.name_of;`%K.empty];iota;zeta;primops];
     FStar.Tactics.smt ())

// Rows depend only on the DH store and the exponent table.
let frame (f:X.functions) (s u:DB.state) :
  Lemma (requires rows f s /\ u.stores TLS.Types.DH == s.stores TLS.Types.DH /\ u.exponents == s.exponents)
    (ensures rows f u) =
  introduce forall (x y:nat). (match S.key u (H.dh_handle x y) with | Some row -> good f u x y row.K.value | None -> True) with (
    assert (H.name_of (H.dh_handle x y) == TLS.Types.DH);
    assert (S.key u (H.dh_handle x y) == S.key s (H.dh_handle x y)))

let combine (f:X.functions) (s:DB.state) (x y e:nat) :
  Lemma (requires rows f s /\ s.exponents x == Some e)
    (ensures rows f (Combine.installed s x y (DH.shared f e y))) =
  let v = DH.shared f e y in let u = Combine.installed s x y v in let h = H.dh_handle x y in
  let store = s.stores TLS.Types.DH in
  assert (u.exponents == s.exponents);
  introduce forall (a b:nat). (match S.key u (H.dh_handle a b) with | Some row -> good f u a b row.K.value | None -> True) with (
    let g = H.dh_handle a b in
    assert (H.name_of g == TLS.Types.DH /\ H.name_of h == TLS.Types.DH);
    match Log.query h store.log with
    | Some _ -> assert (S.key u g == S.key s g)
    | None ->
      if g = h then (
        assert (S.key u g == Some {K.value=v;honest=Some? (s.exponents y)});
        if a = x then () else (H.dh_symmetric x y; assert (a == y /\ b == x)))
      else assert (S.key u g == S.key s g))

let rec listed (es:list (Log.entry TLS.Types.DH)) (x y:nat) :
  Lemma (requires Some? (Log.lookup (H.dh_handle x y) es)) (ensures L.mem x (Pri.shares es) /\ L.mem y (Pri.shares es))
    (decreases es) =
  match es with | [] -> () | e::tl ->
    if e.source = H.dh_handle x y then (if x <= y then () else ())
    else (match e.source with | H.DiffieHellman _ _ -> listed tl x y | _ -> listed tl x y)

// A fresh public outside every DH row may take any exponent.
let seeded (p:TLS.Crypto.primitives) (f:X.functions) (s:DB.state) (k:nat) (ex:nat) :
  Lemma (requires rows f s /\ S.valid p s /\ not (L.mem k (Pri.prior s)))
    (ensures rows f ({s with DB.exponents=(fun a -> if a = k then Some ex else s.exponents a)})) =
  let u = {s with DB.exponents=(fun a -> if a = k then Some ex else s.exponents a)} in
  TLS.StateInvariant.store 0 s TLS.Types.DH;
  let store = s.stores TLS.Types.DH in
  introduce forall (x y:nat). (match S.key u (H.dh_handle x y) with | Some row -> good f u x y row.K.value | None -> True) with (
    let h = H.dh_handle x y in
    assert (H.name_of h == TLS.Types.DH);
    match store.K.keys h with | None -> () | Some _ ->
      assert (Some? (Log.lookup h store.log.entries));
      listed store.log.entries x y;
      assert (u.exponents x == s.exponents x /\ u.exponents y == s.exponents y))

// Core's resident value for a client share is the client's own exponent,
// and Core's DH value on the pair is the client's own X25519 result.
let own_value (f:X.functions{X.realizes f}) (ts:list FC.tick) (db:DB.state) (t:FC.tick) (sk:C.x25519_private) (peer:nat) :
  Lemma (requires owned f ts db /\ rows f db /\ Slot.populated f db /\ L.memP t ts /\ cseed t == Some sk /\ DH.width peer == 32)
    (ensures db.exponents (Slot.key f sk) == Some (DH.encode sk) /\
      (match S.key db (H.dh_handle (Slot.key f sk) peer) with
       | Some row -> row.K.value == DH.shared f (DH.encode sk) peer | None -> True)) =
  resident f ts db t sk;
  let own = Slot.key f sk in
  match S.key db (H.dh_handle own peer) with | None -> () | Some row ->
    assert (good f db own peer row.K.value);
    match db.exponents peer with
    | None -> ()
    | Some e ->
      if row.K.value = DH.shared f (DH.encode sk) peer then () else (
        assert (Slot.slot f db peer);
        eliminate exists (c:C.x25519_private). db.exponents peer == Some (DH.encode c) /\ Slot.key f c == peer with (
          DH.roundtrip c; DH.roundtrip sk; DH.roundtrip (f.public sk); DH.roundtrip (f.public c);
          X.agrees f sk c;
          assert (DH.shared f e own == DH.shared f (DH.encode sk) peer)))

// Exponent writes that spare the DH-row endpoints and a list of protected
// keys covering every issued client share.
let guarded (xs:list nat) (before after:DB.state) =
  forall k. (L.mem k (Pri.prior before) \/ L.mem k xs) ==> after.exponents k == before.exponents k

let rec covers (f:X.functions) (ts:list FC.tick) (xs:list nat) : prop =
  match ts with | [] -> True | t::past -> covers f past xs /\
    (match cseed t with | Some sk -> L.mem (Slot.key f sk) xs | None -> True)

let rec spared (f:X.functions) (ts:list FC.tick) (xs:list nat) (before after:DB.state) :
  Lemma (requires owned f ts before /\ covers f ts xs /\ guarded xs before after) (ensures owned f ts after) (decreases ts) =
  match ts with | [] -> () | _::past -> spared f past xs before after


// Rows survive any exponent write sparing the row endpoints.
let rows_spared (p:TLS.Crypto.primitives) (f:X.functions) (xs:list nat) (s u:DB.state) :
  Lemma (requires rows f s /\ S.valid p s /\ guarded xs s u /\ u.stores TLS.Types.DH == s.stores TLS.Types.DH)
    (ensures rows f u) =
  TLS.StateInvariant.store 0 s TLS.Types.DH;
  let store = s.stores TLS.Types.DH in
  introduce forall (x y:nat). (match S.key u (H.dh_handle x y) with | Some row -> good f u x y row.K.value | None -> True) with (
    let h = H.dh_handle x y in
    assert (H.name_of h == TLS.Types.DH);
    assert (S.key u h == S.key s h);
    match store.K.keys h with | None -> () | Some _ ->
      assert (Some? (Log.lookup h store.log.entries));
      listed store.log.entries x y;
      assert (u.exponents x == s.exponents x /\ u.exponents y == s.exponents y))

let written_populated (f:X.functions) (s:DB.state) (sk:C.x25519_private) :
  Lemma (requires Slot.populated f s) (ensures Slot.populated f (Slot.advance f s (Some sk))) =
  let u = Slot.advance f s (Some sk) in
  introduce forall a. Some? (u.exponents a) /\ DH.width a = 32 ==> Slot.slot f u a with (
    if a = Slot.key f sk then
      introduce exists (w:C.x25519_private). u.exponents a == Some (DH.encode w) /\ Slot.key f w == a with sk and ()
    else if Some? (s.exponents a) && DH.width a = 32 then
      eliminate exists (w:C.x25519_private). s.exponents a == Some (DH.encode w) /\ Slot.key f w == a with
      introduce exists (w:C.x25519_private). u.exponents a == Some (DH.encode w) /\ Slot.key f w == a with w and ())

let rec covered (f:X.functions) (ts:list FC.tick) (db:DB.state) (xs:list nat) :
  Lemma (requires owned f ts db /\ (forall k. L.mem k (shares ts) ==> L.mem k xs)) (ensures covers f ts xs) (decreases ts) =
  match ts with | [] -> () | t::past -> covered f past db xs

// The scalars issued along a trace, newest first.
let rec seeds (ts:list FC.tick) : list C.x25519_private =
  match ts with | [] -> [] | t::past ->
    match cseed t with | Some sk -> sk::seeds past | None -> seeds past

let rec issued_by (ts:list FC.tick) (sk:C.x25519_private) :
  Lemma (requires L.mem sk (seeds ts)) (ensures exists t. L.memP t ts /\ cseed t == Some sk) (decreases ts) =
  match ts with | [] -> () | t::past ->
    match cseed t with
    | Some v -> if v = sk then () else issued_by past sk
    | None -> issued_by past sk

// Core's DH value for any peer and an issued client scalar.
let seed_value (f:X.functions{X.realizes f}) (ts:list FC.tick) (db:DB.state) (sk:C.x25519_private) (peer:nat) :
  Lemma (requires owned f ts db /\ rows f db /\ Slot.populated f db /\ L.mem sk (seeds ts) /\ DH.width peer == 32)
    (ensures db.exponents (Slot.key f sk) == Some (DH.encode sk) /\
      (match S.key db (H.dh_handle (Slot.key f sk) peer) with
       | Some row -> row.K.value == DH.shared f (DH.encode sk) peer | None -> True)) =
  issued_by ts sk;
  eliminate exists t. L.memP t ts /\ cseed t == Some sk with own_value f ts db t sk peer
