module Atlas.KeySchedule.ActiveAppPeerHistory

module N = Atlas.KeySchedule.ActiveHandshake
module O = Atlas.KeySchedule.ActiveAppShareOrigin
module P = Atlas.KeySchedule.ActiveTraceProjection
module C = Atlas.KeySchedule.ActiveCut
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module HS = Atlas.KeySchedule.ActiveAppPeerHandshake
module Peer = Atlas.KeySchedule.ActiveAppPeerFlight
module S = Atlas.KeySchedule.ActiveSharedSchedule
module Pri = Atlas.KeySchedule.ActiveSharedPreplay
module DB = TLS.Components
module H = TLS.Handles
module Ext = TLS.StateExtension
module L = FStar.List.Tot
module Combine = Atlas.KeySchedule.ActiveAppPeerCombine
module ST = Atlas.KeySchedule.ActiveSeedTable
module Risk = Atlas.KeySchedule.ActiveAppTurnRisk
module E = SSProve.Stopped
module Shared = Atlas.KeySchedule.ActiveSharedStartup

type past = list (C.tick CS.connection_state)

// Beyond a slot for every tracked share, Core keeps each issued client
// scalar at its public, holds only slots, and fills DH rows from residents.
let offers (f:X.functions) (ts:past) (db:DB.state) =
  (forall (w:N.agreement). O.tracked ts w ==> Slot.slot f db (DH.encode w.client_share)) /\
  ST.owned f ts db /\ ST.rows f db /\ Slot.populated f db

let initial (f:X.functions) : Lemma (offers f [] DB.initial) = ST.initial f

let offer_step (f:X.functions) (ts:past) (t:C.tick CS.connection_state) (before after:DB.state) :
  Lemma (requires offers f ts before /\ Atlas.KeySchedule.ActiveAppStartupLedger.preserves_slots f before after /\
    (match O.issued t with | None -> True | Some pk -> Slot.slot f after (DH.encode pk) /\
      (match ST.cseed t with | Some sk -> after.exponents (Slot.key f sk) == Some (DH.encode sk) /\ pk == f.public sk | None -> True)) /\
    ST.kept before after /\ ST.rows f after /\ Slot.populated f after)
    (ensures offers f (t::ts) after) =
  (match O.issued t with | None -> ST.quiet t | Some _ -> ());
  ST.carry f ts before after;
  let each (w:N.agreement) : Lemma (O.tracked (t::ts) w ==> Slot.slot f after (DH.encode w.client_share)) =
    match O.issued t with | None | Some _ -> () in
  FStar.Classical.forall_intro each

// A fresh exponent write which spares the protected keys.
let offer_spared (f:X.functions) (ts:past) (t:C.tick CS.connection_state) (xs:list nat) (before after:DB.state) :
  Lemma (requires offers f ts before /\ Atlas.KeySchedule.ActiveAppStartupLedger.preserves_slots f before after /\
    (match O.issued t with | None -> True | Some pk -> Slot.slot f after (DH.encode pk)) /\
    (match ST.cseed t with | Some sk -> after.exponents (Slot.key f sk) == Some (DH.encode sk) /\ O.issued t == Some (f.public sk)
     | None -> True) /\
    ST.covers f ts xs /\ ST.guarded xs before after /\ ST.rows f after /\ Slot.populated f after)
    (ensures offers f (t::ts) after) =
  ST.spared f ts xs before after;
  let each (w:N.agreement) : Lemma (O.tracked (t::ts) w ==> Slot.slot f after (DH.encode w.client_share)) =
    match O.issued t with | None | Some _ -> () in
  FStar.Classical.forall_intro each

// A server flight: a fresh exponent off every protected key, then possibly a read.
let flight_offers (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (ts:past) (t:C.tick CS.connection_state) (before after:DB.state) (sk:option Cr.x25519_private)
  (read:option (Cr.x25519_public & Cr.x25519_shared_secret & TLS13.Bytes.bytes)) :
  Lemma (requires offers f ts before /\ S.valid p before /\ O.issued t == None /\
    Atlas.KeySchedule.ActiveAppStartupLedger.preserves_slots f before after /\
    (match sk with | None -> True | Some k -> not (L.mem (Slot.key f k) (L.append (Pri.prior before) (ST.shares ts)))) /\
    (let mid = Slot.advance f before sk in
     match read,sk with
     | None,_ -> after == mid
     | Some (peer,key,raw),Some k -> f.shared k peer == Some key /\
       Peer.readback p parse f mid after (DH.encode peer) (Slot.key f k) key raw
     | Some _,None -> False))
    (ensures offers f (t::ts) after) =
  ST.quiet t;
  let xs = ST.shares ts in let mid = Slot.advance f before sk in
  let each (a:nat) : Lemma ((L.mem a (Pri.prior before) \/ L.mem a xs) ==> mid.exponents a == before.exponents a) =
    L.append_mem (Pri.prior before) xs a in
  FStar.Classical.forall_intro each;
  (match sk with | None -> () | Some k -> ST.written_populated f before k);
  ST.rows_spared p f xs before mid;
  ST.covered f ts before xs;
  match read with
  | None -> offer_spared f ts t xs before after
  | Some (peer,key,raw) ->
    let Some k = sk in let x = DH.encode peer in let y = Slot.key f k in
    DH.roundtrip k; DH.roundtrip peer;
    assert (DH.shared f (DH.encode k) x == Atlas.KeySchedule.Encoding.encode key);
    ST.combine f mid y x (DH.encode k);
    ST.frame f (Combine.installed mid y x (Atlas.KeySchedule.Encoding.encode key)) after;
    offer_spared f ts t xs before after

let rec unmoved (db s:DB.state) (ys:list nat) (k:nat) :
  Lemma (requires not (L.existsb (Risk.moved db s) ys) /\ L.mem k ys) (ensures s.exponents k == db.exponents k) =
  match ys with | y::tl -> if y = k then () else unmoved db s tl k

let unexposed (xs:list nat) (before:DB.state) (out:Shared.end_of_turn) :
  Lemma (requires not (Risk.exposed xs before out))
    (ensures (match out with | E.Win -> True | E.Normal (_,after) -> ST.guarded xs before after)) =
  match out with | E.Win -> () | E.Normal (_,after) ->
    let each (k:nat) : Lemma ((L.mem k (Pri.prior before) \/ L.mem k xs) ==> after.exponents k == before.exponents k) =
      Risk.member_append k (Pri.prior before) xs;
      if L.mem k (Risk.protected xs before) then unmoved before after (Risk.protected xs before) k in
    FStar.Classical.forall_intro each

// The bit belongs to this orientation and this issuance, not to the
// current exponent table at Finished. A later startup cannot change it.
let stamp (ts:past) (db:DB.state) (peer:Cr.x25519_public) (own:nat) (key:Cr.x25519_shared_secret) (bit:bool) =
  S.key db (H.dh_handle (DH.encode peer) own) == Some (HS.stored (Atlas.KeySchedule.Encoding.encode key) bit) /\
  (forall (w:N.agreement). w.client_share == peer /\ O.tracked ts w ==> bit)

let birth (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions) (ts:past)
  (peer:Cr.x25519_public) (own:nat) (key:Cr.x25519_shared_secret) (hello:TLS13.Bytes.bytes)
  (before after:DB.state) :
  Lemma (requires offers f ts before /\ Peer.readback p parse f before after (DH.encode peer) own key hello)
    (ensures stamp ts after peer own key (Some? (before.exponents (DH.encode peer)))) =
  let each (w:N.agreement) : Lemma (w.client_share == peer /\ O.tracked ts w ==> Some? (before.exponents (DH.encode peer))) =
    if w.client_share == peer && O.tracked ts w then (
      assert (Slot.slot f before (DH.encode peer));
      eliminate exists (v:Cr.x25519_private). before.exponents (DH.encode peer) == Some (DH.encode v) /\
        Slot.key f v == DH.encode peer with ()) in
  FStar.Classical.forall_intro each

let root_listed (p:TLS.Crypto.primitives) (db:DB.state{S.valid p db}) (x y:nat)
  (k:TLS.Store.stored{S.key db (H.dh_handle x y) == Some k}) :
  Lemma (L.mem x (Pri.prior db)) =
  if not (L.mem x (Pri.prior db)) then (
    let h = H.dh_handle x y in let row = db.stores TLS.Types.DH in
    Pri.absent row.log.entries y x; H.dh_symmetric x y;
    TLS.StateInvariant.store 0 db TLS.Types.DH;
    assert (TLS.Log.query h row.log == None);
    TLS.StoreInvariant.fresh_has_no_key row h)

let advance (p:TLS.Crypto.primitives) (ts:past) (t:C.tick CS.connection_state)
  (peer:Cr.x25519_public) (own:nat) (key:Cr.x25519_shared_secret) (bit:bool)
  (before:DB.state{S.valid p before /\ stamp ts before peer own key bit})
  (after:DB.state{Ext.extends before after}) :
  Lemma (requires (match O.issued t with | None -> True | Some pk -> not (L.mem (DH.encode pk) (Pri.prior before))))
    (ensures stamp (t::ts) after peer own key bit) =
  let x = DH.encode peer in let h = H.dh_handle x own in let k = HS.stored (Atlas.KeySchedule.Encoding.encode key) bit in
  Ext.lookup before after (H.name_of h) h k;
  root_listed p before x own k;
  let each (w:N.agreement) : Lemma (w.client_share == peer /\ O.tracked (t::ts) w ==> bit) =
    match O.issued t with | None | Some _ -> () in
  FStar.Classical.forall_intro each

module Start = Atlas.KeySchedule.ActiveAppStartupLedger
module EP = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology

let startup (p:TLS.Crypto.primitives) (f:X.functions) (j:nat) (st:T.state EP.local) (act:N.action)
  (before:DB.state{S.valid p before /\ offers f (P.trace EP.project st.past) before})
  (z:Start.pair{Start.related p f j st act before z}) :
  Lemma (match snd z with | E.Win -> False | E.Normal (_,after) ->
    let prior = P.trace EP.project st.past in let now = P.trace EP.project (fst z).past in
    not (Risk.exposed (ST.shares prior) before (snd z)) ==> (offers f now after /\
    (forall peer own key bit. stamp prior before peer own key bit ==> stamp now after peer own key bit))) =
  let u,out = z in match out with | E.Win -> false_elim () | E.Normal (receipt,after) ->
  let prior = P.trace EP.project st.past in let xs = ST.shares prior in
  let t::_ = u.past in let tick = P.tick EP.project t in
  assert (P.trace EP.project u.past == tick::prior);
  if not (Risk.exposed xs before out) then (
    unexposed xs before out;
    eliminate exists (x:Atlas.KeySchedule.ActiveClientStart.draw). after == Atlas.KeySchedule.ActiveFocusedStartup.state f before x /\
      (match ST.cseed tick with | Some sk -> x == Some sk /\ O.issued tick == Some (f.public sk) | None -> True) with (
      (match x with
       | None -> ()
       | Some sk ->
         assert (Atlas.KeySchedule.ActiveFocusedStartup.state f before (Some sk) == Slot.advance f before (Some sk)) by (FStar.Tactics.trefl ());
         ST.written_populated f before sk);
      assert (after.stores == before.stores);
      ST.rows_spared p f xs before after;
      ST.covered f prior before xs);
    (match receipt.offer with | None | Some _ -> ());
    offer_spared f prior tick xs before after;
    let each (peer:Cr.x25519_public) (own:nat) (key:Cr.x25519_shared_secret) (bit:bool) :
      Lemma (stamp prior before peer own key bit ==> stamp (tick::prior) after peer own key bit) =
      if stamp prior before peer own key bit then advance p prior tick peer own key bit before after in
    FStar.Classical.forall_intro (fun peer -> FStar.Classical.forall_intro_3 (each peer)))
