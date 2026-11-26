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

type past = list (C.tick CS.connection_state)

let offers (f:X.functions) (ts:past) (db:DB.state) =
  forall (w:N.agreement). O.tracked ts w ==> Slot.slot f db (DH.encode w.client_share)

let offer_step (f:X.functions) (ts:past) (t:C.tick CS.connection_state) (before after:DB.state) :
  Lemma (requires offers f ts before /\ Atlas.KeySchedule.ActiveAppStartupLedger.preserves_slots f before after /\
    (match O.issued t with | None -> True | Some pk -> Slot.slot f after (DH.encode pk)))
    (ensures offers f (t::ts) after) =
  let each (w:N.agreement) : Lemma (O.tracked (t::ts) w ==> Slot.slot f after (DH.encode w.client_share)) =
    match O.issued t with | None | Some _ -> () in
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
module Risk = Atlas.KeySchedule.ActiveAppTurnRisk
module E = SSProve.Stopped

let startup (p:TLS.Crypto.primitives) (f:X.functions) (j:nat) (st:T.state EP.local) (act:N.action)
  (before:DB.state{S.valid p before /\ offers f (P.trace EP.project st.past) before})
  (z:Start.pair{Start.related p f j st act before z}) :
  Lemma (match snd z with | E.Win -> False | E.Normal (_,after) ->
    let prior = P.trace EP.project st.past in let now = P.trace EP.project (fst z).past in
    offers f now after /\
    (not (Risk.stale before (snd z)) ==> (forall peer own key bit.
      stamp prior before peer own key bit ==> stamp now after peer own key bit))) =
  let u,out = z in match out with | E.Win -> false_elim () | E.Normal (receipt,after) ->
  let prior = P.trace EP.project st.past in
  let t::_ = u.past in let tick = P.tick EP.project t in
  assert (P.trace EP.project u.past == tick::prior);
  (match receipt.offer with | None | Some _ -> ());
  offer_step f prior tick before after;
  if not (Risk.stale before out) then (
    let each (peer:Cr.x25519_public) (own:nat) (key:Cr.x25519_shared_secret) (bit:bool) :
      Lemma (stamp prior before peer own key bit ==> stamp (tick::prior) after peer own key bit) =
      if stamp prior before peer own key bit then advance p prior tick peer own key bit before after in
    FStar.Classical.forall_intro (fun peer -> FStar.Classical.forall_intro_3 (each peer)))
