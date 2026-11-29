module Atlas.KeySchedule.ActiveAppClientPrimaryDH

module W = Atlas.KeySchedule.ActivePairOfferWait
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Cr = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Client = Atlas.KeySchedule.ActiveAppClientOfferDH
module Combine = Atlas.KeySchedule.ActiveAppPeerCombine
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module S = Atlas.KeySchedule.ActiveSharedSchedule
module P = Atlas.KeySchedule.Plan
module Core = TLS.Core
module H = TLS.Handles
module K = TLS.Store
module DB = TLS.Components
module D = SSProve.Distribution
module E = SSProve.Stopped
module Enc = Atlas.KeySchedule.Encoding

let coordinates (x:W.local) =
  match x.progress with | W.Received sh _ _ offer ->
    (match CS.server_hello_kex sh with | Some (|Cr.KexX25519,peer|) ->
      Some (offer.start_client_key_share_public,peer) | _ -> None)
  | _ -> None

// Cached rows are not overwritten. Even with generated shares, this
// lemma does not turn an earlier row into evidence for this session.
let generated (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions{X.realizes f})
  (own peer:Cr.x25519_private) (db:DB.state{S.valid pr db /\ Slot.slot f db (DH.encode (f.public own))}) :
  Lemma (let x = DH.encode (f.public own) in let y = DH.encode (f.public peer) in
    let h = H.dh_handle x y in match f.shared own (f.public peer) with | None -> False | Some v ->
    let after = Combine.installed db x y (Enc.encode v) in
    P.checked_handler pr parse (DH.completion f) (Core.Combine x y) db == D.Return (E.Normal (h,after)) /\
    S.valid pr after /\ TLS.StateExtension.extends db after /\ S.target after h == Some h /\
    (if None? (S.target db h) then S.key after h == Some {K.value=Enc.encode v;honest=Some? (db.exponents y)}
     else S.key after h == S.key db h)) =
  let x = DH.encode (f.public own) in
  X.accepts f own peer;
  eliminate exists (sk:Cr.x25519_private). db.exponents x == Some (DH.encode sk) /\ Slot.key f sk == x with (
    DH.public_collision_consistent f own sk peer;
    let Some v = f.shared own (f.public peer) in Combine.accepted pr parse f sk (f.public peer) v db)

let at_cursor (p:U.profile) (x:W.local) (ep:Ep.local{U.aligned p x ep})
  (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (f:X.functions{X.realizes f})
  (own peer:Cr.x25519_private)
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:DB.state{S.valid pr db}) :
  Lemma (requires coordinates x == Some (f.public own,f.public peer) /\
    (match ep.conn.cs_model.model_handshake.hs_start with | Some s -> s.start_client_key_share_private == Some own | _ -> False) /\
    Slot.slot f db (DH.encode (f.public own)))
    (ensures Client.deriving x /\ Derive.selected ep /\ Derive.shared flight f ep == f.shared own (f.public peer) /\
      (match Derive.shared flight f ep with | None -> False | Some v ->
        let a = DH.encode (f.public own) in let b = DH.encode (f.public peer) in let h = H.dh_handle a b in
        let after = Combine.installed db a b (Enc.encode v) in
        P.checked_handler pr parse (DH.completion f) (Core.Combine a b) db == D.Return (E.Normal (h,after)) /\
        S.valid pr after /\ TLS.StateExtension.extends db after /\
        (if None? (S.target db h) then S.key after h == Some {K.value=Enc.encode v;honest=Some? (db.exponents b)}
         else S.key after h == S.key db h))) =
  let W.Received sh _ _ _ = x.progress in let Some (|g,pk|) = CS.server_hello_kex sh in
  assert (g == Cr.KexX25519 /\ pk == f.public peer); Client.selected p x ep;
  assert (Derive.shared flight f ep == f.shared own (f.public peer));
  generated pr parse f own peer db

module F = Atlas.KeySchedule.ActiveAppFlightCache
module Writer = Atlas.KeySchedule.ActiveAppWriterAgreement
module Hist = Atlas.KeySchedule.ActiveAppPeerHistory
module A = Atlas.KeySchedule.ActiveAgreement
module HS = Atlas.KeySchedule.ActiveAppPeerHandshake
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module Cut = Atlas.KeySchedule.ActiveCut
module N = Atlas.KeySchedule.ActiveHandshake
module Proj = Atlas.KeySchedule.ActiveTraceProjection

private let issued (t:Cut.tick Ep.local) (id:N.sid) (offer:CS.handshake_start{Ledger.offer_at t == Some (id,offer)}) :
  Lemma (Origin.issued (Proj.tick Ep.project t) == Some offer.start_client_key_share_public) =
  let Cut.Ran i c input cap work q = t in
  match c.side with | N.Server -> false_elim () | N.Client ->
    match q.outcome,q.local'.conn.cs_model.model_handshake.hs_start with | N.Running,Some _ -> () | _ -> false_elim ()

let rec receipt (ts:list (Cut.tick Ep.local)) (id:N.sid)
  (offer:CS.handshake_start{FStar.List.Tot.mem (id,offer) (Ledger.offers_at ts)})
  (w:N.agreement{w.client_share == offer.start_client_key_share_public}) :
  Lemma (ensures Origin.tracked (Proj.trace Ep.project ts) w) (decreases ts) =
  match ts with | [] -> false_elim () | t::prior ->
    match Ledger.offer_at t with | Some (j,v) ->
      if j = id && v = offer then issued t id offer else receipt prior id offer w
    | None -> receipt prior id offer w

let from_writer (p:U.profile) (x:W.local) (ep:Ep.local{U.aligned p x ep})
  (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (f:X.functions{X.realizes f})
  (slot:F.entry) (ts:list (Cut.tick Ep.local)) (own:Cr.x25519_private)
  (id:N.sid) (offer:CS.handshake_start{FStar.List.Tot.mem (id,offer) (Ledger.offers_at ts) /\
    offer.start_client_key_share_public == slot.peer})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:DB.state{let past = Proj.trace Ep.project ts in
    S.valid pr db /\ F.vouched past db slot /\ Hist.offers f past db}) :
  Lemma (requires (match coordinates x with | Some (a,b) -> a == f.public own /\ a == slot.peer /\ DH.encode b == slot.own
    | None -> False) /\ (match ep.conn.cs_model.model_handshake.hs_start with | Some s -> s.start_client_key_share_private == Some own
    | _ -> False))
    (ensures Derive.selected ep /\ (match Derive.shared flight f ep with | None -> False | Some v ->
      let a = DH.encode slot.peer in let b = slot.own in let h = H.dh_handle a b in
      let after = Combine.installed db a b (Enc.encode v) in
      P.checked_handler pr parse (DH.completion f) (Core.Combine a b) db == D.Return (E.Normal (h,after)) /\
      S.valid pr after /\ TLS.StateExtension.extends db after /\
      F.resident slot v true after /\ S.key after h == Some (HS.stored (Enc.encode v) true))) =
  let past = Proj.trace Ep.project ts in
  eliminate exists (seed:Cr.x25519_private) (key:Cr.x25519_shared_secret) (bit:bool).
    slot.own == DH.encode (Cr.x25519_public_from_private seed) /\ Cr.x25519_shared seed slot.peer == Some key /\
    F.tracked past slot key bit db with (
    let Some (a,b) = coordinates x in DH.roundtrip b; DH.roundtrip (f.public seed);
    let w : N.agreement = {N.leaf_point=TLS13.Bytes.zeros 64;suite=TLS13.Types.TLS_AES_128_GCM_SHA256;
      client_share=slot.peer;server_share=slot.peer;through_finished=TLS13.Bytes.zeros 64;
      client_hs=key;server_hs=key;app={N.client_app=key;server_app=key}} in
    receipt ts id offer w;
    assert (Slot.slot f db (DH.encode slot.peer) /\ bit);
    assert (b == f.public seed); X.agrees f own seed;
    at_cursor p x ep flight f own seed pr parse db;
    assert (Derive.shared flight f ep == Some key);
    let h = H.dh_handle (DH.encode a) slot.own in
    let after = Combine.installed db (DH.encode a) slot.own (Enc.encode key) in
    F.frame slot key bit db after;
    TLS.StateExtension.lookup db after (H.name_of h) h (HS.stored (Enc.encode key) bit))

let primary_state (p:U.profile) (x:W.local{Some? (coordinates x)}) (ep:Ep.local{U.aligned p x ep})
  (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (f:X.functions) :
  Lemma (Derive.selected ep /\ (let Some (a,b) = coordinates x in let Some s = ep.conn.cs_model.model_handshake.hs_start in
    s.start_client_key_share_public == a /\ Derive.shared flight f ep ==
      (match s.start_client_key_share_private with | None -> None | Some own -> f.shared own b))) =
  let W.Received sh _ _ v = x.progress in let Some (|g,b|) = CS.server_hello_kex sh in
  assert (g == Cr.KexX25519); Client.selected p x ep;
  let Some s = ep.conn.cs_model.model_handshake.hs_start in
  assert (Atlas.KeySchedule.ActivePairStartupGame.erase s == v /\ ep.conn.cs_model.model_handshake.hs_server_hello == Some sh);
  match s.start_client_key_share_private with | None | Some _ -> ()

let matched (p:U.profile) (x:W.local) (ep:Ep.local{U.aligned p x ep})
  (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (f:X.functions{X.realizes f})
  (slot:F.entry) (ts:list (Cut.tick Ep.local)) (id:N.sid)
  (offer:CS.handshake_start{FStar.List.Tot.mem (id,offer) (Ledger.offers_at ts) /\ offer.start_client_key_share_public == slot.peer})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (db:DB.state{let past = Proj.trace Ep.project ts in
    S.valid pr db /\ F.vouched past db slot /\ Hist.offers f past db}) :
  Lemma (requires (match coordinates x with | Some (a,b) -> a == slot.peer /\ DH.encode b == slot.own | None -> False))
    (ensures Derive.selected ep /\ (match Derive.shared flight f ep with
      | None -> None? (Some?.v ep.conn.cs_model.model_handshake.hs_start).start_client_key_share_private
      | Some v -> let a = DH.encode slot.peer in let h = H.dh_handle a slot.own in
        let after = Combine.installed db a slot.own (Enc.encode v) in
        P.checked_handler pr parse (DH.completion f) (Core.Combine a slot.own) db == D.Return (E.Normal (h,after)) /\
        S.valid pr after /\ TLS.StateExtension.extends db after /\ F.resident slot v true after /\
        S.key after h == Some (HS.stored (Enc.encode v) true))) =
  primary_state p x ep flight f;
  let Some s = ep.conn.cs_model.model_handshake.hs_start in
  match s.start_client_key_share_private with
  | None -> assert (Derive.shared flight f ep == None)
  | Some own ->
    assert (FStar.Seq.equal s.start_client_key_share_public (Cr.x25519_public_from_private own));
    FStar.Seq.lemma_eq_elim s.start_client_key_share_public (Cr.x25519_public_from_private own);
    from_writer p x ep flight f slot ts own id offer pr parse db
