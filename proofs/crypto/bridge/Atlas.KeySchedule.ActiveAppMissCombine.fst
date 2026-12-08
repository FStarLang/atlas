module Atlas.KeySchedule.ActiveAppMissCombine

// Core's Combine and the no-PSK handshake derivation from whatever exponent
// is resident for the client share. This is the Core half of a client read
// whose ServerHello has no cached server flight (a cache miss, e.g. an
// attacker-chosen server share). Only residency is assumed, not that the
// exponent is the client's native scalar, so the same run serves the
// normality obligation at every Core state of the invariant.

module H = TLS.Handles
module K = TLS.Store
module DB = TLS.Components
module Log = TLS.Log
module Core = TLS.Core
module MD = TLS.MappingDH
module D = SSProve.Distribution
module E = SSProve.Stopped
module P = Atlas.KeySchedule.Plan
module S = Atlas.KeySchedule.ActiveSharedSchedule
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module C = TLS13.Crypto.Spec
module Ext = TLS.StateExtension
module L = FStar.List.Tot
module N = Atlas.KeySchedule.NoPSKExecution
module M = Atlas.KeySchedule.Derivations
module A = Atlas.KeySchedule.Adaptive
module HS = Atlas.KeySchedule.ActiveAppPeerHandshake
module Root = Atlas.KeySchedule.ActiveSharedDH
module PF = Atlas.KeySchedule.ActiveAppPeerFlight
module Combine = Atlas.KeySchedule.ActiveAppPeerCombine
module TB = TLS13.Bytes
module O = SSProve.Oracle
module AE = Atlas.KeySchedule.AdaptiveExecution

type code (a:Type0) = O.code Core.request Core.response a

// The DH value Core installs (or finds) for the pair: an existing row's
// value, else the shared value on the resident exponent e.
let value (f:X.functions) (s:DB.state) (x y:nat) (e:nat) : TLS.Secrets.secret =
  let h = H.dh_handle x y in
  match S.target s h with
  | None -> DH.shared f e y
  | Some _ -> (match S.key s h with | Some row -> row.K.value | None -> DH.shared f e y)

let completed_at (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (own peer:C.x25519_public) (e:nat)
  (s:DB.state{S.valid pr s /\ s.exponents (DH.encode own) == Some e}) :
  Lemma (let x = DH.encode own in let y = DH.encode peer in let h = H.dh_handle x y in
    let v = DH.shared f e y in let after = Combine.installed s x y v in
    P.checked_handler pr parse (DH.completion f) (Core.Combine x y) s == D.Return (E.Normal (h,after)) /\
    S.valid pr after /\ Ext.extends s after /\ S.target after h == Some h /\ Some? (S.key after h) /\
    (if None? (S.target s h) then S.key after h == Some {K.value=v;honest=Some? (s.exponents y)}
     else S.key after h == S.key s h)) =
  let x = DH.encode own in let y = DH.encode peer in let h = H.dh_handle x y in
  let v = DH.shared f e y in let dh = DH.completion f in let op = Core.Combine x y in
  DH.roundtrip own; DH.roundtrip peer; DH.x25519_peer f false e peer; DH.x25519_entry f own peer;
  let honest = Some? (s.exponents y) in let store = s.stores TLS.Types.DH in
  let row:Log.entry TLS.Types.DH = {source=h;target=h;value=v;honest=honest} in
  assert (dh.shared e y == v);
  MD.dh_root h; MD.core_result pr Core.real_policy dh 0 x y s;
  (match Log.query h store.log with
   | Some dst -> TLS.DirectLogs.query store.log h dst; MD.cached_set pr Core.real_policy h honest v s h
   | None -> MD.fresh_set pr Core.real_policy h honest v s;
     TLS.DirectLogs.no_mapping (H.level h) honest v (L.mem v store.log.mapped) store.log.entries;
     MD.z_allows (H.level h) honest v store.log.entries;
     assert (Log.unq Log.Z Log.NoMap h honest v store.log == Log.Logged h (Log.put row store.log));
     K.install_same store h honest v (Log.put row store.log); Log.lookup_put row store.log);
  E.run_invoke op (P.handler pr dh) s;
  assert (P.checked_handler pr parse dh op s == D.Return (E.Normal (h,Combine.installed s x y v)));
  S.checked pr parse dh op s;
  S.suffix pr parse dh s (SSProve.Oracle.invoke op);
  E.run_invoke op (P.checked_handler pr parse dh) s;
  let after = Combine.installed s x y v in let slot = after.stores TLS.Types.DH in
  TLS.StateInvariant.store 0 after TLS.Types.DH;
  Log.lookup_member h slot.log.entries;
  match Log.lookup h slot.log.entries with | None -> false_elim () | Some e ->
    assert (TLS.StoreInvariant.entry_consistent slot e)

let exponents_installed (s:DB.state) (x y:nat) (v:TLS.Secrets.secret) :
  Lemma ((Combine.installed s x y v).exponents == s.exponents) = ()

// Local copies of PeerFlight's private helpers.
private let rec singleton_bind (#a #b:Type0) (prog:code a) (k:a -> code b)
  (step:E.handler Core.request Core.response DB.state) (s u:DB.state) (v:a) :
  Lemma (requires E.run prog step s == D.Return (E.Normal (v,u)))
    (ensures E.run (O.bind prog k) step s == E.run (k v) step u) (decreases prog) =
  match prog with
  | O.Ret _ -> ()
  | O.Fail | O.Flip _ _ | O.Choose _ _ _ -> false_elim ()
  | O.Call q f -> match step q s with
    | D.Return (E.Normal (reply,t)) ->
      E.call_normal q f step s t reply;
      E.call_normal q (fun x -> O.bind (f x) k) step s t reply;
      singleton_bind (f reply) k step t u v
    | D.Abort | D.Weighted _ _ _ | D.Choice _ _ | D.Return E.Win -> false_elim ()

private let read_suffix (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (s mid u:DB.state) (x y:nat) (r:N.nodes) (client server:TLS.Store.stored) :
  Lemma (requires P.checked_handler p parse dh (Core.Combine y x) s == D.Return (E.Normal (H.dh_handle x y,mid)) /\
    HS.run p parse dh mid (A.handshake_commands r) == D.Return (E.Normal ((),u)) /\
    S.key u (P.address r.client_handshake) == Some client /\ S.key u (P.address r.server_handshake) == Some server)
    (ensures PF.executes (P.checked_handler p parse dh) s u x y r client server) =
  let step = P.checked_handler p parse dh in let h = H.dh_handle x y in
  let prefix = P.program (A.handshake_commands r) in
  introduce forall (a:Type0) (k:A.answer -> A.answer -> code a).
    E.run (PF.program x y r k) step s ==
    E.run (k (AE.answer (P.address r.client_handshake) client)
      (AE.answer (P.address r.server_handshake) server)) step u with (
    E.call_normal (Core.Combine y x) (PF.derived r k) step s mid h;
    assert (E.run (PF.program x y r k) step s == E.run (O.bind prefix (PF.reads r k)) step mid);
    singleton_bind prefix (PF.reads r k) step mid u ();
    let c = P.address r.client_handshake in let t = P.address r.server_handshake in
    AE.get p parse dh u c client; AE.get p parse dh u t server;
    E.call_normal #Core.request #a #DB.state #Core.response (Core.GetOutput c) (PF.second r k) step u u (AE.answer c client);
    E.call_normal #Core.request #a #DB.state #Core.response (Core.GetOutput t) (k (AE.answer c client)) step u u (AE.answer t server))

// The miss program run from any Core state where the client share own has a
// resident exponent e: the handshake secrets are the no-PSK schedule on the
// pair's DH value (`value`), and the continuation runs at the derived state.
let resident_at (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (own peer:C.x25519_public) (e:nat) (hello:TLS.Types.bytes{N.compatible parse (DH.encode peer) (DH.encode own) hello hello})
  (s:DB.state{S.valid pr s /\ Root.roots s /\ s.exponents (DH.encode own) == Some e}) :
  GTot (out:(DB.state & TLS.Store.stored & TLS.Store.stored){let u,client,server = out in
    let x = DH.encode peer in let y = DH.encode own in let r = N.make_nodes x y hello hello in
    let m = M.no_psk pr (value f s y x e) hello hello in
    S.valid pr u /\ Ext.extends s u /\ s.exponents == u.exponents /\
    u.stores TLS.Types.DH == (Combine.installed s y x (DH.shared f e x)).stores TLS.Types.DH /\
    Some? (S.key u (P.address r.master)) /\
    client.K.value == m.client_handshake /\ server.K.value == m.server_handshake /\
    PF.executes (P.checked_handler pr parse (DH.completion f)) s u x y r client server}) =
  let x = DH.encode peer in let y = DH.encode own in let r = N.make_nodes x y hello hello in
  let dh = DH.completion f in let h = H.dh_handle x y in
  completed_at pr parse f own peer e s; H.dh_symmetric x y;
  let mid = Combine.installed s y x (DH.shared f e x) in
  exponents_installed s y x (DH.shared f e x);
  Ext.lookup s mid (H.name_of H.ZeroSalt) H.ZeroSalt (HS.stored [false] false);
  let zero = HS.stored (TLS.Secrets.zeros 256) false in
  Ext.lookup s mid (H.name_of (H.NoPSK TLS.Types.SHA256)) (H.NoPSK TLS.Types.SHA256) zero;
  Ext.lookup s mid (H.name_of (H.ZeroIKM TLS.Types.SHA256)) (H.ZeroIKM TLS.Types.SHA256) zero;
  let Some row = S.key mid h in
  assert (row.K.value == value f s y x e);
  let u = HS.handshake pr parse dh x y hello row.value row.honest r mid in
  let m = M.no_psk pr row.value hello hello in
  let client = HS.stored m.client_handshake row.honest in let server = HS.stored m.server_handshake row.honest in
  Ext.transitive s mid u; read_suffix pr parse dh s mid u x y r client server;
  u,client,server
