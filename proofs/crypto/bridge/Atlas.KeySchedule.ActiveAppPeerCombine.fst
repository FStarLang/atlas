module Atlas.KeySchedule.ActiveAppPeerCombine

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
module Enc = Atlas.KeySchedule.Encoding
module Ext = TLS.StateExtension
module L = FStar.List.Tot

let installed (s:DB.state) (x y:nat) (v:TLS.Secrets.secret) =
  let h = H.dh_handle x y in let store = s.stores TLS.Types.DH in
  let honest = Some? (s.exponents y) in
  let row:Log.entry TLS.Types.DH = {source=h;target=h;value=v;honest=honest} in
  DB.replace s TLS.Types.DH (match Log.query h store.log with | Some _ -> store
    | None -> K.install store h h honest v (Log.put row store.log))

// Core is total on these two wire coordinates, even when native DH rejects.
let completed (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (own:C.x25519_private) (peer:C.x25519_public)
  (s:DB.state{S.valid pr s /\ s.exponents (DH.encode (f.public own)) == Some (DH.encode own)}) :
  Lemma (let x = DH.encode (f.public own) in let y = DH.encode peer in let h = H.dh_handle x y in
    let v = DH.shared f (DH.encode own) y in let after = installed s x y v in
    P.checked_handler pr parse (DH.completion f) (Core.Combine x y) s == D.Return (E.Normal (h,after)) /\
    S.valid pr after /\ Ext.extends s after /\ S.target after h == Some h /\ Some? (S.key after h) /\
    (if None? (S.target s h) then S.key after h == Some {K.value=v;honest=Some? (s.exponents y)}
     else S.key after h == S.key s h)) =
  let x = DH.encode (f.public own) in let y = DH.encode peer in let h = H.dh_handle x y in
  let v = DH.shared f (DH.encode own) y in let dh = DH.completion f in let op = Core.Combine x y in
  DH.roundtrip (f.public own); DH.roundtrip own; DH.roundtrip peer; DH.x25519_entry f (f.public own) peer;
  let honest = Some? (s.exponents y) in let store = s.stores TLS.Types.DH in
  let row:Log.entry TLS.Types.DH = {source=h;target=h;value=v;honest=honest} in
  assert (dh.shared (DH.encode own) y == v);
  MD.dh_root h; MD.core_result pr Core.real_policy dh 0 x y s;
  (match Log.query h store.log with
   | Some dst -> TLS.DirectLogs.query store.log h dst; MD.cached_set pr Core.real_policy h honest v s h
   | None -> MD.fresh_set pr Core.real_policy h honest v s;
     TLS.DirectLogs.no_mapping (H.level h) honest v (L.mem v store.log.mapped) store.log.entries;
     MD.z_allows (H.level h) honest v store.log.entries;
     assert (Log.unq Log.Z Log.NoMap h honest v store.log == Log.Logged h (Log.put row store.log));
     K.install_same store h honest v (Log.put row store.log); Log.lookup_put row store.log);
  E.run_invoke op (P.handler pr dh) s;
  assert (P.checked_handler pr parse dh op s == D.Return (E.Normal (h,installed s x y v)));
  S.checked pr parse dh op s;
  S.suffix pr parse dh s (SSProve.Oracle.invoke op);
  E.run_invoke op (P.checked_handler pr parse dh) s;
  let after = installed s x y v in let slot = after.stores TLS.Types.DH in
  TLS.StateInvariant.store 0 after TLS.Types.DH;
  Log.lookup_member h slot.log.entries;
  match Log.lookup h slot.log.entries with | None -> false_elim () | Some e ->
    assert (TLS.StoreInvariant.entry_consistent slot e)

let accepted (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (own:C.x25519_private) (peer:C.x25519_public) (key:C.x25519_shared_secret{f.shared own peer == Some key})
  (s:DB.state{S.valid pr s /\ s.exponents (DH.encode (f.public own)) == Some (DH.encode own)}) :
  Lemma (let x = DH.encode (f.public own) in let y = DH.encode peer in let h = H.dh_handle x y in
    let v = Enc.encode key in let after = installed s x y v in
    P.checked_handler pr parse (DH.completion f) (Core.Combine x y) s == D.Return (E.Normal (h,after)) /\
    S.valid pr after /\ Ext.extends s after /\ S.target after h == Some h /\
    (if None? (S.target s h) then S.key after h == Some {K.value=v;honest=Some? (s.exponents y)}
     else S.key after h == S.key s h)) =
  DH.roundtrip own; DH.roundtrip peer; completed pr parse f own peer s
