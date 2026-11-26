module Atlas.KeySchedule.ActiveSharedDH

module A = Atlas.KeySchedule.Plan
module S = Atlas.KeySchedule.ActiveSharedSchedule
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module Native = TLS13.Crypto.Spec
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module Core = TLS.Core
module C = TLS.Crypto
module B = TLS.Components
module MD = TLS.MappingDH
module Link = Atlas.KeySchedule.CoreLink
module D = SSProve.Distribution
module E = SSProve.Stopped
module L = FStar.List.Tot
open TLS.Types

let roots (s:B.state) =
  S.key s H.ZeroSalt == Some {K.value=[false];honest=false} /\
  S.key s (H.NoPSK SHA256) == Some {K.value=TLS.Secrets.zeros 256;honest=false} /\
  S.key s (H.ZeroIKM SHA256) == Some {K.value=TLS.Secrets.zeros 256;honest=false}

private let initial () : Lemma (roots B.initial) =
  assert (roots B.initial) by (FStar.Tactics.norm
    [delta_only [`%roots;`%S.key;`%B.initial;`%B.initial_store;`%H.name_of;`%B.seed];iota;zeta]; FStar.Tactics.smt ())

let prefix (#a:Type0) (p:C.primitives) (parse:TLS.Check.transcript) (dh:Core.dh) (prog:SSProve.Oracle.code Core.request Core.response a) :
  Lemma (D.supported (E.run prog (A.checked_handler p parse dh) B.initial)
    (SSProve.Hoare.outcome #a (fun _ next -> roots next /\ S.valid p next))) =
  initial (); TLS.StateInvariant.initial 0;
  S.suffix p parse dh B.initial prog; S.reachable p parse dh prog;
  let d = E.run prog (A.checked_handler p parse dh) B.initial in
  let extends = SSProve.Hoare.outcome #a (fun _ next -> TLS.StateExtension.extends B.initial next) in
  let valid = SSProve.Hoare.outcome #a (fun _ next -> S.valid p next) in
  let post = SSProve.Hoare.outcome #a (fun _ next -> roots next /\ S.valid p next) in
  let one (z:E.result (a & B.state)) : Lemma (extends z /\ valid z ==> post z) =
    match z with | E.Win -> () | E.Normal (_,next) -> if extends z then (
      TLS.StateExtension.lookup B.initial next ZERO_SALT H.ZeroSalt {K.value=[false];honest=false};
      TLS.StateExtension.lookup B.initial next ZERO_IKM (H.ZeroIKM SHA256) {K.value=TLS.Secrets.zeros 256;honest=false};
      TLS.StateExtension.lookup B.initial next PSK (H.NoPSK SHA256) {K.value=TLS.Secrets.zeros 256;honest=false}) in
  FStar.Classical.forall_intro one; D.supported_conj d extends valid;
  D.supported_mono d (fun z -> extends z /\ valid z) post

let after (s:B.state) (x y:nat) (v:TLS.Secrets.secret) =
  let h = H.dh_handle x y in let store = s.stores TLS.Types.DH in
  let row:Log.entry TLS.Types.DH = {source=h;target=h;value=v;honest=true} in
  B.replace s TLS.Types.DH (match Log.query h store.log with | None -> K.install store h h true v (Log.put row store.log)
    | Some _ -> store)

// In particular, a cached dishonest row does not become honest just because
// the second exponent has since been generated.
let combine (p:C.primitives) (parse:TLS.Check.transcript) (f:X.functions{X.realizes f})
  (client server:Native.x25519_private)
  (resident:Native.x25519_private{DH.encode (f.public resident) == DH.encode (f.public client)}) (s:B.state) :
  Lemma (requires S.valid p s /\ roots s /\ s.exponents (DH.encode (f.public client)) == Some (DH.encode resident) /\
    Some? (s.exponents (DH.encode (f.public server))))
    (ensures (let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in let h = H.dh_handle x y in
      let v = DH.shared f (DH.encode client) y in let out = after s x y v in
      A.checked_handler p parse (DH.completion f) (Core.Combine x y) s == D.Return (E.Normal (h,out)) /\
      S.valid p out /\ roots out /\ S.target out h == Some h /\
      (if None? (S.target s h) then S.key out h == Some {K.value=v;honest=true} else S.key out h == S.key s h))) =
  let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in let h = H.dh_handle x y in
  let dh = DH.completion f in let v = DH.shared f (DH.encode client) y in
  DH.roundtrip client; DH.roundtrip resident; DH.roundtrip (f.public client); DH.roundtrip (f.public server);
  DH.public_collision_consistent f client resident server;
  assert (dh.shared (DH.encode resident) y == v);
  let store = s.stores TLS.Types.DH in let row:Log.entry TLS.Types.DH = {source=h;target=h;honest=true;value=v} in
  MD.dh_root h; MD.core_result p Core.real_policy dh 0 x y s;
  (match Log.query h store.log with
   | Some dst -> TLS.DirectLogs.query store.log h dst; MD.cached_set p Core.real_policy h true v s h
   | None -> MD.fresh_set p Core.real_policy h true v s;
     TLS.DirectLogs.no_mapping (H.level h) true v (L.mem v store.log.mapped) store.log.entries;
     MD.z_allows (H.level h) true v store.log.entries;
     assert (Log.unq Log.Z Log.NoMap h true v store.log == Log.Logged h (Log.put row store.log));
     K.install_same store h true v (Log.put row store.log); Log.lookup_put row store.log);
  E.run_invoke (Core.Combine x y) (A.handler p dh) s;
  assert (A.checked_handler p parse dh (Core.Combine x y) s == D.Return (E.Normal (h,after s x y v)));
  S.checked p parse dh (Core.Combine x y) s
