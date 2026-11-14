module Atlas.KeySchedule.DerivationExecution

module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module Core = TLS.Core
module P = TLS.Provenance
module M = TLS.MappingEvaluation
module DS = TLS.MappingDerivedStore
module Direct = TLS.DirectLogs
module D = SSProve.Distribution
module E = SSProve.Stopped
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let fresh_result p s h key =
  let n = H.name_of h in
  let next = M.after p s h in
  let store = next.stores n in
  let entry = {Log.source=h; Log.target=h; Log.honest=key.K.honest; Log.value=key.K.value} in
  M.frame p s h;
  P.expected_acceptable p s h key;
  DS.derived_shape h;
  DS.fresh_set p Core.real_policy h key next;
  Direct.no_mapping (H.level h) key.honest key.value (L.mem key.value store.log.mapped) store.log.entries;
  DS.allows h key.honest key.value store.log.entries;
  assert (Log.unq (Core.real_policy.pattern n) Log.NoMap h key.honest key.value store.log ==
    Log.Logged h (Log.put entry store.log));
  assert (K.commit (Core.real_policy.pattern n) Log.NoMap h key.honest key.value store ==
    D.Return (E.Normal (h,K.install store h h key.honest key.value (Log.put entry store.log))))

let installed_row p s h key =
  let store = (M.after p s h).stores (H.name_of h) in
  let entry = {Log.source=h; Log.target=h; Log.honest=key.K.honest; Log.value=key.K.value} in
  K.install_same store h key.honest key.value (Log.put entry store.log);
  Log.lookup_put entry store.log

let installed_frame p s h key other =
  M.frame p s h;
  let next = M.after p s h in
  let store = next.stores (H.name_of h) in
  B.replace_frame next (H.name_of h) other
    (K.install store h h key.K.honest key.K.value
      (Log.put {Log.source=h; Log.target=h; Log.honest=key.honest; Log.value=key.value} store.log))
    h

let extract p limit s n left right h key =
  fresh_result p s h key;
  match H.algorithm h with
  | None -> ()
  | Some a ->
    M.extract_body p Core.real_policy n a left right h s

let expand p limit s n parent resuming label args h key =
  fresh_result p s h key;
  match H.algorithm h with
  | None -> ()
  | Some a ->
    M.expand_body p Core.real_policy n a parent label args h s
