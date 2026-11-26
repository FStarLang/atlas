module Atlas.KeySchedule.ActivePairPrivateSetup

open TLS.Types
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module K = TLS.Store
module H = TLS.Handles
module Log = TLS.Log
module EP = TLS.EndpointPolicies
module Sim = TLS.OutputSimulator
module Private = TLS.OutputPrivateSimulation
module F = TLS.OutputFunctionality
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Ho = SSProve.Hoare
module A = SSProve.Access
module X = SSProve.Context

#set-options "--z3rlimit 10"

let installed (n:name) (h:H.handle) (honest:bool) (target:H.handle) (s:K.state n) =
  target == h /\ (exists v. s.keys h == Some {K.value=v;honest=honest})

private let commit (#n:name) (pattern:Log.pattern) (mapping:Log.mapping)
  (h:Log.named_handle n) (honest:bool) (value:TLS.Secrets.secret) :
  Lemma (D.supported (K.commit pattern mapping h honest value (K.empty n)) (Ho.outcome (installed n h honest))) =
  let s = K.empty n in
  let row:Log.entry n = {source=h;target=h;honest=honest;value=value} in
  assert (Log.unq pattern mapping h honest value s.log == Log.Logged h (Log.put row s.log));
  K.install_same s h honest value (Log.put row s.log);
  assert ((K.install s h h honest value (Log.put row s.log)).keys h == Some {K.value=value;honest=honest});
  introduce exists v. (K.install s h h honest value (Log.put row s.log)).keys h == Some {K.value=v;honest=honest}
    with value and ()

let first (#n:name) (ideal:bool) (pattern:Log.pattern) (mapping:Log.mapping) (level:option nat)
  (h:Log.named_handle n) (honest:bool) (key:K.tagged) :
  Lemma (D.supported (K.set ideal pattern mapping level h honest key (K.empty n)) (Ho.outcome (installed n h honest))) =
  if not (K.acceptable h key) || (match level with | None -> false | Some l -> H.level h <> l) then () else
  if ideal && honest then (
    let values = TLS.Secrets.uniform (FStar.List.Tot.length key.value) in
    let k = fun v -> K.commit pattern mapping h honest v (K.empty n) in
    let post = Ho.outcome (installed n h honest) in
    K.set_fresh ideal pattern mapping level h honest key (K.empty n);
    FStar.Classical.forall_intro (commit pattern mapping h honest);
    D.supported_all values (fun v -> D.supported (k v) post);
    D.supported_bind values k post
  ) else commit pattern mapping h honest key.value

let saved (before:B.state) (n:name) (h:H.handle) (honest:bool) (target:H.handle) (after:B.state) : prop =
  installed n h honest target (after.stores n) /\ after.exponents == before.exponents /\
  (forall other. other <> n ==> after.stores other == before.stores other)

let save (pr:C.primitives) (policy:B.policy) (n:name) (level:option nat) (h:Log.named_handle n)
  (honest:bool) (key:K.tagged) (s:B.state{ s.stores n == K.empty n }) :
  Lemma (D.supported (B.step pr policy (B.Set n level h honest key) s) (Ho.outcome (saved s n h honest))) =
  let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
  first (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key;
  let each (z:E.result (H.handle & K.state n){Ho.outcome (installed n h honest) z}) :
    Lemma (Ho.outcome (saved s n h honest) (B.lift_store s n z)) =
    match z with | E.Win -> () | E.Normal (target,t) ->
      let one (other:name) : Lemma (other <> n ==> (B.replace s n t).stores other == s.stores other) =
        if other <> n then B.replace_frame s n other t h in
      FStar.Classical.forall_intro one in
  FStar.Classical.forall_intro each;
  D.supported_mono d (Ho.outcome (installed n h honest)) (fun z -> Ho.outcome (saved s n h honest) (B.lift_store s n z));
  D.supported_map d (B.lift_store s n) (Ho.outcome (saved s n h honest));
  B.set_step pr policy n level h honest key s
