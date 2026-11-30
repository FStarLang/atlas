module Atlas.KeySchedule.ActiveAppGrownExponents

// Core never erases a resident exponent: every base step keeps the
// exponent table or writes one more entry. This needs no provenance.
module DH = Atlas.KeySchedule.DH
module A = Atlas.KeySchedule.Plan
module B = TLS.Components
module Core = TLS.Core
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Hoare = SSProve.Hoare

let grown (origin s:B.state) = forall x. Some? (origin.exponents x) ==> Some? (s.exponents x)

private let component (p:TLS.Crypto.primitives) (origin:B.state) (q:B.request) (s:B.state{grown origin s}) :
  Lemma (D.supported (B.step p Core.real_policy q s)
    (Hoare.outcome #(B.response q) (fun _ next -> grown origin next))) =
  match q as req returns squash (D.supported (B.step p Core.real_policy req s)
    (Hoare.outcome #(B.response req) (fun _ next -> grown origin next))) with
  | B.Set n lev h honest key ->
    let d = TLS.Store.set (Core.real_policy.ideal n (TLS.Handles.level h)) (Core.real_policy.pattern n)
      (Core.real_policy.mapping n) lev h honest key (s.stores n) in
    let post = Hoare.outcome #TLS.Handles.handle (fun _ next -> grown origin next) in
    let one (z:E.result (TLS.Handles.handle & TLS.Store.state n)) : Lemma (post (B.lift_store s n z)) =
      match z with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro one; D.supported_all d (fun z -> post (B.lift_store s n z));
    D.supported_map d (B.lift_store s n) post; B.set_step p Core.real_policy n lev h honest key s
  | B.Get n h ->
    let d = TLS.Store.get h (s.stores n) in
    let k (v:TLS.Store.tagged & bool) : E.result ((TLS.Store.tagged & bool) & B.state) = E.Normal (v,s) in
    let post = Hoare.outcome #(TLS.Store.tagged & bool) (fun _ next -> grown origin next) in
    D.supported_all d (fun v -> post (k v)); D.supported_map d k post
  | B.Unique n h honest key ->
    (match TLS.Log.unq (Core.real_policy.pattern n) (Core.real_policy.mapping n) h honest key (s.stores n).log with
     | TLS.Log.Rejected | TLS.Log.Won | TLS.Log.Logged _ _ -> ())
  | B.Eval _ | B.QueryLog _ _ | B.ReadExponent _ | B.WriteExponent _ _ -> ()

let checked (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (dh:Core.dh) (origin:B.state)
  (q:Core.request) (s:B.state{grown origin s}) :
  Lemma (D.supported (A.checked_handler p parse dh q s)
    (Hoare.outcome #(Core.response q) (fun _ next -> grown origin next))) =
  let base (req:Core.request) (st:B.state{grown origin st}) :
    Lemma (D.supported (A.handler p dh req st) (Hoare.outcome #(Core.response req) (fun _ next -> grown origin next))) =
    let code = Core.implementation dh false 0 req in
    Hoare.invariant code (B.step p Core.real_policy) (grown origin) (component p origin) st;
    Hoare.sound code (B.step p Core.real_policy) (fun _ next -> grown origin next) st in
  Hoare.invariant (TLS.Check.front parse q) (A.handler p dh) (grown origin) base s;
  Hoare.sound (TLS.Check.front parse q) (A.handler p dh) (fun _ next -> grown origin next) s

let suffix (#a:Type0) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (s:B.state) (prog:O.code Core.request Core.response a) :
  Lemma (D.supported (E.run prog (A.checked_handler p parse dh) s)
    (Hoare.outcome #a (fun _ next -> grown s next))) =
  let step = A.checked_handler p parse dh in
  Hoare.invariant prog step (grown s) (checked p parse dh s) s;
  Hoare.sound prog step (fun _ next -> grown s next) s
