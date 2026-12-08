module Atlas.KeySchedule.ActiveSharedSlots

module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module Ent = Atlas.KeySchedule.Entropy
module A = Atlas.KeySchedule.Plan
module B = TLS.Components
module Core = TLS.Core
module H = TLS.Handles
module PA = TLS.PrimitiveAccess
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module Acc = SSProve.Access
module Hoare = SSProve.Hoare
module Native = TLS13.Crypto.Spec
open TLS.Components

let allowed (f:X.functions) (q:B.request) = match q with
  | B.WriteExponent x e -> (e = DH.encode (DH.decode e) && x = Slot.key f (DH.decode e)) || DH.width x <> 32
  | B.Unique _ _ _ _ -> false
  | _ -> true

private let rec sample_access (#q #a #b:Type0) (#r:q -> Type0) (d:D.dist a) (k:a -> O.code q r b) (ok:q -> bool) :
  Lemma (requires D.supported d (fun x -> Acc.uses (k x) ok))
    (ensures Acc.uses (O.bind (O.sample d) k) ok) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Weighted _ l r | D.Choice l r -> sample_access l k ok; sample_access r k ok

let accesses (f:X.functions) (q:Core.request) :
  Lemma (Acc.uses (Core.implementation (DH.completion f) false 0 q) (allowed f)) =
  let dh = DH.completion f in let ok = allowed f in
  match q with
  | Core.Generate g ->
    let k = TLS.MappingSimulation.generate_after dh g in
    assert (Core.generate dh g == O.bind #B.request #B.response #nat #nat
      (O.sample (dh.sample_exponent g)) (TLS.MappingSimulation.generate_after dh g)) by (FStar.Tactics.trefl ());
    if g = DH.group_id then (
      let one (v:Native.x25519_private) : Lemma (Acc.uses (k (DH.encode v)) ok) =
        DH.public_realizes f v; DH.roundtrip v in
      FStar.Classical.forall_intro one;
      D.supported_all (Ent.sample 32) (fun v -> Acc.uses (k (DH.encode v)) ok);
      D.supported_map (Ent.sample 32) DH.encode (fun e -> Acc.uses (k e) ok))
    else (
      // Any other group writes only at a share of that origin, never 32 wide.
      let other (e:nat) : Lemma (Acc.uses (k e) ok) =
        let share = dh.public_share g e in
        assert (dh.origin share == DH.origin f share);
        if DH.origin f share = g then assert (DH.width share <> 32) in
      FStar.Classical.forall_intro other;
      D.supported_all (dh.sample_exponent g) (fun e -> Acc.uses (k e) ok));
    sample_access (dh.sample_exponent g) k ok
  | Core.Combine x y -> PA.combine_access_generic ok dh x y
  | Core.Register _ _ _ _ | Core.GetOutput _ -> ()
  | Core.Extract n l r -> let h = H.Extract n l r in
    if H.valid h && H.level h <= 0 then (match H.algorithm h with
    | Some a -> PA.extract_body_access_generic ok false n a h l r | None -> ())
  | Core.Expand n parent resuming args ->
    (match Core.label n resuming with | None -> () | Some lab ->
      let h = H.Expand n lab parent args in if H.valid h && H.level h <= 0 then
      match H.algorithm h with | None -> () | Some a -> PA.expand_body_access_generic ok n a h parent lab args)

// Track both the provenance of every resident exponent and the continued
// presence (not the identity) of each exponent that was already installed.
let preserves (f:X.functions) (origin:B.state) (s:B.state) =
  Slot.populated f s /\ (forall x. Some? (origin.exponents x) ==> Some? (s.exponents x))

private let store_set (p:TLS.Crypto.primitives) (f:X.functions) (origin:B.state)
  (s:B.state{preserves f origin s}) n lev h honest key :
  Lemma (D.supported (B.step p Core.real_policy (B.Set n lev h honest key) s)
    (Hoare.outcome #H.handle (fun _ next -> preserves f origin next))) =
    let d = TLS.Store.set (Core.real_policy.ideal n (H.level h)) (Core.real_policy.pattern n)
      (Core.real_policy.mapping n) lev h honest key (s.stores n) in
    let post = Hoare.outcome #H.handle (fun _ next -> preserves f origin next) in
    let one (z:E.result (H.handle & TLS.Store.state n)) : Lemma (post (B.lift_store s n z)) =
      match z with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro one; D.supported_all d (fun z -> post (B.lift_store s n z));
    D.supported_map d (B.lift_store s n) post; B.set_step p Core.real_policy n lev h honest key s

private let component (p:TLS.Crypto.primitives) (f:X.functions) (origin:B.state)
  (q:B.request{allowed f q}) (s:B.state{preserves f origin s}) :
  Lemma (D.supported (B.step p Core.real_policy q s)
    (Hoare.outcome #(B.response q) (fun _ next -> preserves f origin next))) =
  match q as req returns squash (D.supported (B.step p Core.real_policy req s)
    (Hoare.outcome #(B.response req) (fun _ next -> preserves f origin next))) with
  | B.Set n lev h honest key -> store_set p f origin s n lev h honest key
  | B.Get n h ->
    let d = TLS.Store.get h (s.stores n) in
    let k (v:TLS.Store.tagged & bool) : E.result ((TLS.Store.tagged & bool) & B.state) = E.Normal (v,s) in
    let post = Hoare.outcome #(TLS.Store.tagged & bool) (fun _ next -> preserves f origin next) in
    D.supported_all d (fun v -> post (k v)); D.supported_map d k post
  | B.Eval _ | B.QueryLog _ _ | B.ReadExponent _ -> ()
  | B.WriteExponent x e ->
    if DH.width x <> 32 then (
      let next = {s with exponents=(fun other -> if other = x then Some e else s.exponents other)} in
      B.write_exponent_step p Core.real_policy x e s;
      introduce forall i. Some? (next.exponents i) /\ DH.width i = 32 ==> Slot.slot f next i with (
        if i <> x then assert (next.exponents i == s.exponents i)))
    else (
    let v = DH.decode e in let next = Slot.advance f s (Some v) in
    Slot.writes f p Core.real_policy s v;
    introduce forall i. Some? (next.exponents i) /\ DH.width i = 32 ==> Slot.slot f next i with (
      if i = x then introduce exists (w:Native.x25519_private). next.exponents i == Some (DH.encode w) /\ Slot.key f w == i
        with v and ());
    B.write_exponent_step p Core.real_policy x e s)

let checked (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions) (origin:B.state)
  (q:Core.request) (s:B.state{preserves f origin s}) :
  Lemma (D.supported (A.checked_handler p parse (DH.completion f) q s)
    (Hoare.outcome #(Core.response q) (fun _ next -> preserves f origin next))) =
  let base (req:Core.request) (st:B.state{preserves f origin st}) :
    Lemma (D.supported (A.handler p (DH.completion f) req st) (Hoare.outcome #(Core.response req) (fun _ next -> preserves f origin next))) =
    let code = Core.implementation (DH.completion f) false 0 req in accesses f req;
    Hoare.access_invariant code (allowed f) (B.step p Core.real_policy) (preserves f origin) (component p f origin) st;
    Hoare.sound code (B.step p Core.real_policy) (fun _ next -> preserves f origin next) st in
  Hoare.invariant (TLS.Check.front parse q) (A.handler p (DH.completion f)) (preserves f origin) base s;
  Hoare.sound (TLS.Check.front parse q) (A.handler p (DH.completion f)) (fun _ next -> preserves f origin next) s

let suffix (#a:Type0) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (s:B.state{Slot.populated f s}) (prog:O.code Core.request Core.response a) :
  Lemma (D.supported (E.run prog (A.checked_handler p parse (DH.completion f)) s)
    (Hoare.outcome #a (fun _ next -> preserves f s next))) =
  let step = A.checked_handler p parse (DH.completion f) in
  Hoare.invariant prog step (preserves f s) (checked p parse f s) s;
  Hoare.sound prog step (fun _ next -> preserves f s next) s

let generated_slot (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions) (s:B.state) :
  Lemma (D.supported (A.checked_handler p parse (DH.completion f) (Core.Generate DH.group_id) s)
    (Hoare.outcome (fun x next -> Slot.slot f next x /\ next.stores == s.stores))) =
  let dh = DH.completion f in let g = DH.group_id in let step = B.step p Core.real_policy in
  let k = TLS.MappingSimulation.generate_after dh g in let d = dh.sample_exponent g in
  [@@FStar.Attributes.inline_let_vc] let post x next = Slot.slot f next x /\ next.stores == s.stores in
  let pre e st = Hoare.wp (k e) step post st in
  let one (v:Native.x25519_private) : Lemma (pre (DH.encode v) s) =
    let x = Slot.key f v in let next = Slot.advance f s (Some v) in
    DH.public_realizes f v; Slot.writes f p Core.real_policy s v;
    introduce exists (w:Native.x25519_private). next.exponents x == Some (DH.encode w) /\ Slot.key f w == x
      with v and ();
    Hoare.wp_call (B.WriteExponent x (DH.encode v)) (fun _ -> O.Ret x) step post s in
  FStar.Classical.forall_intro one; D.supported_all (Ent.sample 32) (fun v -> pre (DH.encode v) s);
  D.supported_map (Ent.sample 32) DH.encode (fun e -> pre e s);
  Hoare.sample d step pre s; Hoare.bind (O.sample d) k step post s;
  assert (Core.generate dh g == O.bind #B.request #B.response #nat #nat
    (O.sample (dh.sample_exponent g)) (TLS.MappingSimulation.generate_after dh g)) by (FStar.Tactics.trefl ());
  Hoare.sound (Core.generate dh g) step post s;
  E.run_invoke (Core.Generate g) (A.handler p dh) s;
  assert (A.checked_handler p parse dh (Core.Generate g) s == E.run (Core.generate dh g) step s);
  assert (D.supported (A.checked_handler p parse dh (Core.Generate g) s) (Hoare.outcome post))

let generate (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (s:B.state{Slot.populated f s}) :
  Lemma (D.supported (A.checked_handler p parse (DH.completion f) (Core.Generate DH.group_id) s)
    (Hoare.outcome (fun x next -> Slot.slot f next x /\ preserves f s next /\ next.stores == s.stores))) =
  let dh = DH.completion f in let g = DH.group_id in
  [@@FStar.Attributes.inline_let_vc] let post x (next:B.state) = Slot.slot f next x /\ next.stores == s.stores in
  generated_slot p parse f s;
  checked p parse f s (Core.Generate g) s;
  Hoare.join (A.checked_handler p parse dh (Core.Generate g) s) post (fun _ next -> preserves f s next)
    (fun x next -> Slot.slot f next x /\ preserves f s next /\ next.stores == s.stores)

let report (#a:Type0) (k:nat -> O.code Core.request Core.response a) (x:nat) =
  O.bind (k x) (fun v -> O.Ret (x,v))
let holds (#a:Type0) (f:X.functions) (xv:nat & a) (s:B.state) = Slot.slot f s (fst xv)
let retained (#a:Type0) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (s:B.state{Slot.populated f s}) (k:nat -> O.code Core.request Core.response a) :
  Lemma (let prog = O.Call (Core.Generate DH.group_id) (report k) in
    D.supported (E.run prog (A.checked_handler p parse (DH.completion f)) s)
      (Hoare.outcome (holds f))) =
  let step = A.checked_handler p parse (DH.completion f) in
  let law (x:nat) (st:B.state{Slot.slot f st x /\ preserves f s st}) :
    Lemma (Hoare.wp (report k x) step (holds f) st) =
    eliminate exists (w:Native.x25519_private). st.exponents x == Some (DH.encode w) /\ Slot.key f w == x
      with DH.roundtrip (f.public w);
    assert (DH.width x = 32);
    Hoare.invariant (k x) step (preserves f st) (checked p parse f st) st;
    Hoare.consequence (k x) step (fun _ next -> preserves f st next)
      (fun v next -> Hoare.wp (O.Ret (x,v)) step (holds f) next) st;
    Hoare.bind (k x) (fun v -> O.Ret (x,v)) step (holds f) st in
  generate p parse f s;
  D.supported_mono (step (Core.Generate DH.group_id) s)
    (Hoare.outcome (fun x next -> Slot.slot f next x /\ preserves f s next /\ next.stores == s.stores))
    (Hoare.outcome (fun x next -> Slot.slot f next x /\ preserves f s next));
  Hoare.call_rule (Core.Generate DH.group_id) (report k) step (fun x next -> Slot.slot f next x /\ preserves f s next)
    (holds f) law s;
  Hoare.sound (O.Call (Core.Generate DH.group_id) (report k)) step (holds f) s
