module Atlas.KeySchedule.ActiveSharedSchedule

module A = Atlas.KeySchedule.Plan
module Der = Atlas.KeySchedule.DerivationExecution
module Names = Atlas.KeySchedule.Constants
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module Core = TLS.Core
module C = TLS.Crypto
module Check = TLS.Check
module P = TLS.Provenance
module M = TLS.MappingEvaluation
module DS = TLS.MappingDerivedStore
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module L = FStar.List.Tot
module CP = TLS.CoreProvenance
module Direct = TLS.DirectLogs
module Inv = TLS.StateInvariant
module Hoare = SSProve.Hoare
module Ext = TLS.StateExtension

let key (s:B.state) (h:H.raw) = (s.stores (H.name_of h)).keys h
let target (s:B.state) (h:H.raw) = Log.query h (s.stores (H.name_of h)).log
let covers (small shared:B.state) =
  forall h. Some? (key small h) ==> key shared h == key small h
let compatible (s:B.state) (e:A.entry) =
  let h = A.handle e in target s h == None \/ (target s h == Some h /\ key s h == Some e.key)
let request (op:A.legal_operation) : Core.request = match op with
  | A.ExtractNode n l r -> Core.Extract n l r
  | A.ExpandNode n parent args -> Core.Expand n parent false args

let advance (p:C.primitives) (s:B.state) (e:A.entry) =
  let h = A.handle e in match target s h with
  | None -> A.advance p s e
  | Some _ -> let next = M.after p s h in B.replace next (H.name_of h) (next.stores (H.name_of h))

let expected (p:C.primitives) (small shared:B.state{covers small shared}) (e:A.entry) :
  Lemma (requires P.expected p small (A.handle e) == Some e.key)
    (ensures P.expected p shared (A.handle e) == Some e.key) =
  match e.operation with
  | A.ExtractNode _ l r ->
    (match key small l,key small r with | Some _,Some _ | None,_ | _,None -> ())
  | A.ExpandNode _ parent _ -> (match key small parent with | Some _ | None -> ())

let one (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (s:B.state) (e:A.entry) :
  Lemma (requires compatible s e /\ A.authorized parse e.operation /\ P.expected p s (A.handle e) == Some e.key)
    (ensures (let h = A.handle e in let q = request e.operation in
      A.checked_handler p parse dh q s == D.Return (E.Normal (h,advance p s e)))) =
  let h = A.handle e in let q = request e.operation in let next = M.after p s h in
  (match target s h with
   | None -> Der.fresh_result p s h e.key
   | Some _ -> M.frame p s h; P.expected_acceptable p s h e.key; DS.cached_set p Core.real_policy h e.key next h);
  (match e.operation with
   | A.ExtractNode n l r -> M.extract_body p Core.real_policy n TLS.Types.SHA256 l r h s
   | A.ExpandNode n parent args -> Names.labels n;
     M.expand_body p Core.real_policy n TLS.Types.SHA256 parent (Atlas.KeySchedule.Encoding.from_bytes (Names.label n)) args h s);
  assert (Check.front parse q == O.invoke q);
  E.run_invoke q (A.handler p dh) s

let installed (p:C.primitives) (s:B.state) (e:A.entry{compatible s e}) :
  Lemma (let h = A.handle e in let next = advance p s e in key next h == Some e.key /\ target next h == Some h) =
  let h = A.handle e in match target s h with
  | None -> Der.installed_row p s h e.key
  | Some _ -> M.frame p s h

let frame (p:C.primitives) (s:B.state) (e:A.entry) (other:H.raw{other <> A.handle e}) :
  Lemma (let next = advance p s e in key next other == key s other /\ target next other == target s other) =
  let h = A.handle e in let n = H.name_of h in let next = M.after p s h in
  M.frame p s h;
  match target s h with | Some _ -> ()
  | None ->
    if H.name_of other <> n then Der.installed_frame p s h e.key (H.name_of other)
    else (let row:Log.entry n = {source=h;target=h;honest=e.key.honest;value=e.key.value} in
      Log.lookup_put_other row other (next.stores n).log;
      K.install_same (next.stores n) h e.key.honest e.key.value (Log.put row (next.stores n).log))

let rec finish (p:C.primitives) (s:B.state) (es:list A.entry) : Tot B.state (decreases es) =
  match es with | [] -> s | e::tl -> finish p (advance p s e) tl

let valid (p:C.primitives) (s:B.state) = CP.invariant p 0 s /\ Direct.invariant Core.real_policy s

private let both (#t:Type0) (d:D.dist t) (f g k:t -> prop) :
  Lemma (requires D.supported d f /\ D.supported d g /\ (forall x. f x /\ g x ==> k x))
    (ensures D.supported d k) =
  D.supported_conj d f g; D.supported_mono d (fun x -> f x /\ g x) k

private let step (p:C.primitives) (dh:Core.dh) (q:Core.request) (s:B.state{valid p s}) :
  Lemma (D.supported (A.handler p dh q s) (Hoare.outcome #(Core.response q) (fun _ next -> valid p next))) =
  CP.step p Core.real_policy dh 0 q s; Direct.core p Core.real_policy dh false 0 q s;
  let d = E.run (Core.implementation dh false 0 q) (B.step p Core.real_policy) s in
  both d (Hoare.outcome #(Core.response q) (fun _ next -> CP.invariant p 0 next))
    (Hoare.outcome #(Core.response q) (fun _ next -> Direct.invariant Core.real_policy next))
    (Hoare.outcome #(Core.response q) (fun _ next -> valid p next))

let checked (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (q:Core.request) (s:B.state{valid p s}) :
  Lemma (D.supported (A.checked_handler p parse dh q s) (Hoare.outcome #(Core.response q) (fun _ next -> valid p next))) =
  Hoare.invariant (Check.front parse q) (A.handler p dh) (valid p) (step p dh) s;
  Hoare.sound (Check.front parse q) (A.handler p dh) (fun _ next -> valid p next) s

let reachable (#t:Type0) (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (prog:O.code Core.request Core.response t) :
  Lemma (D.supported (E.run prog (A.checked_handler p parse dh) B.initial) (Hoare.outcome #t (fun _ next -> valid p next))) =
  Inv.initial 0; P.initial p; Direct.initial Core.real_policy;
  Hoare.invariant prog (A.checked_handler p parse dh) (valid p) (checked p parse dh) B.initial;
  Hoare.sound prog (A.checked_handler p parse dh) (fun _ next -> valid p next) B.initial

let suffix (#t:Type0) (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (start:B.state{Inv.invariant 0 start})
  (prog:O.code Core.request Core.response t) :
  Lemma (D.supported (E.run prog (A.checked_handler p parse dh) start)
    (Hoare.outcome #t (fun _ next -> Ext.extends start next))) =
  let property next = Inv.invariant 0 next /\ Ext.extends start next in
  let base (q:Core.request) (s:B.state{property s}) :
    Lemma (D.supported (A.handler p dh q s) (Hoare.outcome #(Core.response q) (fun _ next -> property next))) =
    Ext.core p Core.real_policy dh false 0 q s;
    let prior = Hoare.outcome #(Core.response q) (fun _ next -> Inv.invariant 0 next /\ Ext.extends s next) in
    let post = Hoare.outcome #(Core.response q) (fun _ next -> property next) in
    let one (z:E.result (Core.response q & B.state)) : Lemma (prior z ==> post z) =
      match z with | E.Win -> () | E.Normal (_,next) -> if prior z then Ext.transitive start s next in
    FStar.Classical.forall_intro one; D.supported_mono (A.handler p dh q s) prior post in
  let front (q:Core.request) (s:B.state{property s}) :
    Lemma (D.supported (A.checked_handler p parse dh q s) (Hoare.outcome #(Core.response q) (fun _ next -> property next))) =
    Hoare.invariant (Check.front parse q) (A.handler p dh) property base s;
    Hoare.sound (Check.front parse q) (A.handler p dh) (fun _ next -> property next) s in
  Ext.reflexive start; Hoare.invariant prog (A.checked_handler p parse dh) property front start;
  Hoare.sound prog (A.checked_handler p parse dh) (fun _ next -> property next) start;
  D.supported_mono (E.run prog (A.checked_handler p parse dh) start) (Hoare.outcome #t (fun _ next -> property next))
    (Hoare.outcome #t (fun _ next -> Ext.extends start next))

let reuse (p:C.primitives) (s:B.state{valid p s}) (e:A.entry) :
  Lemma (requires P.expected p s (A.handle e) == Some e.key) (ensures compatible s e) =
  let h = A.handle e in let n = H.name_of h in
  match target s h with | None -> () | Some dst ->
    (match e.operation with | A.ExtractNode _ _ _ | A.ExpandNode _ _ _ -> ());
    Inv.store 0 s n; TLS.StoreMetadata.bounds 0 (s.stores n);
    Direct.query (s.stores n).log h dst; P.query p s n h dst

private let cons (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (s next:B.state) (e:A.entry) (tl:list A.entry) :
  Lemma (requires A.checked_handler p parse dh (request e.operation) s == D.Return (E.Normal (A.handle e,next)))
    (ensures E.run (A.program (A.operations (e::tl))) (A.checked_handler p parse dh) s ==
      E.run (A.program (A.operations tl)) (A.checked_handler p parse dh) next) =
  match e.operation with
  | A.ExtractNode n l r -> E.call_normal (Core.Extract n l r) (fun _ -> A.program (A.operations tl))
    (A.checked_handler p parse dh) s next (A.handle e)
  | A.ExpandNode n parent args -> E.call_normal (Core.Expand n parent false args) (fun _ -> A.program (A.operations tl))
    (A.checked_handler p parse dh) s next (A.handle e)

let rec execute (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (small shared:B.state) (es:list A.entry) :
  Lemma (requires covers small shared /\ A.ready p small es /\ valid p shared /\
    (forall (e:A.entry). L.mem e es ==> A.authorized parse e.operation))
    (ensures E.run (A.program (A.operations es)) (A.checked_handler p parse dh) shared ==
      D.Return (E.Normal ((),finish p shared es)) /\ covers (A.finish p small es) (finish p shared es) /\
      valid p (finish p shared es))
    (decreases es) =
  match es with | [] -> () | e::tl ->
    let h = A.handle e in let next = advance p shared e in let refnext = A.advance p small e in
    expected p small shared e; reuse p shared e; one p parse dh shared e; installed p shared e;
    checked p parse dh (request e.operation) shared;
    let preserve (other:H.raw) : Lemma (Some? (key refnext other) ==> key next other == key refnext other) =
      if other = h then Der.installed_row p small h e.key
      else (frame p small e other; frame p shared e other) in
    FStar.Classical.forall_intro preserve;
    cons p parse dh shared next e tl;
    execute p parse dh refnext next tl

let rec retains (p:C.primitives) (s:B.state) (es:list A.entry) (other:H.raw{Some? (target s other)}) :
  Lemma (let out = finish p s es in key out other == key s other /\ target out other == target s other) (decreases es) =
  match es with | [] -> () | e::tl ->
    let h = A.handle e in
    if other <> h then frame p s e other else M.frame p s h;
    retains p (advance p s e) tl other

module Sch = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations

module Link = Atlas.KeySchedule.CoreLink

// Used only to obtain the nine expected values. The checked program below
// runs on the original shared state, never on this cleared reference state.
private let reference (s:B.state) : B.state =
  {s with stores=(fun n -> if Sch.schedule_name n then K.empty n else s.stores n)}

private let rooted (s:B.state) (x y:nat) (shared:SSProve.Word.word 256) :
  Lemma (requires Link.roots s (H.dh_handle x y) {K.value=shared;honest=true})
    (ensures Sch.initial (reference s) x y shared) =
  assert (H.name_of (H.dh_handle x y) == TLS.Types.DH);
  assert ((reference s).stores TLS.Types.DH == s.stores TLS.Types.DH /\
    (reference s).stores TLS.Types.PSK == s.stores TLS.Types.PSK /\
    (reference s).stores TLS.Types.ZERO_IKM == s.stores TLS.Types.ZERO_IKM /\
    (reference s).stores TLS.Types.ZERO_SALT == s.stores TLS.Types.ZERO_SALT);
  introduce forall n. Sch.schedule_name n ==> (reference s).stores n == K.empty n with ()

let materialized (p:C.primitives) (parse:Check.transcript) (dh:Core.dh) (s:B.state)
  (x y:nat) (shared:SSProve.Word.word 256) (hello fin:TLS.Types.bytes)
  (r:Sch.nodes{Sch.layout x y hello fin r}) :
  Lemma (requires Link.roots s (H.dh_handle x y) {K.value=shared;honest=true} /\ Sch.compatible parse x y hello fin /\
    valid p s)
    (ensures (let m = Mat.no_psk p shared hello fin in let out = finish p s (Sch.witnesses r m) in
      E.run (A.program (Sch.commands r)) (A.checked_handler p parse dh) s == D.Return (E.Normal ((),out)) /\
      key out (A.address r.client_application) == Some {K.value=m.client_application;honest=true} /\
      key out (A.address r.server_application) == Some {K.value=m.server_application;honest=true} /\ valid p out)) =
  let ref = reference s in let m = Mat.no_psk p shared hello fin in let es = Sch.witnesses r m in
  introduce forall h. Some? (key ref h) ==> key s h == key ref h with (
    if Sch.schedule_name (H.name_of h) then assert (key ref h == None));
  rooted s x y shared;
  Sch.materialized p ref x y shared hello fin r; Sch.commands_match r m;
  Sch.authorized parse x y hello fin r;
  introduce forall (e:A.entry). L.mem e es ==> A.authorized parse e.operation with (
    if L.mem e es then A.operation_member e es);
  execute p parse dh ref s es
