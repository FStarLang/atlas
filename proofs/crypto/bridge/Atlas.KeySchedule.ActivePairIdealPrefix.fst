module Atlas.KeySchedule.ActivePairIdealPrefix

open FStar.Real
module R = Atlas.KeySchedule.ActivePairIdealReads
module A = Atlas.KeySchedule.ActiveAppInstall
module Cut = Atlas.KeySchedule.ActiveFirstIssuance
module Slots = Atlas.KeySchedule.ActiveOutputSlots
module I = Atlas.KeySchedule.ActiveFinishedInstall
module F = TLS.OutputFunctionality
module H = TLS.Handles
module L = TLS.Log
module Secret = TLS.Secrets
module C = TLS13.Crypto.Spec
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution

let issue (c:R.client) (k:unit -> R.program) : R.program = O.Call (F.Fresh c) k

let ready (c:R.client) (h:I.handle) (s:F.state) =
  Cut.absent h s /\ (exists v slots. A.stored c v s /\ Slots.agrees s slots)

let vacant (c:R.client) (s:F.state) = L.query c (s (H.name_of c)).log == None

let established (c:R.client) (h:I.handle) (s:F.state{Cut.absent h s /\ vacant c s})
  (slots:Slots.slots{Slots.agrees s slots}) :
  Lemma (D.supported (F.step (F.Fresh c) s) (SSProve.Hoare.outcome #unit (fun _ next -> ready c h next))) =
  let ok = SSProve.Hoare.outcome #unit (fun _ next -> ready c h next) in
  let branch (v:Secret.secret) : D.dist (E.result (unit & F.state)) =
    match L.collision_action L.F 0 true v (s (H.name_of c)).log.entries with
    | L.Allow -> D.Return (E.Normal ((),A.install c s v)) | L.Abort -> D.Abort | L.Win -> D.Return E.Win in
  let one (v:Secret.secret) : Lemma (D.supported (branch v) ok) =
    match L.collision_action L.F 0 true v (s TLS.Types.CHT).log.entries with
    | L.Allow ->
      A.installed c s v; Slots.inserted s slots c true v;
      let next = A.install c s v in
      assert (Cut.absent h next);
      introduce exists key t. A.stored c key next /\ Slots.agrees next t with v (Slots.put slots c true v) and ()
    | L.Win | L.Abort -> () in
  FStar.Classical.forall_intro one;
  let draws = Secret.uniform (Secret.width TLS.Types.SHA256) in
  D.supported_all draws (fun v -> D.supported (branch v) ok); D.supported_bind draws branch ok;
  A.fresh c s;
  assert (F.step (F.Fresh c) s == D.bind draws branch)

type test = f:(E.result (bool & F.state) -> bool){not (f E.Win)}
let bit : test = fun v -> match v with | E.Normal vs -> fst vs | E.Win -> false

let rec bound (event:test) (d:D.dist (E.result (unit & F.state))) (k:unit -> R.program)
  (good:F.state -> prop) (eps:real{0.0R <=. eps}) :
  Lemma (requires D.supported d (SSProve.Hoare.outcome #unit (fun _ s -> good s)) /\
    (forall s. good s ==> D.probability (E.run (k ()) F.step s) event <=. eps))
    (ensures D.probability (E.bind d (R.cont k)) event <=. eps) (decreases d) =
  match d with | D.Weighted _ l r | D.Choice l r -> bound event l k good eps; bound event r k good eps
  | D.Return (E.Normal ((),s)) -> eliminate forall s. good s ==> D.probability (E.run (k ()) F.step s) event <=. eps with s
  | D.Return E.Win | D.Abort -> ()

let first (event:test) (c:R.client) (h:I.handle) (store:F.state{Cut.absent h store /\ vacant c store})
  (slots:Slots.slots{Slots.agrees store slots}) (k:unit -> R.program) (eps:real{0.0R <=. eps}) :
  Lemma (requires forall s. ready c h s ==> D.probability (E.run (k ()) F.step s) event <=. eps)
    (ensures D.probability (E.run (issue c k) F.step store) event <=. eps) =
  established c h store slots;
  bound event (F.step (F.Fresh c) store) k (ready c h) eps;
  assert (E.run (issue c k) F.step store == E.bind (F.step (F.Fresh c) store) (R.cont k)) by (FStar.Tactics.trefl ())

let witnessed (event:test) (c:R.client) (h:I.handle) (store:F.state{Cut.absent h store /\ vacant c store})
  (slots:Slots.slots{Slots.agrees store slots}) (k:unit -> R.program) (eps:real{0.0R <=. eps})
  (sub:(s:F.state{Cut.absent h s} -> v:Secret.secret{A.stored c v s} -> t:Slots.slots{Slots.agrees s t} ->
    Lemma (D.probability (E.run (k ()) F.step s) event <=. eps))) :
  Lemma (D.probability (E.run (issue c k) F.step store) event <=. eps) =
  let one (s:F.state) : Lemma (ready c h s ==> D.probability (E.run (k ()) F.step s) event <=. eps) =
    if ready c h s then eliminate exists v t. A.stored c v s /\ Slots.agrees s t with (sub s v t) in
  FStar.Classical.forall_intro one; first event c h store slots k eps
