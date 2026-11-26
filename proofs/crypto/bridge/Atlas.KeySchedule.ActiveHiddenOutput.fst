module Atlas.KeySchedule.ActiveHiddenOutput

open FStar.Real
module S = Atlas.KeySchedule.ActiveOutputSlots
module I = Atlas.KeySchedule.ActiveFinishedInstall
module H = TLS.Handles
module F = TLS.OutputFunctionality
module K = TLS.Store
module E = SSProve.Stopped
module D = SSProve.Distribution

let permitted (h:I.handle) (q:F.request) = match q with | F.Read t -> t <> h | _ -> true
type request (h:I.handle) = q:F.request{permitted h q}

// The simulator remembers only that the protected slot was honestly issued.
// Its value is neither stored nor used to simulate a different handle.
let step (h:I.handle) (q:request h) (s:S.slots) : D.dist (E.result (F.response q & S.slots)) =
  match q as q' returns D.dist (E.result (F.response q' & S.slots)) with
  | F.Fresh t -> if t = h then D.Return (E.Normal ((),s)) else S.step q s
  | F.Chosen t v -> if t <> h then S.step q s
    else if K.acceptable t {K.algorithm=H.algorithm t;value=v} then D.Return (E.Normal ((),s)) else D.Abort
  | F.Read _ -> S.step q s

let related (h:I.handle) (s t:S.slots) =
  Some? (s h) /\ (forall (a:H.output_handle). a <> h ==> s a == t a)

let insert (h:I.handle) (s:S.slots) (t:S.slots{related h s t}) (target:H.output_handle{target <> h})
  (hon:bool) (v:TLS.Secrets.secret) : Lemma (related h (S.put s target hon v) (S.put t target hon v)) = ()

let compare (#a:Type0) (h:I.handle) (f g:S.test a S.slots) =
  f E.Win == g E.Win /\ (forall v s t. related h s t ==> f (E.Normal (v,s)) == g (E.Normal (v,t)))

private let add (h:I.handle) (s:S.slots) (t:S.slots{related h s t}) (target:H.output_handle{target <> h})
  (hon:bool) (v:TLS.Secrets.secret) (f:S.test unit S.slots) (g:S.test unit S.slots{compare h f g})
  : Lemma (D.expect (S.add target hon v s) f == D.expect (S.add target hon v t) g) =
  if not (K.acceptable target {K.algorithm=H.algorithm target;value=v}) || Some? (s target) then ()
  else if hon then (
    let draws = TLS.Secrets.uniform (FStar.List.Tot.length v) in
    let a (k:TLS.Secrets.secret) : E.result (unit & S.slots) = E.Normal ((),S.put s target true k) in
    let b (k:TLS.Secrets.secret) : E.result (unit & S.slots) = E.Normal ((),S.put t target true k) in
    assert (S.add target hon v s == D.map (fun k -> E.Normal ((),S.put s target true k)) draws);
    assert (S.add target hon v t == D.map (fun k -> E.Normal ((),S.put t target true k)) draws);
    let one k : Lemma (f (a k) == g (b k)) = insert h s t target true k in
    FStar.Classical.forall_intro one;
    D.expect_map_as draws (fun k -> E.Normal ((),S.put s target true k)) f (fun k -> g (b k));
    D.expect_map_as draws (fun k -> E.Normal ((),S.put t target true k)) g (fun k -> g (b k)))
  else insert h s t target false v

let single (h:I.handle) (q:request h) (s:S.slots) (t:S.slots{related h s t})
  (f:S.test (F.response q) S.slots) (g:S.test (F.response q) S.slots{compare h f g})
  : Lemma (D.expect (S.step q s) f == D.expect (step h q t) g) =
  match q with
  | F.Fresh target -> (match H.algorithm target with | None -> () | Some a ->
    if target = h then () else add h s t target true (TLS.Secrets.zeros (TLS.Secrets.width a)) f g)
  | F.Chosen target v -> if target <> h then add h s t target false v f g
    else if K.acceptable target {K.algorithm=H.algorithm target;value=v} then ()
  | F.Read target -> (match s target with | None | Some _ -> ())
