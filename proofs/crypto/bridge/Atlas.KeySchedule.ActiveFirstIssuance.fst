module Atlas.KeySchedule.ActiveFirstIssuance

module I = Atlas.KeySchedule.ActiveFinishedInstall
module F = TLS.OutputFunctionality
module H = TLS.Handles
module K = TLS.Store
module L = TLS.Log
module S = TLS.Secrets
module E = SSProve.Stopped
module D = SSProve.Distribution
module O = SSProve.Oracle
module HR = SSProve.Hoare

let absent (h:I.handle) (s:F.state) = L.query h (s TLS.Types.SHT).log == None
let touches (h:I.handle) (q:F.request) =
  match q with | F.Fresh t | F.Chosen t _ -> t = h | F.Read _ -> false
type prior (h:I.handle) = q:F.request{not (touches h q)}
type program (a:Type0) = O.code F.request F.response a

noeq type cut (a:Type0) =
  | Done : a -> cut a
  | Honest : (unit -> program a) -> cut a
  | Supplied : S.secret -> (unit -> program a) -> cut a

// Stop before the first issuance, not before a read or the first successful
// use. A chosen issuance is a distinct exit; it cannot be counted as fresh.
let rec prefix (#a:Type0) (h:I.handle) (p:program a)
  : Tot (O.code (prior h) (fun q -> F.response q) (cut a)) (decreases p) =
  match p with
  | O.Ret v -> O.Ret (Done v)
  | O.Fail -> O.Fail
  | O.Choose w l r -> O.Choose w (prefix h l) (prefix h r)
  | O.Flip l r -> O.Flip (prefix h l) (prefix h r)
  | O.Call q k ->
    if not (touches h q) then O.Call q (fun v -> prefix h (k v))
    else (match q with | F.Fresh _ -> O.Ret (Honest k)
      | F.Chosen _ key -> O.Ret (Supplied key k))

private let commit (h:I.handle) (t:L.named_handle TLS.Types.SHT{t <> h}) (hon:bool) (v:S.secret)
  (s:K.state TLS.Types.SHT{L.query h s.log == None})
  : Lemma (D.supported (K.commit L.F L.NoMap t hon v s)
    (HR.outcome #H.handle (fun _ (s':K.state TLS.Types.SHT) -> L.query h s'.log == None))) =
  L.unq_entry_update L.F L.NoMap t hon v s.log;
  match L.unq L.F L.NoMap t hon v s.log with | L.Rejected | L.Won -> ()
  | L.Logged dest _ -> L.lookup_put_other {L.source=t;target=dest;honest=hon;value=v} h s.log

private let issue_at (h:I.handle) (s:F.state{absent h s}) (n:TLS.Dependencies.output_name)
  (t:H.output_handle{H.name_of t == n /\ t <> h}) (hon:bool) (v:S.secret)
  : Lemma (D.supported (D.map (F.finish s n) (K.set true L.F L.NoMap (Some (H.level t)) t hon
    {K.algorithm=H.algorithm t;value=v} (s n))) (HR.outcome #unit (fun _ next -> absent h next))) =
  let slot = s n in let tag = {K.algorithm=H.algorithm t;value=v} in
  let d = K.set true L.F L.NoMap (Some (H.level t)) t hon tag slot in
  let post = HR.outcome #unit (fun _ next -> absent h next) in
  let keep x = post (F.finish s n x) in
  if n <> TLS.Types.SHT then (
    let one (x:E.result (H.handle & K.state n)) : Lemma (keep x) = match x with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro one; D.supported_all d keep)
  else if not (K.acceptable t tag) then assert (d == D.Abort)
  else (match L.query t slot.log with
   | Some dest -> K.repeat_set true L.F L.NoMap (Some (H.level t)) t hon tag slot dest
   | None ->
     let ok = HR.outcome #H.handle (fun _ (next:K.state n) -> L.query h next.log == None) in
     let add k = K.commit L.F L.NoMap t hon k slot in
     if hon then (
       K.set_fresh true L.F L.NoMap (Some (H.level t)) t hon tag slot;
       let law k : Lemma (D.supported (add k) ok) = commit h t hon k slot in
       FStar.Classical.forall_intro law;
       let draws = S.uniform (FStar.List.Tot.length v) in
       D.supported_all draws (fun k -> D.supported (add k) ok); D.supported_bind draws add ok)
     else commit h t hon v slot;
     assert (D.supported d ok);
     let lift (x:E.result (H.handle & K.state n){ok x}) : Lemma (keep x) = match x with | E.Win | E.Normal _ -> () in
     FStar.Classical.forall_intro lift; D.supported_mono d ok keep);
  assert (D.supported d keep);
  D.supported_map d (F.finish s n) post

let step (h:I.handle) (q:prior h) (s:F.state{absent h s})
  : Lemma (D.supported (F.step q s) (HR.outcome #(F.response q) (fun _ next -> absent h next))) =
  match q as q' returns squash (D.supported (F.step q' s) (HR.outcome #(F.response q') (fun _ next -> absent h next))) with
  | F.Fresh t -> (match H.algorithm t with | None -> () | Some a -> issue_at h s (H.name_of t) t true (S.zeros (S.width a)))
  | F.Chosen t v -> issue_at h s (H.name_of t) t false v
  | F.Read t ->
    let d = K.get t (s (H.name_of t)) in
    let wrap (x:K.tagged & bool) : E.result ((K.tagged & bool) & F.state) = E.Normal (x,s) in
    let post = HR.outcome #(K.tagged & bool) (fun _ next -> absent h next) in
    D.supported_all d (fun x -> post (wrap x)); D.supported_map d wrap post

let fresh_at_cut (#a:Type0) (h:I.handle) (p:program a) (s:F.state{absent h s})
  : Lemma (D.supported (E.run (prefix h p) F.step s) (HR.outcome #(cut a) (fun _ next -> absent h next))) =
  HR.invariant (prefix h p) F.step (absent h) (fun q s -> step h q s) s;
  HR.sound (prefix h p) F.step (fun _ next -> absent h next) s

let resume (#a:Type0) (h:I.handle) (c:cut a) : program a =
  match c with
  | Done v -> O.Ret v
  | Honest k -> O.Call (F.Fresh h) k
  | Supplied v k -> O.Call (F.Chosen h v) k

let suffix (#a:Type0) (h:I.handle) (cs:cut a & F.state) =
  E.run (resume h (fst cs)) F.step (snd cs)

private let call (#a #q #s:Type0) (#r:q -> Type0) (x:q) (k:r x -> O.code q r a) (f:E.handler q r s) (st:s)
  : Lemma (E.run (O.Call x k) f st == E.bind (f x st) (fun vs -> E.run (k (fst vs)) f (snd vs))) =
  assert (E.run (O.Call x k) f st == E.bind (f x st) (fun vs -> E.run (k (fst vs)) f (snd vs))) by (FStar.Tactics.trefl ())

let rec exact (#a:Type0) (h:I.handle) (p:program a) (s:F.state)
  : Lemma (E.run p F.step s == E.bind (E.run (prefix h p) F.step s) (suffix h)) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> exact h l s; exact h r s
  | O.Call q k ->
    let earlier (q:prior h) (k:F.response q -> program a) (recurs:(v:F.response q -> st:F.state ->
      Lemma (E.run (k v) F.step st == E.bind (E.run (prefix h (k v)) F.step st) (suffix h))))
      : Lemma (E.bind (F.step q s) (fun vs -> E.run (k (fst vs)) F.step (snd vs)) ==
        E.bind (E.bind (F.step q s) (fun vs -> E.run (prefix h (k (fst vs))) F.step (snd vs))) (suffix h)) =
      let pre (vs:F.response q & F.state) = E.run (prefix h (k (fst vs))) F.step (snd vs) in
      let orig (vs:F.response q & F.state) = E.run (k (fst vs)) F.step (snd vs) in
      let post = E.finish (suffix #a h) in
      D.bind_assoc (F.step q s) (E.finish pre) post;
      let one (v:E.result (F.response q & F.state)) : Lemma
        (E.finish orig v == D.bind (E.finish pre v) post) =
        match v with | E.Win -> () | E.Normal (v,st) -> recurs v st in
      FStar.Classical.forall_intro one;
      D.bind_ext (F.step q s) (E.finish orig) (fun x -> D.bind (E.finish pre x) post) in
    call q k F.step s;
    if not (touches h q) then (
      assert (prefix h (O.Call q k) == (if not (touches h q) then
        O.Call #(prior h) q (fun v -> prefix h (k v))
        else match q with | F.Fresh _ -> O.Ret (Honest k)
          | F.Chosen _ key -> O.Ret (Supplied key k))) by (FStar.Tactics.trefl ());
      assert (prefix h p == O.Call #(prior h) q (fun v -> prefix h (k v)));
      call q (fun v -> prefix h (k v)) F.step s;
      earlier q k (fun v st -> exact h (k v) st))
    else match q with
    | F.Fresh _ ->
      assert (prefix h p == O.Ret (Honest k));
      assert (E.run (prefix h p) F.step s == D.Return (E.Normal (Honest k,s)));
      assert (resume h (Honest k) == O.Call q k)
    | F.Chosen _ key ->
      assert (prefix h p == O.Ret (Supplied key k));
      assert (E.run (prefix h p) F.step s == D.Return (E.Normal (Supplied key k,s)));
      assert (resume h (Supplied key k) == O.Call q k)
    | F.Read _ -> ()
