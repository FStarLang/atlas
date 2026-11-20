module Atlas.KeySchedule.ActiveAppInstall

open TLS.Types
module G = Atlas.KeySchedule.ActiveAgreement
module DH = Atlas.KeySchedule.DH
module Bytes = Atlas.KeySchedule.Encoding
module Plan = Atlas.KeySchedule.Plan
module Schedule = Atlas.KeySchedule.NoPSKExecution
module F = TLS.OutputFunctionality
module H = TLS.Handles
module Log = TLS.Log
module K = TLS.Store
module S = TLS.Secrets
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Hoare = SSProve.Hoare

type direction = | ClientWrite | ServerWrite
type app_handle = h:H.output_handle{(H.name_of h == CAT \/ H.name_of h == SAT) /\
  H.level h == 0 /\ H.algorithm h == Some SHA256}

let address (d:direction) (l:G.local) (fin:TLS13.Wire.Generated.Finished.finished)
  : GTot (h:app_handle{H.name_of h == (if d = ClientWrite then CAT else SAT)}) =
  let r = Schedule.make_nodes (DH.encode l.messages.client_public) (DH.encode l.messages.server_public)
    (Bytes.from_bytes (G.hellos l.messages)) (Bytes.from_bytes (G.finished l.messages fin)) in
  if d = ClientWrite then Plan.address r.client_application else Plan.address r.server_application

let partners (point:Atlas.KeySchedule.ActiveHandshake.point) (c s:G.local)
  (fin sf:TLS13.Wire.Generated.Finished.finished)
  : Lemma (requires G.observation point c fin == G.observation point s sf)
    (ensures address ClientWrite c fin == address ClientWrite s sf /\
      address ServerWrite c fin == address ServerWrite s sf /\
      address ClientWrite c fin <> address ServerWrite s sf) =
  // The hello transcript contributes only to handshake outputs, not the
  // master-secret handle. Application handles use the transcript through SF.
  let node (l:G.local) fin = Schedule.make_nodes (DH.encode l.messages.client_public) (DH.encode l.messages.server_public)
    (Bytes.from_bytes (G.hellos l.messages)) (Bytes.from_bytes (G.finished l.messages fin)) in
  let a = node c fin in let b = node s sf in
  assert (a.early == b.early /\ a.early_salt == b.early_salt);
  assert (a.handshake == b.handshake /\ a.handshake_salt == b.handshake_salt /\ a.master == b.master)

let stored (h:app_handle) (value:S.secret) (state:F.state) : prop =
  let slot = state (H.name_of h) in
  Log.query h slot.log == Some h /\ slot.keys h == Some {K.value=value; honest=true}

let read (h:app_handle) (value:S.secret) (state:F.state)
  : Lemma (requires stored h value state)
    (ensures F.step (F.Read h) state ==
      D.Return (E.Normal (({K.algorithm=Some SHA256; value=value},true),state))) = ()

let install (h:app_handle) (s:F.state) (key:S.secret) : F.state =
  let n = H.name_of h in
  let slot = s n in
  let log = Log.put {Log.source=h; target=h; honest=true; value=key} slot.log in
  F.put s n (K.install slot h h true key log)

let installed (h:app_handle) (s:F.state) (key:S.secret)
  : Lemma (stored h key (install h s key)) =
  Log.lookup_put {Log.source=h; target=h; honest=true; value=key} (s (H.name_of h)).log

// Exact law, not just a support statement. A collision with an earlier value
// has Abort mass in this functionality; do not silently condition it away.
let fresh (h:app_handle) (s:F.state)
  : Lemma (requires Log.query h (s (H.name_of h)).log == None)
    (ensures F.step (F.Fresh h) s ==
      D.bind (S.uniform (S.width SHA256)) (fun k ->
        match Log.collision_action Log.F 0 true k (s (H.name_of h)).log.entries with
        | Log.Allow -> D.Return (E.Normal ((),install h s k))
        | Log.Abort -> D.Abort | Log.Win -> D.Return E.Win)) =
  let slot = s (H.name_of h) in
  let add k = K.commit Log.F Log.NoMap h true k (s (H.name_of h)) in
  let finish x = D.Return (F.finish s (H.name_of h) x) in
  let expected k : D.dist (E.result (unit & F.state)) =
    match Log.collision_action Log.F 0 true k (s (H.name_of h)).log.entries with
    | Log.Allow -> D.Return (E.Normal ((),install h s k))
    | Log.Abort -> D.Abort | Log.Win -> D.Return E.Win in
  let rec no_map (k:S.secret) (es:list (Log.entry (H.name_of h))) : Lemma
    (Log.find_mapping Log.NoMap 0 true k (FStar.List.Tot.mem k slot.log.mapped) es == None)
    (decreases es) = match es with | [] -> () | _::tl -> no_map k tl in
  let one k : Lemma (D.bind (add k) finish == expected k) =
    no_map k slot.log.entries;
    match Log.collision_action Log.F 0 true k slot.log.entries with
    | Log.Allow | Log.Abort | Log.Win -> () in
  F.honest_fresh h s SHA256;
  assert (F.step (F.Fresh h) s == D.bind (D.bind (S.uniform (S.width SHA256)) add) finish);
  D.bind_assoc (S.uniform (S.width SHA256)) add finish;
  FStar.Classical.forall_intro one;
  D.bind_ext (S.uniform (S.width SHA256)) (fun k -> D.bind (add k) finish) expected;
  assert (F.step (F.Fresh h) s == D.bind (S.uniform (S.width SHA256)) expected)

private let commit_preserves (#n:TLS.Dependencies.output_name)
  (h:Log.named_handle n) (key:K.stored) (target:Log.named_handle n{target <> h})
  (hon:bool) (value:S.secret) (s:K.state n)
  : Lemma (requires Log.query h s.log == Some h /\ s.keys h == Some key)
    (ensures D.supported (K.commit Log.F Log.NoMap target hon value s)
      (Hoare.outcome #H.handle (fun _ (next:K.state n) -> Log.query h next.log == Some h /\ next.keys h == Some key))) =
  Log.unq_entry_update Log.F Log.NoMap target hon value s.log;
  match Log.unq Log.F Log.NoMap target hon value s.log with
  | Log.Rejected | Log.Won -> ()
  | Log.Logged dest log ->
    Log.lookup_put_other {Log.source=target; target=dest; honest=hon; value=value} h s.log

private let issue_at (h:app_handle) (value:S.secret) (s:F.state{stored h value s})
  (n:TLS.Dependencies.output_name) (target:H.output_handle{H.name_of target == n}) (hon:bool) (new_key:S.secret)
  : Lemma (D.supported (D.map (F.finish s n) (K.set true Log.F Log.NoMap (Some (H.level target))
    target hon {K.algorithm=H.algorithm target; value=new_key} (s n)))
    (Hoare.outcome #unit (fun _ next -> stored h value next))) =
  let slot = s n in
  let tag = {K.algorithm=H.algorithm target; value=new_key} in
  let d = K.set true Log.F Log.NoMap (Some (H.level target)) target hon tag slot in
  let preserves x = Hoare.outcome #unit (fun _ next -> stored h value next) (F.finish s n x) in
  if n <> H.name_of h then (
    let unchanged (x:E.result (H.handle & K.state n)) : Lemma (preserves x) =
      match x with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro unchanged;
    D.supported_all d preserves)
  else if not (K.acceptable target tag) then (assert (d == D.Abort); assert (D.supported d preserves))
  else (match Log.query target slot.log with
    | Some dest ->
      K.repeat_set true Log.F Log.NoMap (Some (H.level target)) target hon tag slot dest;
      assert (D.supported d preserves)
    | None ->
      let ok = Hoare.outcome #H.handle (fun _ (next:K.state n) ->
        Log.query h next.log == Some h /\ next.keys h == Some {K.value=value;honest=true}) in
      let add v = K.commit Log.F Log.NoMap target hon v slot in
      let good v : Lemma (D.supported (add v) ok) =
        commit_preserves h {K.value=value;honest=true} target hon v slot in
      if hon then (
        K.set_fresh true Log.F Log.NoMap (Some (H.level target)) target hon tag slot;
        assert (d == D.bind (S.uniform (FStar.List.Tot.length new_key)) add);
        FStar.Classical.forall_intro good;
        D.supported_all (S.uniform (FStar.List.Tot.length new_key)) (fun v -> D.supported (add v) ok);
        D.supported_bind (S.uniform (FStar.List.Tot.length new_key)) add ok)
      else (assert (d == add new_key); good new_key);
      assert (D.supported d ok);
      let same (x:E.result (H.handle & K.state n){ok x}) : Lemma (preserves x) =
        match x with | E.Win | E.Normal _ -> () in
      FStar.Classical.forall_intro same;
      D.supported_mono d ok preserves);
  assert (D.supported d preserves);
  D.supported_map d (F.finish s n) (Hoare.outcome #unit (fun _ next -> stored h value next))

private let issue (h:app_handle) (value:S.secret) (s:F.state{stored h value s})
  (target:H.output_handle) (hon:bool) (new_key:S.secret)
  : Lemma (D.supported (F.issue target hon new_key s) (Hoare.outcome #unit (fun _ next -> stored h value next))) =
  issue_at h value s (H.name_of target) target hon new_key

let step (h:app_handle) (value:S.secret) (s:F.state{stored h value s}) (q:F.request)
  : Lemma (D.supported (F.step q s) (Hoare.outcome #(F.response q) (fun _ next -> stored h value next))) =
  match q as q' returns squash (D.supported (F.step q' s)
    (Hoare.outcome #(F.response q') (fun _ next -> stored h value next))) with
  | F.Fresh target -> (match H.algorithm target with | None -> ()
    | Some a -> issue h value s target true (S.zeros (S.width a)))
  | F.Chosen target v -> issue h value s target false v
  | F.Read target ->
    let d = K.get target (s (H.name_of target)) in
    let wrap (x:K.tagged & bool) : E.result ((K.tagged & bool) & F.state) = E.Normal (x,s) in
    let post = Hoare.outcome #(K.tagged & bool) (fun _ next -> stored h value next) in
    D.supported_all d (fun x -> post (wrap x)); D.supported_map d wrap post

let persistent (#a:Type0) (h:app_handle) (key:S.secret) (s:F.state{stored h key s})
  (p:O.code F.request F.response a)
  : Lemma (D.supported (E.run p F.step s) (Hoare.outcome #a (fun _ next -> stored h key next))) =
  Hoare.invariant p F.step (stored h key) (fun q s -> step h key s q) s;
  Hoare.sound p F.step (fun _ next -> stored h key next) s
