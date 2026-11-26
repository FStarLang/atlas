module Atlas.KeySchedule.ActiveAppFirstIssue

module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module Access = SSProve.Access
module Ho = SSProve.Hoare
module A = Atlas.KeySchedule.ActiveAppFreshPair
module Guard = Atlas.KeySchedule.ActiveAppGuardedTest
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module Scope = Atlas.KeySchedule.ActivePairSimulatorAccess
module Slot = Atlas.KeySchedule.ActiveOutputSlots
module F = TLS.OutputFunctionality
module H = TLS.Handles
module K = TLS.Store
module L = TLS.Log
module S = TLS.Secrets
open TLS.Types

type program (a:Type0) = O.code F.request F.response a
let other (c:A.client) (s:A.server) (h:H.output_handle) = h <> c && h <> s
let before (c:A.client) (s:A.server) = Scope.output (other c s)

noeq type cut (c:A.client) (s:A.server) (a:Type0) =
  | Done : a -> cut c s a
  | First : q:F.request{not (before c s q)} -> (F.response q -> program a) -> cut c s a

let rec prefix (#a:Type0) (c:A.client) (s:A.server) (p:program a) :
  Tot (v:program (cut c s a){Access.uses v (before c s)}) (decreases p) =
  match p with
  | O.Ret x -> O.Ret (Done x)
  | O.Fail -> O.Fail
  | O.Choose w l r -> O.Choose w (prefix c s l) (prefix c s r)
  | O.Flip l r -> O.Flip (prefix c s l) (prefix c s r)
  | O.Call q k -> if before c s q then O.Call q (fun v -> prefix c s (k v)) else O.Ret (First q k)

let resume (#a:Type0) (#c:A.client) (#s:A.server) (v:cut c s a) : program a =
  match v with | Done x -> O.Ret x | First q k -> O.Call q k

let pre_k (#a:Type0) (c:A.client) (s:A.server) (q:F.request) (k:F.response q -> program a) (v:F.response q) :
  program (cut c s a) = prefix c s (k v)

let unroll (#a:Type0) (c:A.client) (s:A.server) (q:F.request) (k:F.response q -> program a) :
  Lemma (prefix c s (O.Call q k) == (if before c s q then O.Call q (pre_k c s q k) else O.Ret (First q k))) =
  assert (prefix c s (O.Call q k) == (if before c s q then O.Call q (pre_k c s q k) else O.Ret (First q k)))
    by (FStar.Tactics.trefl ())

let rec budget (#a:Type0) (c:A.client) (s:A.server) (p:program a) (fuel:nat{Q.bounded p fuel}) :
  Lemma (Q.bounded (prefix c s p) fuel) (decreases p) =
  match p with | O.Ret _ | O.Fail -> ()
  | O.Choose _ l r | O.Flip l r -> budget c s l fuel; budget c s r fuel
  | O.Call q k -> if before c s q then
    (FStar.Classical.forall_intro (fun v -> budget c s (k v) (fuel-1));
     Q.call q (fun v -> prefix c s (k v)) (fuel-1))

private let insert (c:A.client) (s:A.server) (db:F.state{Guard.vacant c s db})
  (h:H.output_handle{other c s h}) (hon:bool) (v:S.secret) :
  Lemma (let n = H.name_of h in let st = db n in let e:L.entry n = {source=h;target=h;honest=hon;value=v} in
    let u = F.put db n (K.install st h h hon v (L.put e st.log)) in
    L.query c (u CAT).log == None /\ L.query s (u SAT).log == None) =
  let n = H.name_of h in let e:L.entry n = {source=h;target=h;honest=hon;value=v} in
  L.lookup_put_other e c (db n).log; L.lookup_put_other e s (db n).log;
  if n = CAT then () else if n = SAT then ()

private let absent (c:A.client) (s:A.server) (_:unit) (u:F.state) =
  L.query c (u CAT).log == None /\ L.query s (u SAT).log == None

private let issuance (c:A.client) (s:A.server) (db:F.state{Guard.vacant c s db})
  (h:H.output_handle{other c s h}) (hon:bool) (v:S.secret) :
  Lemma (D.supported (F.issue h hon v db) (Ho.outcome #unit (fun _ u -> absent c s () u))) =
  FStar.Classical.forall_intro (insert c s db h hon);
  Ref.issue_rule db h hon v (absent c s ())

let step (c:A.client) (s:A.server) (q:F.request{before c s q}) (db:F.state{Guard.vacant c s db}) :
  Lemma (D.supported (F.step q db) (Ho.outcome #(F.response q) (fun _ u -> Guard.vacant c s u))) =
  let d = F.step q db in let ok = Ho.outcome #(F.response q) (fun _ u -> Slot.coherent u) in
  let empty = Ho.outcome #(F.response q) (fun _ u -> absent c s () u) in
  Slot.step_coherent q db;
  (match q as op returns squash (D.supported (F.step op db) (Ho.outcome #(F.response op) (fun _ u -> absent c s () u))) with
  | F.Fresh h -> (match H.algorithm h with | None -> () | Some a -> issuance c s db h true (S.zeros (S.width a)))
  | F.Chosen h v -> issuance c s db h false v
  | F.Read h ->
    let d = K.get h (db (H.name_of h)) in let wrap (v:K.tagged & bool) : E.result ((K.tagged & bool) & F.state) = E.Normal (v,db) in
    let post = Ho.outcome #(K.tagged & bool) (fun _ u -> absent c s () u) in
    D.supported_all d (fun v -> post (wrap v)); D.supported_map d wrap post);
  D.supported_conj d ok empty;
  let post = Ho.outcome #(F.response q) (fun _ u -> Guard.vacant c s u) in
  let each (v:E.result (F.response q & F.state){ok v /\ empty v}) : Lemma (post v) =
    match v with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro each; D.supported_mono d (fun v -> ok v /\ empty v) post

let vacant (#a:Type0) (c:A.client) (s:A.server) (p:program a) (db:F.state{Guard.vacant c s db}) :
  Lemma (D.supported (E.run (prefix c s p) F.step db) (Ho.outcome (fun _ u -> Guard.vacant c s u))) =
  Ho.access_invariant (prefix c s p) (before c s) F.step (Guard.vacant c s) (step c s) db;
  Ho.sound (prefix c s p) F.step (fun _ u -> Guard.vacant c s u) db

let disjoint_prefix (#a:Type0) (pr:TLS.Crypto.primitives) (dh:TLS.Core.dh) (l limit:nat) (parse:TLS.Check.transcript)
  (c:A.client) (s:A.server) (p:O.code TLS.Core.request TLS.Core.response a{Access.uses p (Scope.permits (other c s))})
  (st:TLS.OutputSimulator.state) (db:F.state{Guard.vacant c s db}) :
  Lemma (let code = SSProve.Context.reduce p (F.implementation (TLS.OutputSimulator.simulate pr dh l limit parse)) st in
    D.supported (E.run code F.step db) (Ho.outcome (fun _ u -> Guard.vacant c s u))) =
  let code = SSProve.Context.reduce p (F.implementation (TLS.OutputSimulator.simulate pr dh l limit parse)) st in
  Scope.program pr dh l limit parse (other c s) p st;
  assert (before c s == Scope.output (other c s)) by (FStar.Tactics.trefl ());
  assert (Access.uses (SSProve.Context.reduce p (F.implementation (TLS.OutputSimulator.simulate pr dh l limit parse)) st)
    (Scope.output (other c s)));
  Ho.access_invariant code (before c s) F.step (Guard.vacant c s) (step c s) db;
  Ho.sound code F.step (fun _ u -> Guard.vacant c s u) db

let continue_at (#a:Type0) (#c:A.client) (#s:A.server) (z:E.result (cut c s a & F.state)) :
  D.dist (E.result (a & F.state)) =
  match z with | E.Win -> D.Return E.Win | E.Normal (v,u) -> E.run (resume v) F.step u

private let after (#a:Type0) (q:F.request) (k:F.response q -> program a) (z:E.result (F.response q & F.state)) =
  match z with | E.Win -> D.Return E.Win | E.Normal (v,u) -> E.run (k v) F.step u

private let call (#a:Type0) (q:F.request) (k:F.response q -> program a) (db:F.state) :
  Lemma (E.run (O.Call q k) F.step db == D.bind (F.step q db) (after q k)) =
  let f = E.finish (fun (v:F.response q & F.state) -> E.run (k (fst v)) F.step (snd v)) in
  assert (E.run (O.Call q k) F.step db == D.bind (F.step q db)
    (E.finish (fun v -> E.run (k (fst v)) F.step (snd v)))) by (FStar.Tactics.trefl ());
  let one (z:E.result (F.response q & F.state)) : Lemma (f z == after q k z) =
    match z with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro one; D.bind_ext (F.step q db) f (after q k)

let rec exact (#a:Type0) (c:A.client) (s:A.server) (p:program a) (db:F.state) :
  Lemma (D.bind (E.run (prefix c s p) F.step db) continue_at == E.run p F.step db) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Choose _ l r | O.Flip l r -> exact c s l db; exact c s r db
  | O.Call q k -> if before c s q then (
    let pre = pre_k c s q k in
    let d = F.step q db in let f = after q pre in let j = after q k in
    call q k db; call q pre db;
    unroll c s q k;
    assert (prefix c s p == O.Call q pre);
    D.bind_assoc d f continue_at;
    let each (z:E.result (F.response q & F.state)) : Lemma (D.bind (f z) continue_at == j z) =
      match z with | E.Win -> () | E.Normal (v,u) -> exact c s (k v) u in
    FStar.Classical.forall_intro each; D.bind_ext d (fun z -> D.bind (f z) continue_at) j)

module P = Atlas.KeySchedule.ActiveAppHiddenPair

let usable (#a:Type0) (c:A.client) (s:A.server) (p:program a) (fuel:nat) =
  Q.bounded p fuel /\ (forall ck sk. P.unread (P.keys c s ck sk) p)

let remaining (#a:Type0) (#c:A.client) (#s:A.server) (limit:nat) (v:cut c s a) (u:F.state) =
  exists fuel. Ref.size u + fuel <= limit /\ usable c s (resume v) fuel

let rec accounting (#a:Type0) (c:A.client) (s:A.server) (p:program a) (db:F.state)
  (fuel:nat{usable c s p fuel}) (limit:nat{Ref.size db + fuel <= limit}) :
  Lemma (Ho.wp (prefix c s p) F.step (remaining limit) db) (decreases p) =
  match p with
  | O.Ret x -> introduce exists n. Ref.size db + n <= limit /\ usable c s (resume (Done #c #s x)) n with fuel and ()
  | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> accounting c s l db fuel limit; accounting c s r db fuel limit
  | O.Call q k ->
    unroll c s q k;
    if not (before c s q) then
      introduce exists n. Ref.size db + n <= limit /\ usable c s (resume (First #c #s q k)) n with fuel and ()
    else (
      let pre = pre_k c s q k in let ok = Ho.outcome #(F.response q) (fun _ u -> Ref.size u <= Ref.size db + 1) in
      let post = Ho.outcome #(F.response q) (fun v u -> Ho.wp (pre v) F.step (remaining limit) u) in
      let descend v ck sk : Lemma (P.unread (P.keys c s ck sk) (k v)) =
        assert (P.unread (P.keys c s ck sk) (O.Call q k) ==
          (P.allowed (P.keys c s ck sk) q /\ (forall w. P.unread (P.keys c s ck sk) (k w)))) by (FStar.Tactics.trefl ()) in
      let each (z:E.result (F.response q & F.state){ok z}) : Lemma (post z) =
        match z with | E.Win -> () | E.Normal (v,u) ->
          FStar.Classical.forall_intro_2 (descend v); accounting c s (k v) u (fuel-1) limit in
      Ref.single c s q db;
      (match q with | F.Fresh _ | F.Chosen _ _ -> assert (Ref.step c s q db == F.step q db)
       | F.Read h ->
          let z = Atlas.KeySchedule.Encoding.decode (TLS.Secrets.zeros 256) in
          assert (P.allowed (P.keys c s z z) q);
          assert (Ref.step c s q db == F.step q db));
      FStar.Classical.forall_intro each; D.supported_mono (F.step q db) ok post;
      Ho.wp_call q pre F.step (remaining limit) db)
