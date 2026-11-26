module Atlas.KeySchedule.ActiveAppOrderedIssue

module A = Atlas.KeySchedule.ActiveAppFreshPair
module I = Atlas.KeySchedule.ActiveAppFirstIssue
module B = Atlas.KeySchedule.ActiveAppOriginBound
module G = Atlas.KeySchedule.ActiveAppGuardedTest
module T = Atlas.KeySchedule.ActiveAppSuffixLoss
module F = TLS.OutputFunctionality
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module Ho = SSProve.Hoare
module Access = SSProve.Access
module Scope = Atlas.KeySchedule.ActivePairSimulatorAccess
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module Iss = Atlas.KeySchedule.ActivePairSimulatorIssuance
module Exp = Atlas.KeySchedule.ActivePairSimulatorExpand
module H = TLS.Handles
module Plan = Atlas.KeySchedule.Plan
module Sch = Atlas.KeySchedule.NoPSKExecution
module CT = SSProve.Context
module Sim = TLS.OutputSimulator
module Map = TLS.Mapping
module K = TLS.Store
open TLS.Types
open FStar.Real

let rec ordered (#a:Type0) (c:A.client) (s:A.server) (p:I.program a) : Tot prop (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> True
  | O.Choose _ l r | O.Flip l r -> ordered c s l /\ ordered c s r
  | O.Call q k -> if I.before c s q then forall v. ordered c s (k v)
    else match q with | F.Chosen _ _ -> True | F.Read _ -> False
    | F.Fresh h -> (match k () with | O.Fail -> True | O.Call (F.Fresh j) _ -> h == c /\ j == s | _ -> False)

let covered (#a:Type0) (#c:A.client) (#s:A.server) (v:I.cut c s a) (u:F.state) : prop =
  ~(B.residual (E.Normal (v,u)))

let rec sound (#a:Type0) (c:A.client) (s:A.server) (p:I.program a{ordered c s p}) (db:F.state) :
  Lemma (Ho.wp (I.prefix c s p) F.step covered db) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Choose _ l r | O.Flip l r -> sound c s l db; sound c s r db
  | O.Call q k ->
    I.unroll c s q k;
    if I.before c s q then (
      assert (ordered c s (O.Call q k));
      assert (ordered c s (O.Call q k) == (if I.before c s q then (forall v. {:pattern (ordered c s (k v))} ordered c s (k v))
        else match q with | F.Chosen _ _ -> True | F.Read _ -> False
        | F.Fresh h -> (match k () with | O.Fail -> True | O.Call (F.Fresh j) _ -> h == c /\ j == s | _ -> False)))
        by (FStar.Tactics.trefl ());
      let pre = I.pre_k c s q k in
      let post = Ho.outcome #(F.response q) (fun v u -> Ho.wp (pre v) F.step covered u) in
      let each (z:E.result (F.response q & F.state)) : Lemma (post z) =
        match z with | E.Win -> () | E.Normal (v,u) -> sound c s (k v) u in
      FStar.Classical.forall_intro each; D.supported_all (F.step q db) post;
      Ho.wp_call q pre F.step covered db)
    else (match q with | F.Read _ -> false_elim () | F.Chosen _ _ -> ()
      | F.Fresh _ -> (match k () with | O.Fail | O.Call (F.Fresh _) _ -> () | _ -> false_elim ()))

let bound (#a:Type0) (c:A.client) (s:A.server) (p:I.program a{ordered c s p}) (fuel:nat{I.usable c s p fuel})
  (db:F.state{G.vacant c s db}) (test:a -> A.test) :
  Lemma (let x = T.game c s test p db in let y = T.game c s (T.random test) p db in
    let cost = B.collision (Ref.size db + fuel) in x <=. y +. cost /\ y <=. x +. cost) =
  let prefix = I.prefix c s p in let d = E.run prefix F.step db in let ok = Ho.outcome (covered #a #c #s) in
  sound c s p db; Ho.sound prefix F.step covered db;
  let each (z:E.result (I.cut c s a & F.state){ok z}) : Lemma (D.indicator B.residual z == 0.0R) =
    match z with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro each;
  D.supported_mono d ok (fun z -> D.indicator B.residual z == 0.0R);
  D.expect_supported_ext d (D.indicator B.residual) (fun _ -> 0.0R);
  Atlas.KeySchedule.EntropyFactor.constant d 0.0R; B.bound c s test p fuel db

private let bind_next (#a #b:Type0) (q:F.request) (j:F.response q -> I.program a) (k:a -> I.program b) (v:F.response q) =
  O.bind (j v) k

let rec prepend (#a #b:Type0) (c:A.client) (s:A.server) (p:I.program a{Access.uses p (I.before c s)})
  (k:(a -> I.program b){forall x. ordered c s (k x)}) :
  Lemma (ordered c s (O.bind p k)) (decreases p) =
  match p with | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> prepend c s l k; prepend c s r k
  | O.Call q j ->
    assert (Access.uses (O.Call q j) (I.before c s) == (I.before c s q /\ (forall v. Access.uses (j v) (I.before c s))))
      by (FStar.Tactics.trefl ());
    FStar.Classical.forall_intro (fun v -> prepend c s (j v) k);
    assert (O.bind (O.Call q j) k == O.Call q (bind_next q j k)) by (FStar.Tactics.trefl ());
    let next = bind_next q j k in
    assert (ordered c s (O.Call q next) == (if I.before c s q then (forall v. {:pattern (ordered c s (next v))} ordered c s (next v))
      else match q with | F.Chosen _ _ -> True | F.Read _ -> False
      | F.Fresh h -> (match next () with | O.Fail -> True | O.Call (F.Fresh h') _ -> h == c /\ h' == s | _ -> False)))
      by (FStar.Tactics.trefl ())

let same_pair (c:A.client) (s:A.server) =
  exists parent args. c == H.Expand CAT (Atlas.KeySchedule.Encoding.from_bytes (Atlas.KeySchedule.Constants.label CAT)) parent args /\
    s == H.Expand SAT (Atlas.KeySchedule.Encoding.from_bytes (Atlas.KeySchedule.Constants.label SAT)) parent args

let paired_layout (x y:nat) (hello fin:bytes) (r:Sch.nodes{Sch.layout x y hello fin r}) :
  Lemma (same_pair (Plan.address r.client_application) (Plan.address r.server_application)) =
  introduce exists parent args.
    Plan.address r.client_application == H.Expand CAT (Atlas.KeySchedule.Encoding.from_bytes (Atlas.KeySchedule.Constants.label CAT)) parent args /\
    Plan.address r.server_application == H.Expand SAT (Atlas.KeySchedule.Encoding.from_bytes (Atlas.KeySchedule.Constants.label SAT)) parent args
  with (Plan.address r.master) fin and ()

private let fresh_law (#a:Type0) (c:A.client) (s:A.server) (h:H.output_handle) (p:I.program a) :
  Lemma (ordered c s (Iss.fresh h p) == (if I.before c s (F.Fresh h) then (forall (_:unit). ordered c s p)
    else match p with | O.Fail -> True | O.Call (F.Fresh j) _ -> h == c /\ j == s | _ -> False)) =
  assert (ordered c s (Iss.fresh h p) == (if I.before c s (F.Fresh h) then (forall (_:unit). ordered c s p)
    else match p with | O.Fail -> True | O.Call (F.Fresh j) _ -> h == c /\ j == s | _ -> False)) by (FStar.Tactics.trefl ())

private let pair_shape (#a:Type0) (c:A.client) (s:A.server{same_pair c s})
  (left:A.client) (right:A.server{same_pair left right}) (p:I.program a) :
  Lemma (requires left <> c ==> ordered c s p)
    (ensures ordered c s (Iss.fresh left (Iss.fresh right p))) =
  assert (left == c <==> right == s);
  fresh_law c s left (Iss.fresh right p); fresh_law c s right p;
  if left <> c then assert (I.before c s (F.Fresh left) /\ I.before c s (F.Fresh right))

let application (#a:Type0) (pr:TLS.Crypto.primitives) (dh:TLS.Core.dh) (parse:TLS.Check.transcript) (limit:nat)
  (x y:nat) (hello fin:bytes) (r:Sch.nodes{Sch.layout x y hello fin r})
  (canon:H.handle{H.name_of canon == AS /\ H.algorithm canon == Some SHA256 /\ H.level canon <= limit})
  (m:Map.table) (st:TLS.Components.state) (key:TLS.Secrets.secret) (c:A.client) (s:A.server{same_pair c s})
  (honest:bool) (k:unit -> Iss.code a) :
  Lemma (requires Sch.compatible parse x y hello fin /\ m (Plan.address r.master) == Some canon /\
      (st.stores AS).keys canon == Some {K.value=key;honest=honest} /\
      (Plan.address r.client_application <> c ==> forall u. ordered c s (CT.reduce (k ()) (F.implementation (Sim.simulate pr dh 0 limit parse)) u)))
    (ensures (let impl = F.implementation (Sim.simulate pr dh 0 limit parse) in
      ordered c s (CT.reduce (O.bind (Plan.program [r.client_application;r.server_application]) k) impl (m,st)))) =
  let p = Plan.address r.master in let left = Iss.address CAT fin p canon in let right = Iss.address SAT fin p canon in
  let impl = F.implementation (Sim.simulate pr dh 0 limit parse) in
  let c' = Plan.address r.client_application in let s' = Plan.address r.server_application in
  paired_layout x y hello fin r; Iss.application_origin pr dh parse limit x y hello fin r canon m st key honest k;
  assert (left.src == c' /\ right.src == s' /\ (c' == c <==> s' == s));
  match Exp.evaluated pr limit SHA256 fin left.label key st with | None -> () | Some sc ->
  if honest then match Exp.evaluated pr limit SHA256 fin right.label key sc with
  | None -> fresh_law c s c' (O.Fail <: I.program (E.result (a & Sim.state)))
  | Some sh -> pair_shape c s c' s' (CT.reduce (k ()) impl (Map.put (Map.put m left.src left.dst) right.src right.dst,sh))
  else (
    let chosen (h:H.output_handle) (v:TLS.Secrets.secret) (prog:I.program (E.result (a & Sim.state))) :
      Lemma (ordered c s (Iss.issue (F.Chosen h v) prog) ==
        (if I.before c s (F.Chosen h v) then (forall (_:unit). ordered c s prog) else True)) =
      assert (ordered c s (Iss.issue (F.Chosen h v) prog) ==
        (if I.before c s (F.Chosen h v) then (forall (_:unit). ordered c s prog) else True))
        by (FStar.Tactics.trefl ()) in
    let F.Chosen _ cv = Exp.write_request pr SHA256 fin left.label key left.src false in
    let F.Chosen _ sv = Exp.write_request pr SHA256 fin right.label key right.src false in
    match Exp.evaluated pr limit SHA256 fin right.label key sc with
    | None -> chosen c' cv O.Fail
    | Some sh ->
      let tail = CT.reduce (k ()) impl (Map.put (Map.put m left.src left.dst) right.src right.dst,sh) in
      chosen s' sv tail; chosen c' cv (Iss.issue (F.Chosen s' sv) tail))
