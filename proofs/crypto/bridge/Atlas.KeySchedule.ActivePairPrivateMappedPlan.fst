module Atlas.KeySchedule.ActivePairPrivateMappedPlan

open TLS.Types
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module P = Atlas.KeySchedule.ActivePairPrivatePlan
module Plan = Atlas.KeySchedule.Plan
module Core = TLS.Core
module Map = TLS.Mapping
module MN = TLS.MappingNormal
module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module Sim = TLS.OutputSimulator
module Ho = SSProve.Hoare
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module X = SSProve.Context

#set-options "--z3rlimit 10"

let self (m:Map.table) (h:H.handle) = m h == Some h

let parents (op:Plan.legal_operation) (m:Map.table) =
  match op with | Plan.ExtractNode _ x y -> self m x /\ self m y
  | Plan.ExpandNode _ x _ -> self m x

let post (s:B.state) (m:Map.table) (op:Plan.legal_operation) (b:bool) (v:H.handle) (st:Sim.state) =
  let h = Plan.address op in v == h /\ fst st == Map.put m h h /\ P.stored s op b v (snd st)

let inner (s:B.state) (m:Map.table) (op:Plan.legal_operation) (b:bool)
  (z:E.result (H.handle & Map.table)) (t:B.state) : prop =
  match z with | E.Win -> True | E.Normal (v,m') -> post s m op b v (m',t)

private let rec flatten (s:B.state) (m:Map.table) (op:Plan.legal_operation) (b:bool)
  (d:D.dist (E.result (E.result (H.handle & Map.table) & B.state))) :
  Lemma (requires D.supported d (Ho.outcome (inner s m op b)))
    (ensures D.supported (Cmd.flattened d) (Ho.outcome (post s m op b))) (decreases d) =
  match d with | D.Abort | D.Return E.Win | D.Return (E.Normal (E.Win,_)) | D.Return (E.Normal (E.Normal _,_)) -> ()
  | D.Choice l r | D.Weighted _ l r -> flatten s m op b l; flatten s m op b r

let local (pr:C.primitives) (dh:Core.dh) (l limit:nat) (op:Plan.legal_operation)
  (m:Map.table{parents op m}) (s:B.state) (b:bool{P.inputs pr op s b}) :
  Lemma (let d : D.dist (E.result (H.handle & Sim.state)) = match op with
    | Plan.ExtractNode n x y -> Cmd.local pr dh l limit (Core.Extract n x y) (m,s)
    | Plan.ExpandNode n x a -> Cmd.local pr dh l limit (Core.Expand n x false a) (m,s) in
    D.supported d (Ho.outcome (post s m op b))) =
  let h = Plan.address op in let step = Cmd.core pr dh limit in
  P.canonical pr dh limit op s b;
  let next (v:H.handle) (t:B.state{P.stored s op b v t}) :
    Lemma (Ho.wp (Map.remember m h v) step (inner s m op b) t) =
    assert (v == h);
    Map.remember_returns_original m h v in
  match op with
  | Plan.ExtractNode n x y ->
    MN.extract l m n x y x y;
    Ho.call_rule #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response (Core.Extract n x y)
      (fun v -> Map.remember m (H.Extract n x y) v) step (P.stored s op b) (inner s m op b) next s;
    Ho.sound (Map.implementation l (Core.Extract n x y) m) step (inner s m op b) s;
    flatten s m op b (E.run (Map.implementation l (Core.Extract n x y) m) step s)
  | Plan.ExpandNode n x a ->
    let label = Atlas.KeySchedule.Encoding.from_bytes (Atlas.KeySchedule.Constants.label n) in
    Atlas.KeySchedule.Constants.labels n; MN.expand l m n x false a label x;
    Ho.call_rule #Core.request #(E.result (H.handle & Map.table)) #B.state #Core.response (Core.Expand n x false a)
      (fun v -> Map.remember m (H.Expand n label x a) v) step (P.stored s op b) (inner s m op b) next s;
    Ho.sound (Map.implementation l (Core.Expand n x false a) m) step (inner s m op b) s;
    flatten s m op b (E.run (Map.implementation l (Core.Expand n x false a) m) step s)
