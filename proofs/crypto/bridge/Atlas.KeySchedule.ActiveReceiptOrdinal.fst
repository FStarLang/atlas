module Atlas.KeySchedule.ActiveReceiptOrdinal

module A = Atlas.KeySchedule.ActiveHandleAttribution
module FC = Atlas.KeySchedule.ActiveFinishedCut
module R = Atlas.KeySchedule.ActiveHelloReceipt
module I = Atlas.KeySchedule.ActiveFinishedInstall
module F = TLS.OutputFunctionality
module Frontier = Atlas.KeySchedule.ActiveIssuanceFrontier
module Index = Atlas.KeySchedule.ActiveIssuanceIndex

let tracks (#n:nat) (past:list FC.tick) (b:A.book n) =
  forall (h:I.handle). R.replay past h == None ==> b h == A.Missing

let initial (n:nat) : Lemma (tracks [] (A.empty #n)) = ()

let advance (#n:nat) (past:list FC.tick) (t:FC.tick) (b:A.book n{tracks past b})
  : Lemma (tracks (t::past) b) =
  introduce forall (h:I.handle). R.replay (t::past) h == None ==> b h == A.Missing with (
    if Some? (R.replay past h) then R.persists [t] past h)

let update (#n:nat) (i:Index.ordinal n) (past:list FC.tick) (b:A.book n{tracks past b})
  (q:F.request{Frontier.allowed past q}) : Lemma (tracks past (A.update i b q)) =
  introduce forall (h:I.handle). R.replay past h == None ==> A.update i b q h == A.Missing with (
    match q with | F.Fresh _ | F.Chosen _ _ | F.Read _ -> ())

let first (#n:nat) (i:Index.ordinal n) (past:list FC.tick) (t:FC.tick)
  (h:I.handle{R.replay past h == None /\ Frontier.allowed (t::past) (F.Fresh h)}) (b:A.book n{tracks past b})
  : Lemma (A.update i b (F.Fresh h) h == A.Honest i /\
    tracks (t::past) (A.update i b (F.Fresh h))) =
  advance past t b; update i (t::past) b (F.Fresh h)

module Cut = Atlas.KeySchedule.ActiveFirstIssuance
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module Hoare = SSProve.Hoare
module D = SSProve.Distribution
module E = SSProve.Stopped

let attributed (#n:nat) (h:I.handle) (j:Index.ordinal n) (r:A.receipt n) (_:F.state) =
  A.erase r == Some h ==> A.honest r == Some (j,h)

private let rec stays (#n:nat) (h:I.handle) (j:Index.ordinal n) (i:nat{i <= n})
  (b:A.book n{b h == A.Honest j}) (p:Cut.program (option I.handle){Q.bounded p (n-i)}) (s:F.state)
  : Lemma (Hoare.wp (A.audit i b p) F.step (attributed h j) s) (decreases p) =
  match p with
  | O.Ret None | O.Ret (Some _) | O.Fail -> ()
  | O.Choose _ l r | O.Flip l r -> stays h j i b l s; stays h j i b r s
  | O.Call q k ->
    let any (_:F.response q) (_:F.state) = True in
    let one (v:E.result (F.response q & F.state)) : Lemma (Hoare.outcome any v) =
      match v with | E.Normal _ | E.Win -> () in
    FStar.Classical.forall_intro one; D.supported_all (F.step q s) (Hoare.outcome any);
    assert (A.update i b q h == A.Honest j);
    assert (A.audit i b (O.Call q k) == O.Call q (fun v -> A.audit (i+1) (A.update i b q) (k v)))
      by (FStar.Tactics.trefl ());
    assert (A.audit i b p == O.Call q (fun v -> A.audit (i+1) (A.update i b q) (k v)));
    Hoare.call_rule q (fun v -> A.audit (i+1) (A.update i b q) (k v)) F.step any (attributed h j)
      (fun v st -> stays h j (i+1) (A.update i b q) (k v) st) s

let suffix (#n:nat) (i:Index.ordinal n) (past:list FC.tick) (t:FC.tick)
  (h:I.handle{R.replay past h == None /\ Frontier.allowed (t::past) (F.Fresh h)}) (b:A.book n{tracks past b})
  (p:Cut.program (option I.handle){Q.bounded p (n-(i+1))}) (s:F.state)
  : Lemma (D.supported (E.run (A.audit (i+1) (A.update i b (F.Fresh h)) p) F.step s)
    (Hoare.outcome (attributed h i))) =
  first i past t h b;
  let next = A.update i b (F.Fresh h) in stays h i (i+1) next p s;
  Hoare.sound (A.audit (i+1) next p) F.step (attributed h i) s
