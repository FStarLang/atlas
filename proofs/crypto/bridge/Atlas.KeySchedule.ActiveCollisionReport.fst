module Atlas.KeySchedule.ActiveCollisionReport

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module Cut = Atlas.KeySchedule.ActiveCut
module F = Atlas.KeySchedule.ActiveFinishedLedger
module Fail = Atlas.KeySchedule.ActiveAuthFailure
module CS = TLS13.Spec.StateMachine
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module N = Atlas.KeySchedule.ActiveHandshake
module L = FStar.List.Tot
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Producer = Atlas.KeySchedule.ActiveFinishedProducer
module H = TLS13.Impl.Server.HandshakeTrace
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds

type input = b:B.bytes{B.length b <= Bounds.limit}
type hash = input -> C.digest32
let realizes (h:hash) = forall (b:input). h b == C.sha256 b

let concrete () : GTot (h:hash{realizes h}) =
  let table = Atlas.KeySchedule.Finite.tabulate Bounds.limit
    (fun xs -> C.sha256 (Atlas.KeySchedule.Encoding.to_bytes xs)) (B.zeros 32) in
  let h (b:input) = table (Atlas.KeySchedule.Encoding.from_bytes b) in
  FStar.Classical.forall_intro (fun (b:input) -> Atlas.KeySchedule.Encoding.bytes_inverse b);
  h

let digest (h:hash) (b:B.bytes) = if B.length b <= Bounds.limit then h b else B.zeros 32

private let rec scan (#a:Type0) (h:hash) (get:a -> B.bytes) (xs:list a) (t:B.bytes) (d:C.digest32{d == digest h t})
  : Tot (v:option B.bytes{match v with
    | None -> (forall x. L.memP x xs /\ B.length (get x) <= Bounds.limit /\ B.length t <= Bounds.limit ==>
        get x == t \/ digest h (get x) <> d)
    | Some b -> b <> t /\ B.length b <= Bounds.limit /\ B.length t <= Bounds.limit /\ digest h b == d /\
        (exists x. L.memP x xs /\ get x == b)}) (decreases xs) =
  match xs with
  | [] -> None
  | x::tl -> let b = get x in if B.length t > Bounds.limit then None
    else if B.length b <= Bounds.limit && b <> t && digest h b = d then (
      introduce exists v. L.memP v xs /\ get v == b with x and (); Some b)
    else scan h get tl t d

let signed (q:Cut.stamped) = let _,_,a = q in a.N.transcript
let rec server_inputs (ts:list FC.tick) : Tot (list B.bytes) (decreases ts) =
  match ts with
  | [] -> []
  | Cut.Ran _ c _ _ _ _::tl -> (match c.side with
    | N.Server -> c.local.cs_model.model_handshake.hs_transcript::server_inputs tl
    | N.Client -> server_inputs tl)
  | Cut.Quiet _::tl -> server_inputs tl

private let rec member (ts:list FC.tick) (tick:FC.tick{L.memP tick ts}) (t:B.bytes)
  : Lemma (requires (match tick with | Cut.Ran _ c _ _ _ _ -> c.side == N.Server /\
      c.local.cs_model.model_handshake.hs_transcript == t | _ -> False))
    (ensures L.memP t (server_inputs ts)) (decreases ts) =
  match ts with
  | [] -> false_elim ()
  | head::tl -> if L.memP tick tl then member tl tick t;
    (match head with | Cut.Quiet _ -> () | Cut.Ran _ c _ _ _ _ -> (match c.side with | N.Server | N.Client -> ()))

private let recorded (ts:list FC.tick) (xs:list F.entry{FC.exact ts xs}) (e:F.entry{L.memP e xs})
  : Lemma (L.memP e.transcript (server_inputs ts)) =
  let p = Producer.find ts xs e in
  match p.tick with
  | Cut.Ran _ c _ _ _ _ -> (match c.side,p.step.action with
    | N.Server,H.Local _ [op] ->
      assert (p.action == op /\ op.before == c.local); member ts p.tick e.transcript
    | _,_ -> false_elim ())
  | _ -> false_elim ()

// Only the transcript fields are inspected: no signing scalar, MAC key, or
// digest inversion is needed to output the two inputs.
let sources (ts:list FC.tick) (cv:B.bytes) (sf:option B.bytes) (x y:B.bytes) =
  (cv == y /\ (exists q. L.memP q (Cut.ledger ts) /\ signed q == x)) \/
  (sf == Some y /\ L.memP x (server_inputs ts))

let report (h:hash) (ts:list FC.tick) (cv:B.bytes) (sf:option B.bytes)
  : v:option (input & input){match v with | None -> True | Some (x,y) -> x <> y /\ h x == h y /\ sources ts cv sf x y} =
  match scan h signed (Cut.ledger ts) cv (digest h cv) with
  | Some b -> Some (b,cv)
  | None -> match sf with
    | None -> None
    | Some t -> match scan h (fun b -> b) (server_inputs ts) t (digest h t) with | None -> None | Some b -> Some (b,t)

let complete (h:hash{realizes h}) (r:Cut.cut CS.connection_state)
  (xs:list F.entry{FC.exact r.prior xs}) (p:N.point) (m:CS.connection_model) (t x y:B.bytes)
  : Lemma (requires Fail.explains r xs p m t (Fail.Collision x y))
    (ensures Some? (report h r.prior t
      (Corr.transcript_checkpoint_bytes Id.TH_before_SF m.model_handshake))) =
  let calls = Cut.ledger r.prior in
  match scan h signed calls t (digest h t) with
  | Some _ -> ()
  | None ->
    if y == t /\ (exists sid (a:N.signing_attempt). L.memP (sid,p,a) calls /\ a.transcript == x)
    then eliminate exists sid (a:N.signing_attempt). L.memP (sid,p,a) calls /\ a.transcript == x with (
      eliminate forall q. L.memP q calls /\ B.length (signed q) <= Bounds.limit /\ B.length t <= Bounds.limit ==>
        signed q == t \/ digest h (signed q) <> digest h t with (sid,p,a);
      false_elim ())
    else (match scan h (fun b -> b) (server_inputs r.prior) y (digest h y) with
      | Some _ -> ()
      | None -> eliminate exists (e:F.entry). L.memP e xs /\ e.transcript == x with (
        recorded r.prior xs e;
        eliminate forall q. L.memP q (server_inputs r.prior) /\ B.length q <= Bounds.limit /\ B.length y <= Bounds.limit ==>
          q == y \/ digest h q <> digest h y with x;
        false_elim ()))

let probe (h:hash) (ts:list FC.tick) (y:input) = report h ts y (Some y)

let detects (h:hash) (ts:list FC.tick) (x y:input) : Lemma
  (requires x <> y /\ h x == h y /\ sources ts y (Some y) x y)
  (ensures Some? (probe h ts y)) =
  match scan h signed (Cut.ledger ts) y (digest h y) with
  | Some _ -> ()
  | None ->
    if exists q. L.memP q (Cut.ledger ts) /\ signed q == x then
      eliminate exists q. L.memP q (Cut.ledger ts) /\ signed q == x with (
        eliminate forall v. L.memP v (Cut.ledger ts) /\ B.length (signed v) <= Bounds.limit /\ B.length y <= Bounds.limit ==>
          signed v == y \/ digest h (signed v) <> digest h y with q; false_elim ())
    else match scan h (fun b -> b) (server_inputs ts) y (digest h y) with
      | Some _ -> ()
      | None ->
        eliminate forall b. L.memP b (server_inputs ts) /\ B.length b <= Bounds.limit /\ B.length y <= Bounds.limit ==>
          b == y \/ digest h b <> digest h y with x; false_elim ()
