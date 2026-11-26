module Atlas.KeySchedule.ActiveIssuanceFrontier

module F = TLS.OutputFunctionality
module H = TLS.Handles
module I = Atlas.KeySchedule.ActiveFinishedInstall
module First = Atlas.KeySchedule.ActiveFirstIssuance
module Index = Atlas.KeySchedule.ActiveIssuanceIndex
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module FC = Atlas.KeySchedule.ActiveFinishedCut
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Hoare = SSProve.Hoare
module N = Atlas.KeySchedule.ActiveHandshake
module X = Atlas.KeySchedule.X25519
module Exp = Atlas.KeySchedule.ActiveExponentPrefix
module SO = Atlas.KeySchedule.ActiveStartupOrigin
module Pair = Atlas.KeySchedule.ActiveOrderedPair
module L = FStar.List.Tot
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module B = TLS13.Bytes

// An online capability for SHT issuance. Reads and other schedule outputs
// need no receipt. A chosen issuance is subject to the same rule as a fresh one.
let allowed (past:list FC.tick) (q:F.request) : GTot prop =
  match q with | F.Read _ -> True | F.Fresh h | F.Chosen h _ ->
    if H.name_of h = TLS.Types.SHT && H.algorithm h = Some TLS.Types.SHA256 && H.level h = 0
    then Some? (HR.replay past h) else True

let tracks (past:list FC.tick) (s:F.state) =
  forall (h:I.handle). HR.replay past h == None ==> First.absent h s

let initial () : Lemma (tracks [] F.initial) = ()

let advance (t:FC.tick) (past:list FC.tick) (s:F.state{tracks past s}) : Lemma (tracks (t::past) s) =
  introduce forall (h:I.handle). HR.replay (t::past) h == None ==> First.absent h s with (
    match HR.replay past h,HR.emitted t with | None,_ | Some _,_ -> ())

let each (past:list FC.tick) (s:F.state{tracks past s}) (q:F.request{allowed past q})
  : Lemma (D.supported (F.step q s) (Hoare.outcome #(F.response q) (fun _ next -> tracks past next))) =
  let d = F.step q s in
  let all (v:E.result (F.response q & F.state)) : Lemma (D.supported d (fun x -> ~(x == v)) \/
    Hoare.outcome #(F.response q) (fun _ next -> tracks past next) v) =
    match v with | E.Win -> () | E.Normal (_,next) ->
      if not (D.supported d (fun x -> ~(x == v))) then
        introduce forall (h:I.handle). HR.replay past h == None ==> First.absent h next with (
          if HR.replay past h == None then (
            (match q with | F.Read _ | F.Fresh _ | F.Chosen _ _ -> assert (not (First.touches h q)));
            First.step h q s;
            if not (First.absent h next) then
              D.supported_mono d (Hoare.outcome #(F.response q) (fun _ u -> First.absent h u)) (fun x -> ~(x == v)))) in
  FStar.Classical.forall_intro all;
  let rec collect (e:D.dist (E.result (F.response q & F.state))) : Lemma
    (requires forall v. D.supported e (fun x -> ~(x == v)) \/ Hoare.outcome #(F.response q) (fun _ u -> tracks past u) v)
    (ensures D.supported e (Hoare.outcome #(F.response q) (fun _ u -> tracks past u))) (decreases e) =
    match e with | D.Abort | D.Return _ -> () | D.Choice l r | D.Weighted _ l r -> collect l; collect r in
  collect d

// Interpret each quantum's adaptive output calls at its reached prefix;
// no support restriction is imposed on the replies or the collision stops.
type local (past:list FC.tick) (a:Type0) =
  O.code (q:F.request{allowed past q}) (fun q -> F.response q) a

let calls (#a:Type0) (past:list FC.tick) (s:F.state{tracks past s}) (p:local past a)
  : Lemma (D.supported (E.run p F.step s) (Hoare.outcome #a (fun _ next -> tracks past next))) =
  Hoare.invariant p F.step (tracks past) (fun q u -> each past u q) s;
  Hoare.sound p F.step (fun _ next -> tracks past next) s

private let granted (t:FC.tick) (past:list FC.tick) (h:I.handle) (sid:N.sid)
  : Lemma (requires HR.emitted t == Some {HR.handle=h;side=N.Server;sid} /\ HR.replay past h == None)
    (ensures allowed (t::past) (F.Fresh h)) =
  assert (HR.replay (t::past) h == Some {HR.origin={HR.handle=h;side=N.Server;sid};index=L.length past})

let boundary (f:X.functions{X.realizes f}) (base:TLS.Components.state)
  (client server:N.sid) (u t:FC.tick) (mid old:list FC.tick) (v:CS.handshake_start)
  (op:HT.step) (id sk:B.bytes) (d:B.bytes_of_len 128) out (h:I.handle)
  (s:F.state{tracks (L.append mid (u::old)) s})
  : Lemma (requires SO.at client v u /\ HR.matches server op t /\ HT.valid id sk op /\
    op.action == HT.Flight BH.ServerFlightOk d out /\ Pair.derives v d op h /\
    HR.emitted t == Some {HR.handle=h;side=N.Server;sid=server} /\ HR.replay (L.append mid (u::old)) h == None)
    (ensures (let past = L.append mid (u::old) in
      Exp.issuance_at (Exp.replay f base (t::past)) t == Exp.Honest h /\
      allowed (t::past) (F.Fresh h) /\ Index.fresh h s /\
      F.step (F.Fresh h) s == D.map (F.finish s (H.name_of h))
        (D.bind (TLS.Secrets.uniform (TLS.Secrets.width TLS.Types.SHA256)) (fun value ->
           TLS.Store.commit TLS.Log.F TLS.Log.NoMap h true value (s (H.name_of h)))))) =
  Exp.matched_request f base client server u t mid old v op id sk d out h;
  granted t (L.append mid (u::old)) h server;
  F.honest_fresh h s TLS.Types.SHA256
