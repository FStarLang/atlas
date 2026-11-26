module Atlas.KeySchedule.ActiveAppClientDispatch

open FStar.Real
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module C = Atlas.KeySchedule.ActiveAppController
module W = Atlas.KeySchedule.ActiveAppOriginWalk
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module F = Atlas.KeySchedule.ActiveAppFlightCache
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module SZ = FStar.SizeT
module Q = Atlas.KeySchedule.ActiveAppQuiet
module D = SSProve.Distribution
module P = Atlas.KeySchedule.ActivePairOfferCoupling
module Oracle = SSProve.Oracle
module T = Atlas.KeySchedule.ActiveChronology
module E = SSProve.Stopped

private let singleton (#s:Type0) (d:D.dist s{D.Return? d}) : x:s{d == D.Return x} =
  let D.Return x = d in x

private let exact (e:C.setup) (go:CW.drive e) (z u:W.state e)
  (a:N.action{CW.enabled e (F.control e z) a}) :
  Lemma (requires T.step e.limits e.kernel (fst (fst z)) a == D.Return (fst (fst u)) /\
    go (F.control e z) a == Oracle.Ret (F.control e u) /\ snd (fst u) == snd (fst z))
    (ensures G.coupled e go z a 0.0R (D.Return (Inl u))) = ()

let select (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (j:nat) (s:F.state) (act:N.action) =
  match act with | N.Drive id offered cap ->
    (match Reg.command f.profiles clock id offered cap j s with | Some next -> Some next | None ->
      match Reg.alternate f.profiles f.hello clock id s.base with | None -> None | Some key ->
        Some (Turn.observed j s id offered cap (N.Output TLS13.Bytes.empty (if Some? key then N.Running else N.Failure))))
  | _ -> None

let dispatch (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (rest:CW.drive e) : CW.drive e =
  fun s a -> match select f clock e.index s a with | Some next -> Oracle.Ret next | None -> rest s a

let selected (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (rest:CW.drive e)
  (z:W.state e{Reg.tracks e f.profiles clock z})
  (a:N.action{CW.enabled e (F.control e z) a /\ Some? (select f clock e.index (F.control e z) a)}) :
  Tot (d:D.dist (W.branch e){G.coupled e (dispatch f clock e rest) z a 0.0R d /\
    D.supported d (fun b -> match b with | Inl u -> Reg.tracks e f.profiles clock u | Inr _ -> False)}) =
  let s = F.control e z in let N.Drive id offered cap = a in
  Q.decide e.limits e.kernel (fst (fst z)).world (Q.replay e.limits s.base.log) a;
  let some_profile name : Lemma (P.dispatch (f.profiles name) e.kernel) = End.dispatch keys bs f clock tail () name in
  FStar.Classical.forall_intro some_profile;
  let Some pc = select f clock e.index s a in
  let native = T.step e.limits e.kernel (fst (fst z)) a in
  let evidence () : Lemma (exists (u:W.state e). native == D.Return (fst (fst u)) /\
    F.control e u == pc /\ snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u) =
    let witness = match Reg.command f.profiles clock id offered cap e.index s with
      | Some next -> Reg.reached e f.profiles clock z id offered cap next
      | None -> let Some key = Reg.alternate f.profiles f.hello clock id s.base in
        Reg.alternate_reached keys bs f clock tail () e z id offered cap key in
    introduce exists (u:W.state e). native == D.Return (fst (fst u)) /\ F.control e u == pc /\
      snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u with witness and () in
  evidence ();
  assert (dispatch f clock e rest s a == Oracle.Ret pc);
  let next = singleton (T.step e.limits e.kernel (fst (fst z)) a) in
  let u:W.state e = ((next,snd (fst z)),snd z) in
  exact e (dispatch f clock e rest) z u a;
  let d:D.dist (W.branch e) = D.Return (Inl u) in d

let normal (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (rest:CW.drive e) (norm:CW.normalized e rest) :
  CW.normalized e (dispatch f clock e rest) =
  fun s a db -> match select f clock e.index s a with
    | Some next -> assert (E.run (Oracle.Ret next) (C.step e) db == D.Return (E.Normal (next,db)))
    | None -> norm s a db

// A served drive only extends the public control record.
let served (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (rest:CW.drive e) (s:F.state) (a:N.action{CW.enabled e s a}) :
  Lemma (match select f clock e.index s a with
    | Some next -> dispatch f clock e rest s a == Oracle.Ret next /\ next.F.flights == s.F.flights
    | None -> dispatch f clock e rest s a == rest s a) = ()
