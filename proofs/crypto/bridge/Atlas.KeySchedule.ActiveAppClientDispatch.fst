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
module Origin = Atlas.KeySchedule.ActiveAppOriginWalk
module PT = Atlas.KeySchedule.ActiveAppClientPrimaryTurn

private let singleton (#s:Type0) (d:D.dist s{D.Return? d}) : x:s{d == D.Return x} =
  let D.Return x = d in x

private let returned (#a:Type0) (x:a) (p:a -> prop) :
  Lemma (requires p x) (ensures D.supported (D.Return x) p) = ()

private let exact (e:C.setup) (go:CW.drive e) (z u:W.state e)
  (a:N.action{CW.enabled e (F.control e z) a}) :
  Lemma (requires T.step e.limits e.kernel (fst (fst z)) a == D.Return (fst (fst u)) /\
    go (F.control e z) a == Oracle.Ret (F.control e u) /\ snd (fst u) == snd (fst z))
    (ensures G.coupled e go z a 0.0R (D.Return (Inl u))) = ()

let select (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (j:nat) (s:F.state) (act:N.action) =
  match act with | N.Drive id offered cap ->
    (match Reg.command f.profiles clock id offered cap j s with | Some next -> Some next | None ->
      match Reg.alternate f.profiles f.hello clock id s.base with
      | Some key -> Some (Turn.observed j s id offered cap (N.Output TLS13.Bytes.empty (if Some? key then N.Running else N.Failure)))
      | None -> match PT.primary f.profiles f.x clock id s.base with
        | None -> if Reg.refusal f.profiles clock id s.base
          then Some (Turn.observed j s id offered cap (N.Output TLS13.Bytes.empty N.Failure)) else None
        | Some ok ->
        Some (Turn.observed j s id offered cap (N.Output TLS13.Bytes.empty (if ok then N.Running else N.Failure))))
  | _ -> None

// A primary X25519 turn whose public probe disagrees with the client's
// native rejection bit diverges; that event is charged, not excluded.
let risk (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (z:W.state e) (act:N.action) : real =
  let s = F.control e z in
  match act with | N.Drive id offered cap ->
    (match Reg.command f.profiles clock id offered cap e.index s,Reg.alternate f.profiles f.hello clock id s.base with
     | None,None -> (match PT.primary f.profiles f.x clock id s.base with
       | Some ok -> if ok = PT.decided f.hello f.x (fst (fst z)).world id then 0.0R else 1.0R
       | None -> 0.0R)
     | _,_ -> 0.0R)
  | _ -> 0.0R

let dispatch (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (rest:CW.drive e) : CW.drive e =
  fun s a -> match select f clock e.index s a with | Some next -> Oracle.Ret next | None -> rest s a

private let primary_case (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (rest:CW.drive e)
  (z:W.state e{Reg.tracks e f.profiles clock z})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap) /\
    Reg.command f.profiles clock id offered cap e.index (F.control e z) == None /\
    Reg.alternate f.profiles f.hello clock id (F.control e z).base == None})
  (ok:bool{PT.primary f.profiles f.x clock id (F.control e z).base == Some ok}) :
  Tot (d:D.dist (W.branch e){G.coupled e (dispatch f clock e rest) z (N.Drive id offered cap)
      (risk f clock e z (N.Drive id offered cap)) d /\
    D.supported d (fun b -> match b with | Inl u -> Reg.tracks e f.profiles clock u | Inr _ -> True)}) =
  let s = F.control e z in let a = N.Drive id offered cap in
  Q.decide e.limits e.kernel (fst (fst z)).world (Q.replay e.limits s.base.log) a;
  let pc = Turn.observed e.index s id offered cap (N.Output TLS13.Bytes.empty (if ok then N.Running else N.Failure)) in
  assert (select f clock e.index s a == Some pc);
  assert (dispatch f clock e rest s a == Oracle.Ret pc);
  let native = T.step e.limits e.kernel (fst (fst z)) a in
  let bit = PT.decided f.hello f.x (fst (fst z)).world id in
  let evidence () : Lemma (exists (u:W.state e). native == D.Return (fst (fst u)) /\
    F.control e u == Turn.observed e.index s id offered cap (N.Output TLS13.Bytes.empty (if bit then N.Running else N.Failure)) /\
    snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u) =
    let witness = PT.reached keys bs f clock tail () e z id offered cap ok in
    introduce exists (u:W.state e). native == D.Return (fst (fst u)) /\
      F.control e u == Turn.observed e.index s id offered cap (N.Output TLS13.Bytes.empty (if bit then N.Running else N.Failure)) /\
      snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u with witness and () in
  evidence ();
  let next = singleton native in
  if ok = bit then (
    let u:W.state e = ((next,snd (fst z)),snd z) in
    exact e (dispatch f clock e rest) z u a;
    let d:D.dist (W.branch e) = D.Return (Inl u) in d)
  else (
    let db = snd (fst z) in
    assert (E.run (Oracle.Ret pc) (C.step e) db == D.Return (E.Normal (pc,db)));
    let apart:(x:Atlas.KeySchedule.ActiveAppPrefixWalk.boundary Ep.local F.state{
      Atlas.KeySchedule.ActiveAppScheduler.live (CW.inv e) (snd x)}) = (next,E.Normal (pc,db)) in
    assert (risk f clock e z a == 1.0R);
    let d:D.dist (W.branch e) = D.Return (Inr apart) in
    assert (D.probability d Inr? <=. 1.0R);
    let native_side (l:T.state Ep.local -> Tot real) :
      Lemma (D.expect d (fun b -> l (fst (Origin.boundary e b))) == D.expect native l) = () in
    let core_side (r:E.result (F.state & TLS.Components.state) -> Tot real) :
      Lemma (D.expect d (fun b -> r (snd (Origin.boundary e b))) ==
        D.expect (E.run (dispatch f clock e rest s a) (C.step e) db) r) = () in
    FStar.Classical.forall_intro native_side; FStar.Classical.forall_intro core_side;
    assert (G.coupled e (dispatch f clock e rest) z a (risk f clock e z a) d);
    returned (Inr apart <: W.branch e) (fun b -> match b with | Inl u -> Reg.tracks e f.profiles clock u | Inr _ -> True);
    d)

private let refusal_case (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (rest:CW.drive e)
  (z:W.state e{Reg.tracks e f.profiles clock z})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap) /\
    Reg.command f.profiles clock id offered cap e.index (F.control e z) == None /\
    Reg.alternate f.profiles f.hello clock id (F.control e z).base == None /\
    PT.primary f.profiles f.x clock id (F.control e z).base == None /\
    Reg.refusal f.profiles clock id (F.control e z).base}) :
  Tot (d:D.dist (W.branch e){G.coupled e (dispatch f clock e rest) z (N.Drive id offered cap)
      (risk f clock e z (N.Drive id offered cap)) d /\
    D.supported d (fun b -> match b with | Inl u -> Reg.tracks e f.profiles clock u | Inr _ -> True)}) =
  let s = F.control e z in let a = N.Drive id offered cap in
  Q.decide e.limits e.kernel (fst (fst z)).world (Q.replay e.limits s.base.log) a;
  let pc = Turn.observed e.index s id offered cap (N.Output TLS13.Bytes.empty N.Failure) in
  assert (select f clock e.index s a == Some pc);
  assert (dispatch f clock e rest s a == Oracle.Ret pc);
  let native = T.step e.limits e.kernel (fst (fst z)) a in
  let evidence () : Lemma (exists (u:W.state e). native == D.Return (fst (fst u)) /\
    F.control e u == pc /\ snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u) =
    let witness = Reg.refusal_reached keys bs f clock tail () e z id offered cap in
    introduce exists (u:W.state e). native == D.Return (fst (fst u)) /\ F.control e u == pc /\
      snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u with witness and () in
  evidence ();
  let next = singleton native in
  let u:W.state e = ((next,snd (fst z)),snd z) in
  exact e (dispatch f clock e rest) z u a;
  let d:D.dist (W.branch e) = D.Return (Inl u) in d

let selected (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (rest:CW.drive e)
  (z:W.state e{Reg.tracks e f.profiles clock z})
  (a:N.action{CW.enabled e (F.control e z) a /\ Some? (select f clock e.index (F.control e z) a)}) :
  Tot (d:D.dist (W.branch e){G.coupled e (dispatch f clock e rest) z a (risk f clock e z a) d /\
    D.supported d (fun b -> match b with | Inl u -> Reg.tracks e f.profiles clock u | Inr _ -> True)}) =
  let s = F.control e z in let N.Drive id offered cap = a in
  match Reg.command f.profiles clock id offered cap e.index s,Reg.alternate f.profiles f.hello clock id s.base with
  | None,None -> (match PT.primary f.profiles f.x clock id s.base with
    | Some ok -> primary_case keys bs f clock tail () e rest z id offered cap ok
    | None -> refusal_case keys bs f clock tail () e rest z id offered cap)
  | _,_ ->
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
    | Some next -> dispatch f clock e rest s a == Oracle.Ret next /\ next.F.flights == s.F.flights /\
      next.F.base.C.offers == s.F.base.C.offers
    | None -> dispatch f clock e rest s a == rest s a) = ()

// The charged X25519 event is empty for every share in the curve class
// when the client holds its sampled scalar.
let quiet_risk (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (_:unit{Atlas.KeySchedule.X25519.realizes f.x}) (clock:SZ.t{SZ.v clock > 0}) (e:C.setup)
  (z:W.state e{Reg.tracks e f.profiles clock z}) (id offered cap:nat) (pk:TLS13.Crypto.Spec.x25519_public) :
  Lemma (requires PT.peer f.profiles clock id (F.control e z).base == Some pk /\
    Atlas.KeySchedule.X25519CurveGuard.classified pk)
    (ensures risk f clock e z (N.Drive id offered cap) == 0.0R) =
  PT.agrees f () e clock z id pk

// Under the curve fact `scalar_blind`, the X25519 mismatch is never charged:
// every registered client holds its sampled scalar, and rejection does not
// depend on it.
let no_risk (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (_:unit{Atlas.KeySchedule.X25519.realizes f.x}) (clock:SZ.t{SZ.v clock > 0}) (e:C.setup)
  (z:W.state e{Reg.tracks e f.profiles clock z}) (a:N.action) :
  Lemma (requires Atlas.KeySchedule.X25519CurveGuard.scalar_blind)
    (ensures risk f clock e z a == 0.0R) =
  match a with
  | N.Drive id offered cap ->
    (match PT.peer f.profiles clock id (F.control e z).base with
     | Some pk -> PT.blind f () e clock z id pk
     | None -> ())
  | _ -> ()
