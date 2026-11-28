module Atlas.KeySchedule.ActiveAppControllerBudget

module Q = SSProve.QueryBound
module O = SSProve.Oracle
module D = SSProve.Distribution
module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveAppController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module Ch = Atlas.KeySchedule.ActiveAppCachedStartup
module Focus = Atlas.KeySchedule.ActiveFocusedStartup
module Game = Atlas.KeySchedule.ActivePairStartupGame
module Peer = Atlas.KeySchedule.ActiveAppPeerFlight
module L = Atlas.KeySchedule.ActiveAppRefreshLedger
module Ref = Atlas.KeySchedule.ActiveFocusedRefresh
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module FP = Atlas.KeySchedule.ActiveAppFlightPlan
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module R = Atlas.KeySchedule.ActiveAppWriterReplay
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module Sign = Atlas.KeySchedule.ActiveAppWriterSign
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Refusal = Atlas.KeySchedule.ActiveAppRefusalCommand
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module SZ = FStar.SizeT
module B = TLS13.Bytes

unfold type bounded (e:C.setup) (go:CW.drive e) (calls:nat) =
  s:F.state -> a:N.action{CW.enabled e s a} -> Lemma (Q.bounded (go s a) calls)

private let startup e policy p cfg s a :
  Lemma (Q.bounded (Ch.command e policy p cfg s a) 1) =
  let send = Game.send p cfg in let next = Ch.resume e s a in
  Focus.budget policy s.base.rng send 0;
  Q.bind (Focus.startup policy s.base.rng send) next 1 0

private let refresh (#a:Type0) policy h parse limit peer build ready room cap ticks (finish:L.resume a) :
  Lemma (Q.bounded (L.clocked policy h parse limit peer build ready room cap ticks finish) 11) =
  let done_ = finish (L.record_draw h true) in
  let next = L.on_draw h parse limit peer build ready room cap ticks finish in
  let each r pk aux : Lemma (Q.bounded (next r pk aux) 10) =
    Peer.route_budget parse limit (Atlas.KeySchedule.DH.encode peer)
      (fun out c s -> O.Ret (done_ out (Some (c,s)))) (fun out -> O.Ret (done_ out None))
      0 (Flight.finish build ready room cap ticks r pk) in
  FStar.Classical.forall_intro_3 each;
  Ref.budget (policy h 128) (O.Ret (finish (L.record_draw h false) Flight.failed None)) next 10

private let signed (#n:nat) input signer policy j s id offered cap ticks v (t:B.bytes{B.length t <= n}) :
  Lemma (Q.bounded (Sign.command #n input signer policy j s id offered cap ticks v t) 0) =
  let draw = Atlas.KeySchedule.ActiveCredentialProgram.signing_draw Atlas.KeySchedule.ActivePrefix.signing_nonces (policy s.base.rng 32) in
  let d = D.map (fun nonce -> Sign.observed j s id offered cap ticks v
    (Atlas.KeySchedule.ActiveSigningCall.observed signer (input t) nonce)) draw in
  Atlas.KeySchedule.ActiveTrafficFinished.no_calls #TLS.Core.request #TLS.Core.response d

let controller (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (calls:nat{calls >= 11}) (tail:bounded e rest calls) :
  bounded e (Fin.controller keys bs f clock expand limit e rest) calls =
  let rd = f.reader in let xs = Reg.leaves (Alias.directory bs) in
  let fin = Fin.dispatch pub clock rd xs f.protected.finished f.mac e rest in
  let finished : bounded e fin calls = fun s a -> match a with | N.Drive id offered cap ->
    (match Fin.locate pub clock rd xs f.protected.finished f.mac s id cap,F.lookup id s.flights with
     | Some out,Some v -> if Fin.authorized e.parse f.mac v then (
         Fin.budget e.index s id offered cap out; Q.monotone (Fin.command e.index s id offered cap out) 2 calls)
       else tail s a | _,_ -> tail s a) | _ -> tail s a in
  let at = R.locate pub clock rd xs n in
  let writes : bounded e (Write.dispatch f.protected expand at e fin) calls =
    fun s a -> match a with | N.Drive id offered cap ->
      (match at s id with | Some x -> (match Write.issue f.protected x.alg (expand x.alg) x.ticks x.msg e.index s id offered cap with
        | Some _ -> () | None -> finished s a) | None -> finished s a) | _ -> finished s a in
  let installs : bounded e (R.dispatch pub clock rd xs f.protected expand e fin) calls =
    fun s a -> match a with | N.Drive id _ _ -> (match R.install_at pub clock rd xs n s id with
      | Some _ -> () | None -> writes s a) | _ -> writes s a in
  let go = Sign.dispatch keys bs f clock expand e fin in
  let writer : bounded e go calls = fun s a -> match a with | N.Drive id offered cap ->
    (match snd (R.replay pub clock rd xs id s.base.log),F.lookup id s.flights with
     | Some img,Some v -> (match img.R.stage,v.F.progress with
       | R.Sign,F.Certificate t -> (match Server.by_leaf bs img.R.chain with | Some b ->
         if B.length t <= n then (
           signed f.protected.signing (keys.signer b.slot) f.policy e.index s id offered cap img.R.ticks v t;
           Q.monotone (Sign.command f.protected.signing (keys.signer b.slot) f.policy e.index s id offered cap img.R.ticks v t) 0 calls)
         else installs s a | None -> installs s a) | _,_ -> installs s a)
     | _,_ -> installs s a) | _ -> installs s a in
  let refused : bounded e (Refusal.fallback pub clock rd xs f.policy e go) calls = fun s a ->
    match a with | N.Drive id _ _ -> if not (Refusal.selected pub clock rd xs s id) then writer s a | _ -> writer s a in
  let ingress : bounded e (Refusal.dispatch pub clock rd xs f.hello f.policy limit e go) calls = fun s a ->
    match a with | N.Drive id offered cap ->
      (match I.prefix_tick pub clock rd e.index s id offered cap with | Some _ -> () | None ->
       if I.eligible_refresh pub clock rd xs s id then (match FP.select id s.base.arrivals with | Some p ->
         refresh f.policy s.base.rng e.parse limit p.pk (FP.build f.hello p.flight) (Flight.probe e.dh p.pk) (FP.room p.flight)
           cap p.ticks (F.finish e.index s id offered cap p.pk);
         Q.monotone (F.command e f.hello f.policy s id offered cap limit p) 11 calls | None -> refused s a)
       else refused s a) | _ -> refused s a in
  fun s a -> match a with | N.Drive id _ _ -> (match Client.fresh id s.base.log with
    | Some name -> if SZ.v clock > 0 then (
      let cfg = TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time in
      startup e f.policy f.p256 cfg s a; Q.monotone (Ch.command e f.policy f.p256 cfg s a) 1 calls)
      else ingress s a | None -> ingress s a) | _ -> ingress s a

module W = Atlas.KeySchedule.ActiveAppPrefixWalk
module Test = Atlas.KeySchedule.ActiveAppPrefixTest
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint

let program (#z:Type0) (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (calls:nat{calls >= 11}) (tail:bounded e rest calls)
  (m:W.model Ep.local F.state z{m.tick == CW.tick e (Fin.controller keys bs f clock expand limit e rest)})
  (a:N.adversary) (fuel:nat) (u:z) :
  Lemma (Q.bounded (Test.program m a CW.view fuel u) (fuel*calls)) =
  let drive = controller keys bs f clock expand limit e rest calls tail in
  let tick (pc:F.state) (act:N.action) : Lemma (Q.bounded (m.tick pc act) calls) =
    if CW.enabled e pc act then drive pc act in
  FStar.Classical.forall_intro_2 tick;
  Test.program_budget m a CW.view fuel calls u

module KT = Atlas.KeySchedule.ActiveAppClientKeyTurn
module CD = Atlas.KeySchedule.ActiveAppClientDispatch

// The client dispatchers (key installation, offer/DH) answer with a return,
// so the full replay drive keeps the controller's per-turn budget.
let dispatched (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (calls:nat{calls >= 11}) (tail:bounded e rest calls) :
  bounded e (KT.dispatch f.profiles clock e (CD.dispatch f clock e (Fin.controller keys bs f clock expand limit e rest))) calls =
  let inner = controller keys bs f clock expand limit e rest calls tail in
  fun s a -> match KT.select f.profiles clock e.index s a,CD.select f clock e.index s a with
    | Some _,_ | None,Some _ -> () | None,None -> inner s a

let drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (calls:nat{calls >= 11}) (tail:bounded e rest calls) :
  bounded e (if SZ.v clock > 0
    then KT.dispatch f.profiles clock e (CD.dispatch f clock e (Fin.controller keys bs f clock expand limit e rest))
    else Fin.controller keys bs f clock expand limit e rest) calls =
  fun s a -> if SZ.v clock > 0 then dispatched keys bs f clock expand limit e rest calls tail s a
    else controller keys bs f clock expand limit e rest calls tail s a

let tick (e:C.setup) (go:CW.drive e) (calls:nat) (u:bounded e go calls) (s:F.state) (a:N.action) :
  Lemma (Q.bounded (CW.tick e go s a) calls) =
  if CW.enabled e s a then u s a
