module Atlas.KeySchedule.ActiveAppControllerUnread

// The concrete handshake drive never asks Core for the output of a sealed
// (SHA256 CAT/SAT) handle. Mirrors ActiveAppControllerBudget layer by layer:
// key-schedule plans only Extract/Expand, startups and refreshes only
// Generate, the peer flight reads only the handshake secrets (SHT/CHT), and
// every other leaf is a return or a sample.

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
module KT = Atlas.KeySchedule.ActiveAppClientKeyTurn
module CD = Atlas.KeySchedule.ActiveAppClientDispatch
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module Unread = Atlas.KeySchedule.ActiveAppUnread
module Plan = Atlas.KeySchedule.Plan
module NP = Atlas.KeySchedule.NoPSKExecution
module Ad = Atlas.KeySchedule.Adaptive
module Core = TLS.Core
module H = TLS.Handles
module SZ = FStar.SizeT
module B = TLS13.Bytes

unfold type unread_drive (e:C.setup) (go:CW.drive e) =
  s:F.state -> a:N.action{CW.enabled e s a} -> Lemma (Test.unread (go s a))

type code (a:Type0) = O.code Core.request Core.response a

private let generate () : Lemma (Test.allowed (Core.Generate Atlas.KeySchedule.DH.group_id) == true) = ()

// ---- Startup: one Generate between samples.
private let startup_unread (#b:Type0) (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (h:Focus.hist) (k:Focus.next b) :
  Lemma (requires forall r pk aux. Test.unread (k r pk aux)) (ensures Test.unread (Focus.startup policy h k)) =
  let one (r:Focus.draw) : Lemma (Test.unread (Focus.second policy h k r)) =
    let hs = Focus.extend h (Some? r) in
    let each (pk:option nat) : Lemma (Test.unread (Focus.third policy hs k r pk)) =
      let d = Focus.coins policy (Focus.extend hs (Some? pk)) in
      Unread.sample d; Unread.bind (O.sample d) (k r pk) in
    each None;
    FStar.Classical.forall_intro (fun v -> each (Some v));
    assert (forall v. Test.unread (Focus.generated policy hs k r v));
    Unread.call (Core.Generate Atlas.KeySchedule.DH.group_id) (Focus.generated policy hs k r);
    generate () in
  FStar.Classical.forall_intro one;
  Unread.sample (Focus.coins policy h);
  Unread.bind (O.sample (Focus.coins policy h)) (Focus.second policy h k)

private let startup e policy p cfg s a : Lemma (Test.unread (Ch.command e policy p cfg s a)) =
  startup_unread policy s.F.base.rng (Game.send p cfg);
  Unread.bind (Focus.startup policy s.F.base.rng (Game.send p cfg)) (Ch.resume e s a)

// ---- Refresh: a Generate between samples, then the peer flight.
private let refresh_unread (#b:Type0) (w:D.weight) (fail:code b) (k:Ref.next b) :
  Lemma (requires Test.unread fail /\ (forall r pk aux. Test.unread (k r pk aux)))
    (ensures Test.unread (Ref.refresh w fail k)) =
  Unread.sample (Atlas.KeySchedule.Entropy.sample 32);
  Unread.sample (Atlas.KeySchedule.Entropy.sample 64);
  let one (r:Ref.nonce) : Lemma (Test.unread (Ref.fresh k r)) =
    let each (pk:nat) : Lemma (Test.unread (Ref.tail k r pk)) =
      Unread.bind (O.sample (Atlas.KeySchedule.Entropy.sample 64)) (k r pk) in
    FStar.Classical.forall_intro each;
    Unread.call (Core.Generate Atlas.KeySchedule.DH.group_id) (Ref.tail k r);
    generate () in
  FStar.Classical.forall_intro one;
  Unread.bind (O.sample (Atlas.KeySchedule.Entropy.sample 32)) (Ref.fresh k)

// The peer flight reads the handshake traffic secrets, which are never sealed.
private let handshake_names (x y:nat) (t:TLS.Types.bytes) :
  Lemma (let r = NP.make_nodes x y t t in
    Test.allowed (Core.GetOutput (Plan.address r.NP.client_handshake)) == true /\
    Test.allowed (Core.GetOutput (Plan.address r.NP.server_handshake)) == true) =
  assert_norm (H.name_of (Plan.address (NP.make_nodes x y t t).NP.client_handshake) == TLS.Types.CHT);
  assert_norm (H.name_of (Plan.address (NP.make_nodes x y t t).NP.server_handshake) == TLS.Types.SHT)

private let route_unread (#a:Type0) (parse:TLS.Check.transcript) (limit x:nat) (k:Peer.resume a)
  (other:Flight.receipt -> code a) (out:Flight.receipt) :
  Lemma (requires (forall out c s. Test.unread (k out c s)) /\ (forall out. Test.unread (other out)))
    (ensures Test.unread (Peer.route parse limit x k other out)) =
  match out.Flight.issued with | None -> () | Some (y,raw) ->
  let t = Atlas.KeySchedule.Encoding.from_bytes raw in
  if B.length raw <= limit && Atlas.KeySchedule.ActivePairPrivateGenerate.matches parse x y t then (
    let r = NP.make_nodes x y t t in let cont = k out in
    handshake_names x y t;
    let one (c:Ad.answer) : Lemma (Test.unread (Peer.second r cont c)) =
      Unread.call (Core.GetOutput (Plan.address r.NP.server_handshake)) (cont c) in
    FStar.Classical.forall_intro one;
    Unread.call (Core.GetOutput (Plan.address r.NP.client_handshake)) (Peer.second r cont);
    let each (u:unit) : Lemma (Test.unread (Peer.reads r cont u)) = () in
    FStar.Classical.forall_intro each;
    Unread.plan (Ad.handshake_commands r);
    let mid (hd:H.handle) : Lemma (Test.unread (Peer.derived r cont hd)) =
      Unread.bind (Plan.program (Ad.handshake_commands r)) (Peer.reads r cont) in
    FStar.Classical.forall_intro mid;
    Unread.call (Core.Combine y x) (Peer.derived r cont))
  else ()

private let clocked (#a:Type0) policy h parse limit peer build ready room cap ticks (finish:L.resume a) :
  Lemma (Test.unread (L.clocked #a policy h parse limit peer build ready room cap ticks finish)) =
  let done_ = finish (L.record_draw h true) in
  let next = L.on_draw h parse limit peer build ready room cap ticks finish in
  let each r pk aux : Lemma (Test.unread (next r pk aux)) =
    route_unread parse limit (Atlas.KeySchedule.DH.encode peer)
      (fun out c s -> O.Ret (done_ out (Some (c,s)))) (fun out -> O.Ret (done_ out None))
      (Flight.finish build ready room cap ticks r pk) in
  FStar.Classical.forall_intro_3 each;
  refresh_unread (policy h 128) (O.Ret (finish (L.record_draw h false) Flight.failed None)) next

private let signed (#n:nat) input signer policy j s id offered cap ticks v (t:B.bytes{B.length t <= n}) :
  Lemma (Test.unread (Sign.command #n input signer policy j s id offered cap ticks v t)) =
  let draw = Atlas.KeySchedule.ActiveCredentialProgram.signing_draw Atlas.KeySchedule.ActivePrefix.signing_nonces (policy s.F.base.rng 32) in
  let d = D.map (fun nonce -> Sign.observed j s id offered cap ticks v
    (Atlas.KeySchedule.ActiveSigningCall.observed signer (input t) nonce)) draw in
  Unread.sample d

private let observed_ret (index:nat) (pc:F.state) (id offered cap:nat) (through:B.bytes) (r:N.reply) (_:unit) :
  Atlas.KeySchedule.ActiveAppScheduler.code F.state = O.Ret (Fin.observed index pc id offered cap through r)

private let finished_command (index:nat) (pc:F.state) (id offered cap:nat) (out:Fin.output) :
  Lemma (Test.unread (Fin.command index pc id offered cap out)) =
  Unread.plan out.Fin.ops;
  Unread.bind (Plan.program out.Fin.ops) (observed_ret index pc id offered cap out.Fin.through out.Fin.reply);
  assert (Fin.command index pc id offered cap out ==
    O.bind (Plan.program out.Fin.ops) (observed_ret index pc id offered cap out.Fin.through out.Fin.reply))
    by (FStar.Tactics.norm [delta_only [`%Fin.command; `%observed_ret]; zeta; iota]; FStar.Tactics.trefl ())

// ---- The controller, layer by layer (cf. ActiveAppControllerBudget.controller).
let controller (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (tail:unread_drive e rest) :
  unread_drive e (Fin.controller keys bs f clock expand limit e rest) =
  let rd = f.reader in let xs = Reg.leaves (Alias.directory bs) in
  let fin = Fin.dispatch pub clock rd xs f.protected.finished f.mac e rest in
  let finished : unread_drive e fin = fun s a -> match a with | N.Drive id offered cap ->
    (match Fin.locate pub clock rd xs f.protected.finished f.mac s id cap,F.lookup id s.flights with
     | Some out,Some v -> if Fin.authorized e.parse f.mac v then finished_command e.index s id offered cap out
       else tail s a | _,_ -> tail s a) | _ -> tail s a in
  let at = R.locate pub clock rd xs n in
  let writes : unread_drive e (Write.dispatch f.protected expand at e fin) =
    fun s a -> match a with | N.Drive id offered cap ->
      (match at s id with | Some x -> (match Write.issue f.protected x.alg (expand x.alg) x.ticks x.msg e.index s id offered cap with
        | Some _ -> () | None -> finished s a) | None -> finished s a) | _ -> finished s a in
  let installs : unread_drive e (R.dispatch pub clock rd xs f.protected expand e fin) =
    fun s a -> match a with | N.Drive id _ _ -> (match R.install_at pub clock rd xs n s id with
      | Some _ -> () | None -> writes s a) | _ -> writes s a in
  let go = Sign.dispatch keys bs f clock expand e fin in
  let writer : unread_drive e go = fun s a -> match a with | N.Drive id offered cap ->
    (match snd (R.replay pub clock rd xs id s.base.log),F.lookup id s.flights with
     | Some img,Some v -> (match img.R.stage,v.F.progress with
       | R.Sign,F.Certificate t -> (match Server.by_leaf bs img.R.chain with | Some b ->
         if B.length t <= n then
           signed f.protected.signing (keys.signer b.slot) f.policy e.index s id offered cap img.R.ticks v t
         else installs s a | None -> installs s a) | _,_ -> installs s a)
     | _,_ -> installs s a) | _ -> installs s a in
  let refused : unread_drive e (Refusal.fallback pub clock rd xs f.policy e go) = fun s a ->
    match a with | N.Drive id _ _ -> if not (Refusal.selected pub clock rd xs s id) then writer s a | _ -> writer s a in
  let ingress : unread_drive e (Refusal.dispatch pub clock rd xs f.hello f.policy limit e go) = fun s a ->
    match a with | N.Drive id offered cap ->
      (match I.prefix_tick pub clock rd e.index s id offered cap with | Some _ -> () | None ->
       if I.eligible_refresh pub clock rd xs s id then (match FP.select id s.base.arrivals with | Some p ->
         clocked f.policy s.base.rng e.parse limit p.pk (FP.build f.hello p.flight) (Flight.probe e.dh p.pk) (FP.room p.flight)
           cap p.ticks (F.finish e.index s id offered cap p.pk) | None -> refused s a)
       else refused s a) | _ -> refused s a in
  fun s a -> match a with | N.Drive id _ _ -> (match Client.fresh id s.base.log with
    | Some name -> if SZ.v clock > 0 then (
      let cfg = TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time in
      startup e f.policy f.p256 cfg s a)
      else ingress s a | None -> ingress s a) | _ -> ingress s a

// ---- The full drive: client key turns and client dispatch only return.
let dispatched (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (tail:unread_drive e rest) :
  unread_drive e (KT.dispatch f.profiles clock e (CD.dispatch f clock e (Fin.controller keys bs f clock expand limit e rest))) =
  let inner = controller keys bs f clock expand limit e rest tail in
  fun s a -> match KT.select f.profiles clock e.index s a,CD.select f clock e.index s a with
    | Some _,_ | None,Some _ -> () | None,None -> inner s a

let drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (tail:unread_drive e rest) :
  unread_drive e (if SZ.v clock > 0
    then KT.dispatch f.profiles clock e (CD.dispatch f clock e (Fin.controller keys bs f clock expand limit e rest))
    else Fin.controller keys bs f clock expand limit e rest) =
  fun s a -> if SZ.v clock > 0 then dispatched keys bs f clock expand limit e rest tail s a
    else controller keys bs f clock expand limit e rest tail s a

// ---- Disabled actions run the administrative turn, which is a return.
let administrative (e:C.setup) (s:F.state) (a:N.action) : Lemma (Test.unread (F.administrative e s a)) =
  assert (Test.unread (F.administrative e s a)) by (
    FStar.Tactics.norm [delta_only [`%F.administrative; `%C.admin; `%Atlas.KeySchedule.ActiveAppQuiet.administrative;
      `%Atlas.KeySchedule.ActiveAppQuiet.program; `%O.bind; `%Test.unread]; zeta; iota; primops];
    FStar.Tactics.smt ())

let tick (e:C.setup) (go:CW.drive e) (u:unread_drive e go) (s:F.state) (a:N.action) :
  Lemma (Test.unread (CW.tick e go s a)) =
  if CW.enabled e s a then u s a else administrative e s a
