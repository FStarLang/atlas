module Atlas.KeySchedule.ActiveAppPresenceKeeps

// Server slot presence (`ActiveAppServerPresence.hold`) is kept by every
// layer of the replay controller: each Core run of a turn from a state that
// holds it ends, on every Normal outcome, in a state that holds it. The only
// premise is the static routing of refresh flights (`L.routes`).

module L = Atlas.KeySchedule.ActiveAppPresenceLeaves
module SP = Atlas.KeySchedule.ActiveAppServerPresence
module R = Atlas.KeySchedule.ActiveAppWriterReplay
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module Sign = Atlas.KeySchedule.ActiveAppWriterSign
module Ref = Atlas.KeySchedule.ActiveAppRefusalCommand
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module Cmd = Atlas.KeySchedule.ActiveAppDispatchNormal
module FP = Atlas.KeySchedule.ActiveAppFlightPlan
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Registry = Atlas.KeySchedule.ActiveRefreshInterpreter
module Reader = Atlas.KeySchedule.ActiveServerHelloIngress
module N = Atlas.KeySchedule.ActiveHandshake
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module H = SSProve.Hoare
module Core = TLS.Core
module DB = TLS.Components
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1 --z3rlimit 40"

let keeps (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (e:C.setup)
  (c:L.code F.state) (db:DB.state) : prop =
  D.supported (E.run c (C.step e) db) (H.outcome (fun v (_:DB.state) -> L.holds pub clock rd xs v))

let of_rets (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (e:C.setup)
  (c:L.code F.state) (db:DB.state) :
  Lemma (requires L.rets (L.holds pub clock rd xs) c) (ensures keeps pub clock rd xs e c db) =
  L.rets_run (L.holds pub clock rd xs) c (C.step e) db

let of_ret (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (e:C.setup)
  (v:F.state) (db:DB.state) :
  Lemma (requires SP.hold pub clock rd xs v) (ensures keeps pub clock rd xs e (O.Ret v) db) =
  L.rets_ret (L.holds pub clock rd xs) v; of_rets pub clock rd xs e (O.Ret v) db

// The refresh premise at a turn: a gated session's selected flight routes.
let refreshing (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (e:C.setup)
  (codec:Atlas.KeySchedule.ActiveClassicalFlight.functions) (limit:nat) (s:F.state) (a:N.action) : prop =
  match a with
  | N.Drive id offered cap -> I.eligible_refresh pub clock rd xs s id ==>
    (match FP.select id s.F.base.C.arrivals with | None -> True | Some p ->
      L.routes e codec xs limit cap (Some?.v (I.replay pub clock rd id s.F.base.C.log)) p)
  | _ -> True

let write (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (f:Server.tools n) (expand:Write.expansions) (e:C.setup) (rest:CW.drive e)
  (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires SP.hold pub clock rd xs s /\ keeps pub clock rd xs e (rest s a) db)
    (ensures keeps pub clock rd xs e (Write.dispatch f expand (R.locate pub clock rd xs n) e rest s a) db) =
  match a with
  | N.Drive id offered cap ->
    L.written pub clock rd xs n f expand e.C.index s id offered cap;
    (match R.locate pub clock rd xs n s id with | None -> () | Some x ->
      match Write.issue f x.Write.alg (expand x.Write.alg) x.Write.ticks x.Write.msg e.C.index s id offered cap with
      | Some t -> of_ret pub clock rd xs e t db | None -> ())
  | _ -> ()

let writer (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (f:Server.tools n) (expand:Write.expansions) (e:C.setup) (rest:CW.drive e)
  (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires SP.hold pub clock rd xs s /\ keeps pub clock rd xs e (rest s a) db)
    (ensures keeps pub clock rd xs e (R.dispatch pub clock rd xs f expand e rest s a) db) =
  write pub clock rd xs f expand e rest s a db;
  match a with
  | N.Drive id offered cap ->
    (match R.install_at pub clock rd xs n s id with
     | Some img -> L.install pub clock rd xs n e.C.index s id offered cap;
       of_ret pub clock rd xs e (R.observe e.C.index s id offered cap img.R.ticks) db
     | None -> ())
  | _ -> ()

let signer (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (e:C.setup) (rest:CW.drive e) (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires (let xs = Registry.leaves (Alias.directory bs) in
      SP.hold pub clock f.End.reader xs s /\ keeps pub clock f.End.reader xs e (rest s a) db))
    (ensures keeps pub clock f.End.reader (Registry.leaves (Alias.directory bs)) e (Sign.dispatch keys bs f clock expand e rest s a) db) =
  let xs = Registry.leaves (Alias.directory bs) in let rd = f.End.reader in
  writer pub clock rd xs f.End.protected expand e rest s a db;
  match a with
  | N.Drive id offered cap ->
    (match snd (R.replay pub clock rd xs id s.F.base.C.log),F.lookup id s.F.flights with
     | Some img,Some slot -> (match img.R.stage,slot.F.progress with
       | R.Sign,F.Certificate t ->
         (match Server.by_leaf bs img.R.chain with | Some b -> if TLS13.Bytes.length t <= n then begin
           L.signing pub clock rd xs f.End.protected.Server.signing (keys.Prov.signer b.Alias.slot) f.End.policy
             e.C.index s id offered cap img slot t;
           of_rets pub clock rd xs e (Sign.command f.End.protected.Server.signing (keys.Prov.signer b.Alias.slot) f.End.policy
             e.C.index s id offered cap img.R.ticks slot t) db end
          | None -> ())
       | _,_ -> ())
     | _,_ -> ())
  | _ -> ()

module Refusal = Atlas.KeySchedule.ActiveAppRefusalCommand
module Config = TLS13.Impl.ConnectionState.Repr

let ingress (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (codec:Atlas.KeySchedule.ActiveClassicalFlight.functions) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires SP.hold pub clock rd xs s /\ refreshing pub clock rd xs e codec limit s a /\
      keeps pub clock rd xs e (rest s a) db)
    (ensures keeps pub clock rd xs e (Refusal.dispatch pub clock rd xs codec policy limit e rest s a) db) =
  match a with
  | N.Drive id offered cap ->
    L.prefix pub clock rd xs e.C.index s id offered cap;
    (match I.prefix_tick pub clock rd e.C.index s id offered cap with
     | Some u -> of_ret pub clock rd xs e u db
     | None ->
       if Refusal.selected pub clock rd xs s id then begin
         L.refusal pub clock rd xs policy e.C.index s id offered cap;
         of_rets pub clock rd xs e (Refusal.command policy e.C.index s id offered cap) db end;
       if I.eligible_refresh pub clock rd xs s id then
         (match FP.select id s.F.base.C.arrivals with | None -> () | Some p ->
           L.refresh pub clock rd xs e codec policy s id offered cap limit p db))
  | _ -> ()

let client (pub:N.public_setup) (time clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (codec:Atlas.KeySchedule.ActiveClassicalFlight.functions) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (limit:nat) (e:C.setup) (rest:CW.drive e)
  (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires SP.hold pub clock rd xs s /\ refreshing pub clock rd xs e codec limit s a /\
      keeps pub clock rd xs e (rest s a) db)
    (ensures keeps pub clock rd xs e (Client.dispatch pub time clock rd xs codec policy p limit e rest s a) db) =
  ingress pub clock rd xs codec policy limit e rest s a db;
  match a with
  | N.Drive id offered cap ->
    (match Client.fresh id s.F.base.C.log with
     | Some name -> if SZ.v clock > 0 then begin
         let cfg = Config.configured_connection_config name pub.N.trust_anchors time in
         L.startup pub clock rd xs e policy p cfg s id offered cap;
         of_rets pub clock rd xs e (Atlas.KeySchedule.ActiveAppCachedStartup.command e policy p cfg s a) db end
     | None -> ())
  | _ -> ()

let command (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires (let xs = Registry.leaves (Alias.directory bs) in
      SP.hold pub clock f.End.reader xs s /\ refreshing pub clock f.End.reader xs e f.End.hello limit s a /\
      keeps pub clock f.End.reader xs e (rest s a) db))
    (ensures keeps pub clock f.End.reader (Registry.leaves (Alias.directory bs)) e (Cmd.dispatch keys bs f clock expand limit e rest s a) db) =
  let xs = Registry.leaves (Alias.directory bs) in
  signer keys bs f clock expand e rest s a db;
  client pub time clock f.End.reader xs f.End.hello f.End.policy f.End.p256 limit e (Sign.dispatch keys bs f clock expand e rest) s a db

let finish (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (codec:Atlas.KeySchedule.ActiveProductionLaw.functions n) (mac:Atlas.KeySchedule.Finished.builder)
  (e:C.setup) (rest:CW.drive e) (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires SP.hold pub clock rd xs s /\ keeps pub clock rd xs e (rest s a) db)
    (ensures keeps pub clock rd xs e (Fin.dispatch pub clock rd xs codec mac e rest s a) db) =
  match a with
  | N.Drive id offered cap ->
    L.finished pub clock rd xs codec mac e.C.index s id offered cap;
    (match Fin.locate pub clock rd xs codec mac s id cap with
     | Some out -> of_rets pub clock rd xs e (Fin.command e.C.index s id offered cap out) db
     | None -> ())
  | _ -> ()

let finisher (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires (let xs = Registry.leaves (Alias.directory bs) in
      SP.hold pub clock f.End.reader xs s /\ refreshing pub clock f.End.reader xs e f.End.hello limit s a /\
      keeps pub clock f.End.reader xs e (rest s a) db))
    (ensures keeps pub clock f.End.reader (Registry.leaves (Alias.directory bs)) e (Fin.controller keys bs f clock expand limit e rest s a) db) =
  let xs = Registry.leaves (Alias.directory bs) in
  finish pub clock f.End.reader xs f.End.protected.Server.finished f.End.mac e rest s a db;
  command keys bs f clock expand limit e
    (Fin.dispatch pub clock f.End.reader xs f.End.protected.Server.finished f.End.mac e rest) s a db

module RW = Atlas.KeySchedule.ActiveAppReplayWalk
module TD = Atlas.KeySchedule.ActiveAppServerTailDispatch
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module RS = Atlas.KeySchedule.ActiveAppReadSim
module CD = Atlas.KeySchedule.ActiveAppClientDispatch
module KT = Atlas.KeySchedule.ActiveAppClientKeyTurn
module RT = Atlas.KeySchedule.ActiveAppClientReadTurn
module MT = Atlas.KeySchedule.ActiveAppClientMissTurn

let clients (#pb:N.public_setup) (#time:SZ.t) (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader)
  (xs:list Registry.leaf) (rt:RS.tools) (f:End.parameters pb time n) (k:SZ.t{SZ.v k > 0}) (e:C.setup)
  (go:CW.drive e) (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires SP.hold pub clock rd xs s /\ keeps pub clock rd xs e (go s a) db)
    (ensures keeps pub clock rd xs e (RT.dispatch rt f k e (MT.dispatch rt f k e (KT.dispatch f.End.profiles k e (CD.dispatch f k e go))) s a) db) =
  let d = e.C.kernel.N.credentials in let j = e.C.index in
  L.offer_turn pub clock rd xs f k j s a;
  L.key_turn pub clock rd xs f.End.profiles k j s a;
  L.miss_turn pub clock rd xs rt f k e.C.parse d j s a;
  L.read_turn pub clock rd xs rt f k d j s a;
  (match CD.select f k j s a with Some u -> of_ret pub clock rd xs e u db | None -> ());
  (match KT.select f.End.profiles k j s a with Some u -> of_ret pub clock rd xs e u db | None -> ());
  (match MT.select rt f k e.C.parse d j s a with Some cmd -> of_rets pub clock rd xs e cmd db | None -> ());
  (match RT.select rt f k d j s a with Some u -> of_ret pub clock rd xs e u db | None -> ())

let walk (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (rt:RS.tools) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires (let xs = Registry.leaves (Alias.directory bs) in
      SP.hold pub clock f.End.reader xs s /\ refreshing pub clock f.End.reader xs e f.End.hello limit s a /\
      keeps pub clock f.End.reader xs e (rest s a) db))
    (ensures keeps pub clock f.End.reader (Registry.leaves (Alias.directory bs)) e (RW.controller keys bs f clock rt expand limit e rest s a) db) =
  let xs = Registry.leaves (Alias.directory bs) in
  finisher keys bs f clock expand limit e rest s a db;
  if SZ.v clock > 0 then
    clients pub clock f.End.reader xs rt f clock e (Fin.controller keys bs f clock expand limit e rest) s a db

let fallback (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (e:C.setup)
  (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires SP.hold pub clock f.End.reader (Registry.leaves (Alias.directory bs)) s)
    (ensures keeps pub clock f.End.reader (Registry.leaves (Alias.directory bs)) e (TD.fallback keys bs f clock sh e s a) db) =
  let xs = Registry.leaves (Alias.directory bs) in
  L.tail pub clock f.End.reader xs sh f.End.mac e.C.index s a;
  of_ret pub clock f.End.reader xs e s db;
  match TD.select pub clock f.End.reader xs sh f.End.mac e.C.index s a with
  | Some u -> of_ret pub clock f.End.reader xs e u db | None -> ()

// Every turn of the tail-dispatched replay controller (`ActiveAppReplayApart.controller`) keeps server slot presence.
let controller (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (rt:RS.tools)
  (expand:Write.expansions) (limit:nat) (e:C.setup) (s:F.state) (a:N.action{CW.enabled e s a}) (db:DB.state) :
  Lemma (requires (let xs = Registry.leaves (Alias.directory bs) in
      SP.hold pub clock f.End.reader xs s /\ refreshing pub clock f.End.reader xs e f.End.hello limit s a))
    (ensures keeps pub clock f.End.reader (Registry.leaves (Alias.directory bs)) e (RW.controller keys bs f clock rt expand limit e (TD.fallback keys bs f clock sh e) s a) db) =
  fallback keys bs f clock sh e s a db;
  walk keys bs f clock rt expand limit e (TD.fallback keys bs f clock sh e) s a db

module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module Origin = Atlas.KeySchedule.ActiveAppOriginWalk

let post (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (r:E.result (F.state & DB.state)) : prop =
  match r with | E.Win -> True | E.Normal (v,_) -> SP.hold pub clock rd xs v == true

let keeps_post (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (e:C.setup)
  (c:L.code F.state) (db:DB.state) :
  Lemma (requires keeps pub clock rd xs e c db) (ensures D.supported (E.run c (C.step e) db) (post pub clock rd xs)) =
  D.supported_mono (E.run c (C.step e) db) (H.outcome (fun v (_:DB.state) -> L.holds pub clock rd xs v)) (post pub clock rd xs)

// The `held` obligation of the backed walk, for a domain whose control
// invariant is slot presence.
let controller_held (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (rt:RS.tools)
  (expand:Write.expansions) (limit:nat) (e:C.setup)
  (dom:BW.domain e{forall u. dom.BW.hold u == SP.hold pub clock f.End.reader (Registry.leaves (Alias.directory bs)) u})
  (z:Origin.state e) (a:N.action{CW.enabled e (F.control e z) a}) :
  Lemma (requires SP.hold pub clock f.End.reader (Registry.leaves (Alias.directory bs)) (F.control e z) /\
      refreshing pub clock f.End.reader (Registry.leaves (Alias.directory bs)) e f.End.hello limit (F.control e z) a)
    (ensures BW.held e dom (RW.controller keys bs f clock rt expand limit e (TD.fallback keys bs f clock sh e)) z a) =
  let s = F.control e z in let db = snd (fst z) in
  let c = RW.controller keys bs f clock rt expand limit e (TD.fallback keys bs f clock sh e) s a in
  controller keys bs f clock sh rt expand limit e s a db;
  keeps_post pub clock f.End.reader (Registry.leaves (Alias.directory bs)) e c db;
  let xs = Registry.leaves (Alias.directory bs) in
  let q = H.outcome (fun s (_:DB.state) -> dom.BW.hold s == true) in
  let each (x:E.result (F.state & DB.state)) : Lemma (post pub clock f.End.reader xs x ==> q x) =
    match x with | E.Win -> () | E.Normal (v,_) -> assert (dom.BW.hold v == SP.hold pub clock f.End.reader xs v) in
  Classical.forall_intro each;
  D.supported_mono (E.run c (C.step e) db) (post pub clock f.End.reader xs) q
