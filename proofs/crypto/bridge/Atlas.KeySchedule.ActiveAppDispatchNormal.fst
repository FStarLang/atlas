module Atlas.KeySchedule.ActiveAppDispatchNormal

open FStar.Real
module C = Atlas.KeySchedule.ActiveAppController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module Sch = Atlas.KeySchedule.ActiveAppScheduler
module Store = Atlas.KeySchedule.ActiveSharedSchedule
module H = SSProve.Hoare
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module DB = TLS.Components
module DH = Atlas.KeySchedule.DH
module Ch = Atlas.KeySchedule.ActiveAppCachedStartup
module Start = Atlas.KeySchedule.ActiveClientStart
module Shared = Atlas.KeySchedule.ActiveSharedStartup
module Game = Atlas.KeySchedule.ActivePairStartupGame
module Focus = Atlas.KeySchedule.ActiveFocusedStartup
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module N = Atlas.KeySchedule.ActiveHandshake
module RNG = Atlas.KeySchedule.RandomTrace
module PC = Atlas.KeySchedule.ClientHelloSampling
module CS = TLS13.Spec.StateMachine
module Ext = TLS.StateExtension

let live (e:C.setup) (cmd:Sch.code F.state) (db:DB.state{C.checked e.pr C.start db}) :
  Lemma (D.supported (E.run cmd (C.step e) db) (Sch.live (CW.inv e))) =
  let dh = DH.completion e.dh in let d = E.run cmd (C.step e) db in
  H.invariant cmd (C.step e) (Store.valid e.pr) (Store.checked e.pr e.parse dh) db;
  H.sound cmd (C.step e) (fun _ after -> Store.valid e.pr after) db;
  Store.suffix e.pr e.parse dh db cmd;
  let valid = H.outcome #F.state (fun _ after -> Store.valid e.pr after) in
  let extends = H.outcome #F.state (fun _ after -> Ext.extends db after) in
  let each (out:E.result (F.state & DB.state)) : Lemma (valid out /\ extends out ==> Sch.live (CW.inv e) out) =
    if valid out && extends out then match out with | E.Win -> () | E.Normal (_,after) -> C.rooted db after in
  FStar.Classical.forall_intro each; D.supported_conj d valid extends;
  D.supported_mono d (fun out -> valid out /\ extends out) (Sch.live (CW.inv e))

private let map_mass (#a #b:Type0) (d:N.law a) (f:a -> Tot b)
  (u:D.dist b{D.equivalent (D.map f d) u}) : Lemma (D.mass #b u == 1.0R) =
  eliminate forall (r:b -> Tot real). D.expect (D.map f d) r == D.expect u r with (fun _ -> 1.0R);
  D.expect_map_as d f (fun _ -> 1.0R) (fun _ -> 1.0R)

let startup (e:C.setup) (policy:RNG.failure_policy) (p:PC.p256_public_function) (cfg:CS.connection_config)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (s:F.state) (a:N.action) (db:DB.state{CW.inv e s db}) :
  Lemma (CW.normal e (Ch.command e policy p cfg s a) db) =
  [@@FStar.Attributes.inline_let_vc] let h = s.base.rng in
  [@@FStar.Attributes.inline_let_vc] let cmd = Focus.startup policy h (Game.send p cfg) in
  [@@FStar.Attributes.inline_let_vc] let head = E.run cmd (Atlas.KeySchedule.ActiveFocusedDH.step e.pr e.dh e.parse) db in
  [@@FStar.Attributes.inline_let_vc] let raw = Start.sample policy h in
  [@@FStar.Attributes.inline_let_vc] let ep = Shared.endpoint e.dh p cfg db in
  Shared.marginal e.pr e.parse e.dh p cfg db policy h ();
  map_mass #Atlas.KeySchedule.ClientStartupSampling.outcome #Shared.end_of_turn raw ep head;
  [@@FStar.Attributes.inline_let_vc] let test (_:E.result (F.state & DB.state)) = 1.0R in
  Ch.scored e s a cmd db test;
  live e (Ch.command e policy p cfg s a) db

module R = Atlas.KeySchedule.ActiveAppRefreshLedger
module Peer = Atlas.KeySchedule.ActiveAppPeerFlight
module Ref = Atlas.KeySchedule.ActiveFocusedRefresh
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module Buf = Atlas.KeySchedule.ActiveClassicalFlight
module Ex = Atlas.KeySchedule.DHExecution
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module Nodes = Atlas.KeySchedule.NoPSKExecution
module A = Atlas.KeySchedule.Adaptive
module Enc = Atlas.KeySchedule.Encoding
module Route = Atlas.KeySchedule.ActivePairPrivateGenerate

private let leaf (e:C.setup) (db:DB.state{C.checked e.pr C.start db}) (seed:Cr.x25519_private)
  (peer:Cr.x25519_public) (rc:Flight.receipt{match rc.issued with | None -> True | Some (y,_) -> y == DH.encode (e.dh.public seed)})
  (limit:nat) (done_:Flight.receipt -> option (A.answer & A.answer) -> Tot F.state) :
  Lemma (let s = Ex.written e.dh seed db in
    D.mass #(E.result (F.state & DB.state)) (E.run (R.read_turn e.parse limit peer done_ rc) (C.step e) s) == 1.0R) =
  let s = Ex.written e.dh seed db in TLS.CoreProvenance.same_stores e.pr 0 db s;
  let x = DH.encode peer in let step = C.step e in let cmd = R.read_turn e.parse limit peer done_ rc in
  match rc.issued with | None -> () | Some (y,raw) ->
  let msg = Enc.from_bytes raw in
  if B.length raw <= limit && Route.matches e.parse x y msg then (
    R.routed e.parse limit peer y raw rc done_;
    let r = Nodes.make_nodes x y msg msg in
    let u,c,t = Peer.resident e.pr e.parse e.dh seed peer msg s in
    [@@FStar.Attributes.inline_let_vc] let k (c t:A.answer) : Peer.code F.state = O.Ret (done_ rc (Some (c,t))) in
    assert (cmd == Peer.program x y r k);
    let answer = Atlas.KeySchedule.AdaptiveExecution.answer in let addr = Atlas.KeySchedule.Plan.address in
    assert (Peer.executes step s u x y r c t);
    eliminate forall (a:Type0) (cont:A.answer -> A.answer -> Peer.code a).
      E.run (Peer.program x y r cont) step s ==
      E.run (cont (Atlas.KeySchedule.AdaptiveExecution.answer (Atlas.KeySchedule.Plan.address r.client_handshake) c)
                  (Atlas.KeySchedule.AdaptiveExecution.answer (Atlas.KeySchedule.Plan.address r.server_handshake) t)) step u
      with F.state k;
    assert (E.run cmd step s == E.run (k (answer (addr r.client_handshake) c) (answer (addr r.server_handshake) t)) step u))
  else assert (cmd == O.Ret (done_ rc None))

let refresh (e:C.setup) (codec:Buf.functions) (policy:RNG.failure_policy) (s:F.state) (id offered cap limit:nat)
  (p:Plan.selection) (db:DB.state{CW.inv e s db}) :
  Lemma (CW.normal e (F.command e codec policy s id offered cap limit p) db) =
  let h = s.base.rng in let hist = Start.representative h in let rng = RNG.ideal_source policy in
  let build = Plan.build codec p.flight in let ready = Flight.probe e.dh p.pk in let room = Plan.room p.flight in
  let finish = F.finish e.index s id offered cap p.pk in let next = R.on_draw h e.parse limit p.pk build ready room cap p.ticks finish in
  let fail:Peer.code F.state = O.Ret (finish (R.record_draw h false) Flight.failed None) in
  let test (_:E.result (F.state & DB.state)) = 1.0R in
  let value = Ref.draw_value e.pr e.dh e.parse db fail next test in
  let each (o:option (B.bytes_of_len 128)) : Lemma (value o == 1.0R) =
    match o with | None -> () | Some m ->
      let r:Cr.secret = FStar.Seq.slice m 0 32 in let seed = Flight.exponent m in let pk = DH.encode (e.dh.public seed) in
      let rc = Flight.finish build ready room cap p.ticks r pk in
      leaf e db seed p.pk rc limit (finish (R.record_draw h true)) in
  FStar.Classical.forall_intro each;
  D.expect_ext (rng hist 128) value (fun _ -> 1.0R);
  Ref.measured e.pr e.dh e.parse db rng policy hist fail next test;
  Atlas.KeySchedule.Entropy.attempt_normalized 128 (policy h 128);
  live e (F.command e codec policy s id offered cap limit p) db

module Client = Atlas.KeySchedule.ActiveAppClientReplay
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Refusal = Atlas.KeySchedule.ActiveAppRefusalCommand
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Reader = Atlas.KeySchedule.ActiveServerHelloIngress
module SZ = FStar.SizeT
module Sign = Atlas.KeySchedule.ActiveAppWriterSign
module Alias = Atlas.KeySchedule.ActiveAliases
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite

let ingress (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf)
  (codec:Buf.functions) (policy:RNG.failure_policy) (limit:nat)
  (e:C.setup) (rest:CW.drive e) (norm:CW.normalized e rest) :
  CW.normalized e (I.dispatch pub clock rd xs codec policy limit e rest) =
  fun s a db -> match a with | N.Drive id offered cap ->
    (match I.prefix_tick pub clock rd e.index s id offered cap with | Some _ -> ()
     | None -> if I.eligible_refresh pub clock rd xs s id then
       (match Plan.select id s.base.arrivals with | Some p -> refresh e codec policy s id offered cap limit p db
        | None -> norm s a db) else norm s a db)
  | _ -> norm s a db

let client (pub:N.public_setup) (time clock:SZ.t) (rd:Reader.reader) (xs:list Reg.leaf)
  (codec:Buf.functions) (policy:RNG.failure_policy) (p:PC.p256_public_function) (limit:nat)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup) (rest:CW.drive e) (norm:CW.normalized e rest) :
  CW.normalized e (Client.dispatch pub time clock rd xs codec policy p limit e rest) =
  let refused : CW.normalized e (Refusal.fallback pub clock rd xs policy e rest) =
    fun s a db -> match a with | N.Drive id offered cap ->
      if Refusal.selected pub clock rd xs s id then Refusal.normal policy e s id offered cap db else norm s a db
    | _ -> norm s a db in
  let next = ingress pub clock rd xs codec policy limit e (Refusal.fallback pub clock rd xs policy e rest) refused in
  fun s a db -> match a with | N.Drive id _ _ ->
    (match Client.fresh id s.base.log with | Some name -> if SZ.v clock > 0 then
      startup e policy p (TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time) () s a db
      else next s a db | None -> next s a db)
  | _ -> next s a db

let dispatch (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) =
  Client.dispatch pub time clock f.reader (Reg.leaves (Alias.directory bs)) f.hello f.policy f.p256 limit e
    (Sign.dispatch keys bs f clock expand e rest)

let normal (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup) (rest:CW.drive e) (norm:CW.normalized e rest) :
  CW.normalized e (dispatch keys bs f clock expand limit e rest) =
  client pub time clock f.reader (Reg.leaves (Alias.directory bs)) f.hello f.policy f.p256 limit () e
    (Sign.dispatch keys bs f clock expand e rest) (Sign.normal keys bs f clock expand e rest norm)
