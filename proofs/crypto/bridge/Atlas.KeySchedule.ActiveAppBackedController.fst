module Atlas.KeySchedule.ActiveAppBackedController

open FStar.Real
module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module Cur = Atlas.KeySchedule.ActiveAppBackedCursor
module Refresh = Atlas.KeySchedule.ActiveAppBackedRefresh
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module W = Atlas.KeySchedule.ActiveAppCachedWalk
module N = Atlas.KeySchedule.ActiveHandshake
module E = SSProve.Stopped
module D = SSProve.Distribution
module H = SSProve.Hoare
module DB = TLS.Components
module Sch = Atlas.KeySchedule.ActiveAppScheduler
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module R = Atlas.KeySchedule.ActiveAppWriterReplay
module Sign = Atlas.KeySchedule.ActiveAppWriterSign
module O = SSProve.Oracle
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module SZ = FStar.SizeT
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Norm = Atlas.KeySchedule.ActiveAppDispatchNormal
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Ref = Atlas.KeySchedule.ActiveAppRefusalCommand
module B = TLS13.Bytes

let inv (e:C.setup) (s:F.state) (db:DB.state) = W.inv e s db /\ Fin.backed s db
let normal (e:C.setup) (cmd:Sch.code F.state) (db:DB.state) =
  W.normal e cmd db /\ D.supported (E.run cmd (C.step e) db) (H.outcome Fin.backed)
unfold type normalized (e:C.setup) (go:W.drive e) =
  s:F.state -> a:N.action{W.enabled e s a} -> db:DB.state{inv e s db} -> Lemma (normal e (go s a) db)

let signing (#n:nat) (input:Atlas.KeySchedule.ActiveSigningLaw.input n) (signer:Atlas.KeySchedule.Signing.functions)
  (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (e:C.setup) (s:F.state) (id offered cap:nat) (ticks:pos)
  (v:F.entry{F.lookup id s.flights == Some v}) (t:B.bytes{B.length t <= n}) (db:DB.state{inv e s db}) :
  Lemma (normal e (Sign.command input signer policy e.index s id offered cap ticks v t) db) =
  Sign.command_normal input signer policy e s id offered cap ticks v t db;
  let draw = Atlas.KeySchedule.ActiveCredentialProgram.signing_draw Atlas.KeySchedule.ActivePrefix.signing_nonces (policy s.base.rng 32) in
  [@@FStar.Attributes.inline_let_vc] let save nonce =
    Sign.observed e.index s id offered cap ticks v (Atlas.KeySchedule.ActiveSigningCall.observed signer (input t) nonce) in
  let one (nonce:option Atlas.KeySchedule.Signing.nonce) : Lemma (Fin.backed (save nonce) db) =
    Cur.signed s e.index id offered cap ticks v (Atlas.KeySchedule.ActiveSigningCall.observed signer (input t) nonce) db in
  FStar.Classical.forall_intro one; D.supported_all draw (fun nonce -> Fin.backed (save nonce) db);
  D.supported_map draw save (fun s -> Fin.backed s db);
  H.sample (D.map save draw) (C.step e) Fin.backed db;
  H.sound (O.sample (D.map save draw)) (C.step e) Fin.backed db;
  assert (Sign.command input signer policy e.index s id offered cap ticks v t == O.sample (D.map save draw))
    by (FStar.Tactics.norm [delta_only [`%Sign.command];iota;zeta]; FStar.Tactics.smt ())

let finished (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (xs:list Reg.leaf) (codec:Atlas.KeySchedule.ActiveProductionLaw.functions n) (mac:Atlas.KeySchedule.Finished.builder)
  (e:C.setup) (rest:W.drive e) (norm:normalized e rest) :
  normalized e (Fin.dispatch pub clock rd xs codec mac e rest) =
  fun s a db -> norm s a db; Fin.dispatch_normal pub clock rd xs codec mac e rest s a db ();
    match a with | N.Drive id offered cap ->
      (match Fin.locate pub clock rd xs codec mac s id cap,F.lookup id s.flights with
       | Some out,Some v -> if Fin.authorized e.parse mac v then Cur.finished e s id offered cap out db
       | _,_ -> ()) | _ -> ()

private let issue (#n:nat) (tools:Server.tools n) (expand:Write.expansions) (x:Write.address)
  (j:nat) (s:F.state) (id offered cap:nat) (db:DB.state{Fin.backed s db}) :
  Lemma (match Write.issue tools x.alg (expand x.alg) x.ticks x.msg j s id offered cap with
    | None -> True | Some u -> Fin.backed u db) =
  match F.lookup id s.flights with | None -> () | Some v ->
    let secret = Atlas.KeySchedule.Encoding.decode v.server.value in
    if B.length secret = 32 then (
      let exp = expand x.alg in let body,wire = Write.packet tools x.alg x.msg
        (exp secret Atlas.KeySchedule.ActiveTrafficFinished.RecordKey) (exp secret Atlas.KeySchedule.ActiveTrafficFinished.RecordIV) in
      let status = if cap < B.length wire || x.ticks = 1 then N.Failure else N.Running in
      Cur.written s j id offered cap (Write.part x.msg) body (N.Output (B.take (min cap (B.length wire)) wire) status) db)

let writer (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t) (expand:Write.expansions) (e:C.setup)
  (rest:W.drive e) (norm:normalized e rest) : normalized e (Sign.dispatch keys bs f clock expand e rest) =
  let rd = f.reader in let xs = Reg.leaves (Alias.directory bs) in
  let at = R.locate pub clock rd xs n in
  let writes : normalized e (Write.dispatch f.protected expand at e rest) =
    fun s a db -> match a with | N.Drive id offered cap -> (match at s id with
      | Some x -> issue f.protected expand x e.index s id offered cap db;
        (match Write.issue f.protected x.alg (expand x.alg) x.ticks x.msg e.index s id offered cap with
         | None -> norm s a db | Some _ -> ())
      | None -> norm s a db) | _ -> norm s a db in
  let installs : normalized e (R.dispatch pub clock rd xs f.protected expand e rest) =
    fun s a db -> match a with | N.Drive id offered cap -> (match R.install_at pub clock rd xs n s id with
      | Some img -> Cur.install s e.index id offered cap img.R.ticks db | None -> writes s a db) | _ -> writes s a db in
  fun s a db -> match a with | N.Drive id offered cap ->
    (match snd (R.replay pub clock rd xs id s.base.log),F.lookup id s.flights with
     | Some img,Some slot -> (match img.R.stage,slot.F.progress with
       | R.Sign,F.Certificate t -> (match Server.by_leaf bs img.R.chain with | Some b ->
         if B.length t <= n then signing f.protected.signing (keys.signer b.slot) f.policy e s id offered cap img.R.ticks slot t db
         else installs s a db | None -> installs s a db)
       | _,_ -> installs s a db)
     | _,_ -> installs s a db)
    | _ -> installs s a db

let controller (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:EP.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup) (rest:W.drive e) (norm:normalized e rest) :
  normalized e (Fin.controller keys bs f clock expand limit e rest) =
  let rd = f.reader in let xs = Reg.leaves (Alias.directory bs) in
  let fin = Fin.dispatch pub clock rd xs f.protected.finished f.mac e rest in
  let fn = finished pub clock rd xs f.protected.finished f.mac e rest norm in
  let go = Sign.dispatch keys bs f clock expand e fin in let wn = writer keys bs f clock expand e fin fn in
  let refused : normalized e (Ref.fallback pub clock rd xs f.policy e go) =
    fun s a db -> match a with | N.Drive id offered cap -> if Ref.selected pub clock rd xs s id then
      (Ref.normal f.policy e s id offered cap db; Cur.refusal e f.policy s id offered cap db)
      else wn s a db | _ -> wn s a db in
  let ingress : normalized e (Ref.dispatch pub clock rd xs f.hello f.policy limit e go) =
    fun s a db -> match a with | N.Drive id offered cap ->
      (match I.prefix_tick pub clock rd e.index s id offered cap with | Some u ->
        let Some v = I.replay pub clock rd id s.base.log in
        let Some q = I.drive rd v.I.ep (B.take (min offered (B.length v.I.pending)) v.I.pending) cap in
        assert (u.flights == s.flights)
       | None -> if I.eligible_refresh pub clock rd xs s id then
         (match Atlas.KeySchedule.ActiveAppFlightPlan.select id s.base.arrivals with
          | Some p -> Norm.refresh e f.hello f.policy s id offered cap limit p db;
                      Refresh.refresh e f.hello f.policy s id offered cap limit p db
          | None -> refused s a db) else refused s a db)
    | _ -> refused s a db in
  fun s a db -> match a with | N.Drive id _ _ -> (match Client.fresh id s.base.log with
    | Some name -> if SZ.v clock > 0 then (
      let cfg = TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time in
      Norm.startup e f.policy f.p256 cfg () s a db; Cur.startup e f.policy f.p256 cfg s a db)
      else ingress s a db | None -> ingress s a db) | _ -> ingress s a db

let tick (e:C.setup) (go:W.drive e) (norm:normalized e go) (s:F.state) (a:N.action) (db:DB.state{inv e s db}) :
  Lemma (let d = E.run (W.tick e go s a) (C.step e) db in
    D.mass #(E.result (F.state & DB.state)) d == 1.0R /\ D.supported d (Sch.live (inv e))) =
  let cmd = W.tick e go s a in let d = E.run cmd (C.step e) db in
  (if W.enabled e s a then norm s a db else (
    Cur.administrative e s a db;
    assert (W.normal e (F.administrative e s a) db)));
  assert (D.supported d (Sch.live (W.inv e)));
  D.supported_conj d (Sch.live (W.inv e)) (H.outcome Fin.backed);
  let one (z:E.result (F.state & DB.state)) :
    Lemma (Sch.live (W.inv e) z /\ H.outcome Fin.backed z ==> Sch.live (inv e) z) =
    match z with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro one;
  D.supported_mono d (fun z -> Sch.live (W.inv e) z /\ H.outcome Fin.backed z) (Sch.live (inv e))
