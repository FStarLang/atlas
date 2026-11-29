module Atlas.KeySchedule.ActiveAppBackedCursor

module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module W = Atlas.KeySchedule.ActiveAppCachedWalk
module N = Atlas.KeySchedule.ActiveHandshake
module E = SSProve.Stopped
module D = SSProve.Distribution
module O = SSProve.Oracle
module H = SSProve.Hoare
module DB = TLS.Components
module Ext = TLS.StateExtension
module Store = Atlas.KeySchedule.ActiveSharedSchedule
module P = Atlas.KeySchedule.Plan
module S = Atlas.KeySchedule.ActiveAppScheduler
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module Sign = Atlas.KeySchedule.ActiveAppWriterSign
module R = Atlas.KeySchedule.ActiveAppWriterReplay
module Ch = Atlas.KeySchedule.ActiveAppCachedStartup
module Ref = Atlas.KeySchedule.ActiveAppRefusalCommand
module Flight = Atlas.KeySchedule.ActiveAppFlightWrite
module B = TLS13.Bytes

private let pushed (s t:F.state) (id:nat) (value:option F.entry{t.flights == (id,value)::s.flights})
  (db:DB.state{Fin.backed s db /\ (match value with | None -> True
    | Some v -> Some? (Store.key db (P.address (F.nodes v).master)))}) :
  Lemma (Fin.backed t db) =
  let one (j:nat) (v:F.entry) : Lemma (F.lookup j t.flights == Some v ==>
    Some? (Store.key db (P.address (F.nodes v).master))) =
    introduce _ ==> _ with (if j = id then assert (value == Some v)
      else assert (F.lookup j s.flights == Some v)) in
  FStar.Classical.forall_intro_2 one

private let rec mapped (#a:Type0) (cmd:S.code a) (f:a -> Tot F.state) (e:C.setup)
  (db:DB.state) (ok:F.state -> prop) :
  Lemma (requires forall x. ok (f x))
    (ensures H.wp (O.bind cmd (fun v -> O.Ret (f v))) (C.step e) (fun v _ -> ok v) db)
    (decreases cmd) =
  match cmd with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> mapped l f e db ok; mapped r f e db ok
  | O.Call op k ->
    [@@FStar.Attributes.inline_let_vc] let cont (v:TLS.Core.response op) = O.bind (k v) (fun u -> O.Ret (f u)) in
    [@@FStar.Attributes.inline_let_vc] let post (v:F.state) (_:DB.state) = ok v in
    let pre = H.outcome (fun v u -> H.wp (cont v) (C.step e) post u) in
    let one (z:E.result (TLS.Core.response op & DB.state)) : Lemma (pre z) =
      match z with | E.Win -> () | E.Normal (v,u) -> mapped (k v) f e u ok in
    FStar.Classical.forall_intro one; D.supported_all (C.step e op db) pre;
    H.wp_call op cont (C.step e) post db;
    assert (O.bind (O.Call op k) (fun u -> O.Ret (f u)) == O.Call op cont) by (FStar.Tactics.trefl ())

let framed (#a:Type0) (cmd:S.code a) (f:a -> Tot F.state) (e:C.setup) (pc:F.state)
  (db:DB.state{W.inv e pc db /\ (forall x. Fin.backed (f x) db)}) :
  Lemma (D.supported (E.run (O.bind cmd (fun v -> O.Ret (f v))) (C.step e) db) (H.outcome Fin.backed)) =
  let prog = O.bind cmd (fun v -> O.Ret (f v)) in
  [@@FStar.Attributes.inline_let_vc] let ok (v:F.state) = Fin.backed v db in
  mapped cmd f e db ok; H.sound prog (C.step e) (fun v _ -> ok v) db;
  Store.suffix e.pr e.parse (Atlas.KeySchedule.DH.completion e.dh) db prog;
  let one (v:F.state) (u:DB.state) : Lemma (ok v /\ Ext.extends db u ==> Fin.backed v u) =
    introduce _ ==> _ with (Fin.backed_frame v db u) in
  FStar.Classical.forall_intro_2 one;
  H.join (E.run prog (C.step e) db) (fun v _ -> ok v) (fun _ u -> Ext.extends db u) Fin.backed

let administrative (e:C.setup) (pc:F.state) (a:N.action) (db:DB.state{W.inv e pc db /\ Fin.backed pc db}) :
  Lemma (D.supported (E.run (F.administrative e pc a) (C.step e) db) (H.outcome Fin.backed)) =
  let cmd = C.admin e.decode e.pub.certificates (Atlas.KeySchedule.ActiveAppQuiet.disclose e.kernel.credentials)
    e.index e.limits pc.base a in
  let f (base:C.control) : F.state = {base;flights=F.quiet_slots pc.flights a} in
  let one (base:C.control) : Lemma (Fin.backed (f base) db) = match a with
    | N.Disconnect id -> pushed pc (f base) id None db | _ -> () in
  FStar.Classical.forall_intro one; framed cmd f e pc db

let startup (e:C.setup) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config)
  (pc:F.state) (a:N.action) (db:DB.state{W.inv e pc db /\ Fin.backed pc db}) :
  Lemma (D.supported (E.run (Ch.command e policy p cfg pc a) (C.step e) db) (H.outcome Fin.backed)) =
  [@@FStar.Attributes.inline_let_vc] let cmd = Atlas.KeySchedule.ActiveFocusedStartup.startup policy pc.base.rng (Atlas.KeySchedule.ActivePairStartupGame.send p cfg) in
  assert (Ch.command e policy p cfg pc a == O.bind cmd (fun v -> O.Ret (Ch.received e pc a v)))
    by (FStar.Tactics.norm [delta_only [`%Ch.command;`%Ch.resume];iota;zeta]; FStar.Tactics.smt ());
  framed cmd (Ch.received e pc a) e pc db

let refusal (e:C.setup) (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (pc:F.state) (id offered cap:nat)
  (db:DB.state{Fin.backed pc db}) :
  Lemma (D.supported (E.run (Ref.command policy e.index pc id offered cap) (C.step e) db) (H.outcome Fin.backed)) =
  pushed pc (Ref.record e.index pc id offered cap false) id None db;
  pushed pc (Ref.record e.index pc id offered cap true) id None db

let install (pc:F.state) (j id offered cap:nat) (ticks:pos) (db:DB.state{Fin.backed pc db}) :
  Lemma (Fin.backed (R.observe j pc id offered cap ticks) db) =
  if ticks = 1 then pushed pc (R.observe j pc id offered cap ticks) id None db

private let wrote (v:F.entry) (part:F.part) (body:B.bytes) :
  Lemma (match F.wrote v part body with | None -> True | Some u -> F.nodes u == F.nodes v) =
  match v.progress,part with
  | F.Hellos,F.EE | F.Extensions _,F.Cert | F.Certificate _,F.CV | F.Signature _ _,F.CV -> () | _,_ -> ()

let written (pc:F.state) (j id offered cap:nat) (part:F.part) (body:B.bytes) (reply:N.reply{N.Output? reply})
  (db:DB.state{Fin.backed pc db}) :
  Lemma (Fin.backed (Flight.observe j pc id offered cap part body reply) db) =
  let next = Flight.observe j pc id offered cap part body reply in
  let N.Output _ status = reply in
  match F.lookup id pc.flights with | None -> pushed pc next id None db | Some v ->
  if status = N.Running then (
    let value = F.wrote v part body in
    wrote v part body;
    assert (Some? (Store.key db (P.address (F.nodes v).master)));
    pushed pc next id value db)
  else pushed pc next id None db

let signed (pc:F.state) (j id offered cap:nat) (ticks:pos) (v:F.entry{F.lookup id pc.flights == Some v})
  (reply:Atlas.KeySchedule.ActiveSigningCall.reply) (db:DB.state{Fin.backed pc db}) :
  Lemma (Fin.backed (Sign.observed j pc id offered cap ticks v reply) db) =
  let value = Sign.record v ticks reply in
  assert (Some? (Store.key db (P.address (F.nodes v).master)));
  assert (match Sign.record v ticks reply with | None -> True | Some u -> F.nodes u == F.nodes v) by (
    FStar.Tactics.norm [delta_only [`%Sign.record];iota;zeta]; FStar.Tactics.smt ());
  pushed pc (Sign.observed j pc id offered cap ticks v reply) id value db

let finished (e:C.setup) (pc:F.state) (id offered cap:nat) (out:Fin.output)
  (db:DB.state{W.inv e pc db /\ Fin.backed pc db}) :
  Lemma (D.supported (E.run (Fin.command e.index pc id offered cap out) (C.step e) db) (H.outcome Fin.backed)) =
  [@@FStar.Attributes.inline_let_vc] let next = Fin.observed e.index pc id offered cap out.Fin.through out.reply in
  assert (Fin.command e.index pc id offered cap out == O.bind (P.program out.ops) (fun _ -> O.Ret next))
    by (FStar.Tactics.norm [delta_only [`%Fin.command];iota;zeta]; FStar.Tactics.smt ());
  let value = Fin.kept pc id out.Fin.through out.reply in
  (match F.lookup id pc.flights with | Some v -> assert (Some? (Store.key db (P.address (F.nodes v).master))) | None -> ());
  assert (match value with | None -> True | Some u -> Some? (Store.key db (P.address (F.nodes u).master)));
  pushed pc next id value db; framed (P.program out.ops) (fun _ -> next) e pc db
