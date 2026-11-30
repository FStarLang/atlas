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

module OX = Atlas.KeySchedule.ActiveAppOfferExponents
module Grown = Atlas.KeySchedule.ActiveAppGrownExponents
module Keyed = Atlas.KeySchedule.ActiveAppStartupKeyed
module L = FStar.List.Tot

private let pushed (s t:F.state) (id:nat) (value:option F.entry{t.flights == (id,value)::s.flights})
  (db:DB.state{Fin.backed s db /\ t.base.C.offers == s.base.C.offers /\ (match value with | None -> True
    | Some v -> Some? (Store.key db (P.address (F.nodes v).master)))}) :
  Lemma (Fin.backed t db) =
  let one (j:nat) (v:F.entry) : Lemma (F.lookup j t.flights == Some v ==>
    Some? (Store.key db (P.address (F.nodes v).master))) =
    introduce _ ==> _ with (if j = id then assert (value == Some v)
      else assert (F.lookup j s.flights == Some v)) in
  FStar.Classical.forall_intro_2 one

private let rec mapped (#a #b:Type0) (cmd:S.code a) (f:a -> Tot b) (e:C.setup)
  (db:DB.state) (ok:b -> prop) :
  Lemma (requires forall x. ok (f x))
    (ensures H.wp (O.bind cmd (fun v -> O.Ret (f v))) (C.step e) (fun v _ -> ok v) db)
    (decreases cmd) =
  match cmd with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> mapped l f e db ok; mapped r f e db ok
  | O.Call op k ->
    [@@FStar.Attributes.inline_let_vc] let cont (v:TLS.Core.response op) = O.bind (k v) (fun u -> O.Ret (f u)) in
    [@@FStar.Attributes.inline_let_vc] let post (v:b) (_:DB.state) = ok v in
    let pre = H.outcome (fun v u -> H.wp (cont v) (C.step e) post u) in
    let one (z:E.result (TLS.Core.response op & DB.state)) : Lemma (pre z) =
      match z with | E.Win -> () | E.Normal (v,u) -> mapped (k v) f e u ok in
    FStar.Classical.forall_intro one; D.supported_all (C.step e op db) pre;
    H.wp_call op cont (C.step e) post db;
    assert (O.bind (O.Call op k) (fun u -> O.Ret (f u)) == O.Call op cont) by (FStar.Tactics.trefl ())

// Every Core run only extends the stores and grows the exponent table.
private let suffixes (#a:Type0) (e:C.setup) (pc:F.state) (prog:S.code a) (db:DB.state{W.inv e pc db}) :
  Lemma (D.supported (E.run prog (C.step e) db) (H.outcome (fun _ u -> Ext.extends db u /\ Grown.grown db u))) =
  Store.suffix e.pr e.parse (Atlas.KeySchedule.DH.completion e.dh) db prog;
  Grown.suffix e.pr e.parse (Atlas.KeySchedule.DH.completion e.dh) db prog;
  H.join (E.run prog (C.step e) db) (fun _ u -> Ext.extends db u) (fun _ u -> Grown.grown db u)
    (fun _ u -> Ext.extends db u /\ Grown.grown db u)

private let framed_wp (e:C.setup) (pc:F.state) (prog:S.code F.state)
  (db:DB.state{W.inv e pc db /\ H.wp prog (C.step e) (fun v _ -> Fin.backed v db) db}) :
  Lemma (D.supported (E.run prog (C.step e) db) (H.outcome Fin.backed)) =
  [@@FStar.Attributes.inline_let_vc] let ok (v:F.state) = Fin.backed v db in
  H.sound prog (C.step e) (fun v _ -> ok v) db; suffixes e pc prog db;
  let one (v:F.state) (u:DB.state) : Lemma (ok v /\ (Ext.extends db u /\ Grown.grown db u) ==> Fin.backed v u) =
    introduce _ ==> _ with (Fin.backed_frame v db u) in
  FStar.Classical.forall_intro_2 one;
  H.join (E.run prog (C.step e) db) (fun v _ -> ok v) (fun _ u -> Ext.extends db u /\ Grown.grown db u) Fin.backed

let framed (#a:Type0) (cmd:S.code a) (f:a -> Tot F.state) (e:C.setup) (pc:F.state)
  (db:DB.state{W.inv e pc db /\ (forall x. Fin.backed (f x) db)}) :
  Lemma (D.supported (E.run (O.bind cmd (fun v -> O.Ret (f v))) (C.step e) db) (H.outcome Fin.backed)) =
  mapped cmd f e db (fun v -> Fin.backed v db); framed_wp e pc (O.bind cmd (fun v -> O.Ret (f v))) db

private let relog (pc:C.control) (hm:N.history & Atlas.KeySchedule.ActiveAppNominationJoint.monitor) : C.control =
  {pc with log=fst hm;monitor=snd hm}

private let admin_eq (e:C.setup) (pc:C.control) (a:N.action) :
  Lemma (C.admin e.decode e.pub.certificates (Atlas.KeySchedule.ActiveAppQuiet.disclose e.kernel.credentials)
    e.index e.limits pc a ==
    O.bind (Atlas.KeySchedule.ActiveAppQuiet.administrative e.decode e.pub.certificates
      (Atlas.KeySchedule.ActiveAppQuiet.disclose e.kernel.credentials) e.index e.limits pc.log pc.monitor a)
      (fun hm -> O.Ret (relog pc hm))) =
  assert (C.admin e.decode e.pub.certificates (Atlas.KeySchedule.ActiveAppQuiet.disclose e.kernel.credentials)
    e.index e.limits pc a ==
    O.bind (Atlas.KeySchedule.ActiveAppQuiet.administrative e.decode e.pub.certificates
      (Atlas.KeySchedule.ActiveAppQuiet.disclose e.kernel.credentials) e.index e.limits pc.log pc.monitor a)
      (fun hm -> O.Ret (relog pc hm))) by
    (FStar.Tactics.norm [delta_only [`%C.admin;`%relog];iota;zeta]; FStar.Tactics.trefl ())

private let quieted (pc:F.state) (a:N.action) (base:C.control) : F.state = {base;flights=F.quiet_slots pc.flights a}

private let admin_cmd (e:C.setup) (pc:F.state) (a:N.action) =
  C.admin e.decode e.pub.certificates (Atlas.KeySchedule.ActiveAppQuiet.disclose e.kernel.credentials)
    e.index e.limits pc.base a

private let admin_split (e:C.setup) (pc:F.state) (a:N.action) :
  Lemma (F.administrative e pc a == O.bind (admin_cmd e pc a) (fun base -> O.Ret (quieted pc a base))) =
  assert (F.administrative e pc a == O.bind (admin_cmd e pc a) (fun base -> O.Ret (quieted pc a base))) by
    (FStar.Tactics.norm [delta_only [`%F.administrative;`%admin_cmd;`%quieted];iota;zeta]; FStar.Tactics.trefl ())

let administrative (e:C.setup) (pc:F.state) (a:N.action) (db:DB.state{W.inv e pc db /\ Fin.backed pc db}) :
  Lemma (D.supported (E.run (F.administrative e pc a) (C.step e) db) (H.outcome Fin.backed)) =
  let q = Atlas.KeySchedule.ActiveAppQuiet.administrative e.decode e.pub.certificates
    (Atlas.KeySchedule.ActiveAppQuiet.disclose e.kernel.credentials) e.index e.limits pc.base.log pc.base.monitor a in
  let cmd = admin_cmd e pc a in
  [@@FStar.Attributes.inline_let_vc] let ok (base:C.control) = Fin.backed (quieted pc a base) db in
  let one (hm:N.history & Atlas.KeySchedule.ActiveAppNominationJoint.monitor) : Lemma (ok (relog pc.base hm)) =
    match a with
    | N.Disconnect id -> pushed pc (quieted pc a (relog pc.base hm)) id None db | _ -> () in
  FStar.Classical.forall_intro one;
  mapped q (relog pc.base) e db ok; admin_eq e pc.base a;
  [@@FStar.Attributes.inline_let_vc] let post (v:F.state) (_:DB.state) = Fin.backed v db in
  H.consequence cmd (C.step e) (fun v _ -> ok v) (fun v u -> H.wp (O.Ret (quieted pc a v)) (C.step e) post u) db;
  H.bind cmd (fun base -> O.Ret (quieted pc a base)) (C.step e) post db;
  admin_split e pc a;
  framed_wp e pc (F.administrative e pc a) db

let startup (e:C.setup) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (cfg:TLS13.Spec.StateMachine.connection_config)
  (pc:F.state) (a:N.action) (db:DB.state{W.inv e pc db /\ Fin.backed pc db}) :
  Lemma (D.supported (E.run (Ch.command e policy p cfg pc a) (C.step e) db) (H.outcome Fin.backed)) =
  [@@FStar.Attributes.inline_let_vc] let cmd = Atlas.KeySchedule.ActiveFocusedStartup.startup policy pc.base.rng (Atlas.KeySchedule.ActivePairStartupGame.send p cfg) in
  assert (Ch.command e policy p cfg pc a == O.bind cmd (fun v -> O.Ret (Ch.received e pc a v)))
    by (FStar.Tactics.norm [delta_only [`%Ch.command;`%Ch.resume];iota;zeta]; FStar.Tactics.smt ());
  let prog = Ch.command e policy p cfg pc a in let step = C.step e in
  [@@FStar.Attributes.inline_let_vc] let post (v:F.state) (u:DB.state) =
    v.flights == pc.flights /\ (forall id o. L.mem (id,o) v.base.C.offers ==> L.mem (id,o) pc.base.C.offers \/
      Some? (u.exponents (Atlas.KeySchedule.DH.encode o.TLS13.Spec.StateMachine.start_client_key_share_public))) in
  Keyed.startup e.pr e.parse e.dh p cfg policy pc.base.rng db;
  let law (r:Atlas.KeySchedule.ActivePairStartupGame.receipt) (u:DB.state) :
    Lemma (Keyed.fresh r u ==> H.wp (O.Ret (Ch.received e pc a r)) step post u) = () in
  FStar.Classical.forall_intro_2 law;
  H.consequence cmd step Keyed.fresh (fun r u -> H.wp (O.Ret (Ch.received e pc a r)) step post u) db;
  H.bind cmd (fun r -> O.Ret (Ch.received e pc a r)) step post db;
  H.sound prog step post db; suffixes e pc prog db;
  let one (v:F.state) (u:DB.state) : Lemma (post v u /\ (Ext.extends db u /\ Grown.grown db u) ==> Fin.backed v u) =
    introduce _ ==> _ with (Fin.backed_frame pc db u) in
  FStar.Classical.forall_intro_2 one;
  H.join (E.run prog step db) post (fun _ u -> Ext.extends db u /\ Grown.grown db u) Fin.backed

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
