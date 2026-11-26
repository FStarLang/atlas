module Atlas.KeySchedule.ActiveAppRefusedTurn

open FStar.Real
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Cmd = Atlas.KeySchedule.ActiveAppRefusalCommand
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module Walk = Atlas.KeySchedule.ActiveAppCachedWalk
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module R = Atlas.KeySchedule.ActiveServerRefreshRefusal
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Start = Atlas.KeySchedule.ActiveServerStartupInstance
module Reader = Atlas.KeySchedule.ActiveServerHelloIngress
module Stop = Atlas.KeySchedule.ActiveServerRefreshStop
module Q = Atlas.KeySchedule.ActiveAppQuiet
module U = Atlas.KeySchedule.Entropy
module DB = TLS.Components
module E = SSProve.Stopped
module D = SSProve.Distribution
module B = TLS13.Bytes
module SZ = FStar.SizeT

private let prefix_length (data:B.bytes) (av:nat{av <= B.length data}) :
  Lemma (B.length (B.take av data) == av) = ()

let change_draw (#a #b:Type0) (native actual:D.dist a{native == actual})
  (finish:a -> D.dist b) (step:D.dist b{step == D.bind native finish}) :
  Lemma (step == D.bind actual finish) = ()

let kernel (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count) (bs:list (Alias.binding keys))
  (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (ep:Ep.local{R.selected (Alias.directory bs) ep}) (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((End.kernel keys bs f clock tail ()).drive N.Server ep h input cap work ==
    D.map (R.emit ep (B.length input) cap) (U.attempt 128 (f.policy h 128))) =
  let Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick _) = ep.pc in
  assert (not (Start.select ep) /\ not (Start.awaits_hello ep) /\ not (Reader.selected ep));
  let law = R.law f.policy h ep (B.length input) cap work in
  let k = End.kernel keys bs f clock tail () in
  assert (k.drive N.Server ep h input cap work == law);
  assert (law == R.mapped ep (B.length input) cap (f.policy h 128));
  calc (==) {
    (k.drive N.Server ep h input cap work <: D.dist (N.quantum Ep.local N.Server (B.length input) cap));
    == { } law;
    == { } R.mapped ep (B.length input) cap (f.policy h 128);
    == { assert (R.mapped ep (B.length input) cap (f.policy h 128) ==
           D.map (R.emit ep (B.length input) cap) (U.attempt 128 (f.policy h 128))) by
           (FStar.Tactics.norm [delta_only [`%R.mapped];iota;zeta]; FStar.Tactics.trefl ()) }
      D.map (R.emit ep (B.length input) cap) (U.attempt 128 (f.policy h 128));
  }

private let left_projection (#a #q #v #s:Type0) (draws:D.dist a) (out:a -> q) (finish:q -> D.dist s)
  (tag:a -> v) (proj:v -> s) (score:s -> Tot real)
  (joint:D.dist v{joint == D.map tag draws}) (native:D.dist s{native == D.bind (D.map out draws) finish}) :
  Lemma (requires forall x. finish (out x) == D.Return (proj (tag x)))
    (ensures D.expect joint (fun v -> score (proj v)) == D.expect native score) =
  D.expect_bind (D.map out draws) finish score;
  D.expect_map draws out (fun q -> D.expect (finish q) score);
  D.expect_map_as draws tag (fun v -> score (proj v)) (fun x -> D.expect (finish (out x)) score)

let couple (#n:nat) (#q #b #s #v:Type0) (w:D.weight)
  (out:option (B.bytes_of_len n) -> q) (finish:q -> D.dist s)
  (tag:option (B.bytes_of_len n) -> b) (left:b -> s) (right:b -> v) (apart:b -> bool)
  (value:bool -> v) (native:D.dist s{native == D.bind (D.map out (U.attempt n w)) finish})
  (core:D.dist v{forall r. D.expect core r == D.weight_value w *. r (value false) +. (1.0R -. D.weight_value w) *. r (value true)})
  (_:unit{forall x. finish (out x) == D.Return (left (tag x)) /\ right (tag x) == value (Some? x) /\ not (apart (tag x))}) :
  Tot (d:D.dist b{(forall l. D.expect d (fun b -> l (left b)) == D.expect native l) /\
    (forall r. D.expect d (fun b -> r (right b)) == D.expect core r) /\ D.probability d apart == 0.0R}) =
  let draws = U.attempt n w in let d = D.map tag draws in
  let ltest (l:s -> Tot real) : Lemma (D.expect d (fun b -> l (left b)) == D.expect native l) =
    left_projection draws out finish tag left l d native in
  let rtest (r:v -> Tot real) : Lemma (D.expect d (fun b -> r (right b)) == D.expect core r) =
    D.expect_map_as draws tag (fun b -> r (right b)) (fun x -> r (value (Some? x)));
    Cmd.observed_draw n w (fun ok -> r (value ok)) in
  FStar.Classical.forall_intro ltest; FStar.Classical.forall_intro rtest;
  D.expect_map_as draws tag (D.indicator apart) (fun _ -> 0.0R); Atlas.KeySchedule.EntropyFactor.constant draws 0.0R; d

let law (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count) (bs:list (Alias.binding keys))
  (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (limit:nat) (remaining:Walk.drive e)
  (z:F.aligned e{I.tracks pub clock f.reader (fst (fst z)).world})
  (id offered cap:nat{Walk.enabled e (F.control e z) (N.Drive id offered cap) /\
    Cmd.selected pub clock f.reader (Reg.leaves (Alias.directory bs)) (F.control e z) id}) :
  Tot (law:D.dist (Walk.branch e){let st,db = fst z in let s = F.control e z in let act = N.Drive id offered cap in
    (forall l. D.expect law (fun v -> l (fst (Walk.boundary e v))) == D.expect (T.step e.limits e.kernel st act) l) /\
    (forall r. D.expect law (fun v -> r (snd (Walk.boundary e v))) == D.expect (E.run
      (Cmd.dispatch pub clock f.reader (Reg.leaves (Alias.directory bs)) f.hello f.policy limit e remaining s act) (C.step e) db) r) /\
    D.probability law Inr? == 0.0R}) =
  let st,db = fst z in let w = st.world in let s = F.control e z in let d = Alias.directory bs in let act = N.Drive id offered cap in
  Cmd.refusal_command pub clock f.reader d f.hello f.policy limit e remaining s id offered cap;
  let Some img = I.replay pub clock f.reader id s.base.log in assert (I.agrees (Some img) (w.at id)); let Some c = w.at id in
  let ep = c.local in let Some cfg = ep.conn.cs_model.model_config.config_server in Reg.registered d cfg.server_credential_identity;
  assert (R.selected d ep);
  Q.decide e.limits e.kernel w (Q.replay e.limits w.public_log) act;
  let av = min offered (B.length c.pending) in let work = min e.limits.per_drive w.work_left in
  prefix_length c.pending av;
  [@@FStar.Attributes.inline_let_vc] let weight = f.policy w.rng 128 in
  [@@FStar.Attributes.inline_let_vc] let draws = U.attempt 128 weight in
  [@@FStar.Attributes.inline_let_vc] let out = R.emit ep av cap in
  [@@FStar.Attributes.inline_let_vc] let finish = T.drive_result e.kernel st id c av cap work act in
  let input = B.take av c.pending in
  assert (B.length input == av /\ s.base.rng == w.rng /\ c.side == N.Server);
  kernel keys bs f clock tail () ep w.rng (B.take av c.pending) cap work;
  let native : D.dist (N.quantum Ep.local N.Server av cap) = e.kernel.drive c.side ep w.rng input cap work in
  assert (native == D.map out draws);
  T.driven_step e.limits e.kernel st id offered cap c;
  assert (T.step e.limits e.kernel st act == D.bind native finish);
  change_draw #(N.quantum Ep.local N.Server av cap) #(T.state Ep.local)
    native (D.map out draws) finish (T.step e.limits e.kernel st act);
  let tag (v:Stop.draw) : b:Walk.branch e{let bnd = Walk.boundary e b in Inl? b /\
    finish (out v) == D.Return (fst bnd) /\ snd bnd == E.Normal (Cmd.record e.index s id offered cap (Some? v),db)} =
    let q = R.issue ep av cap v in
    assert (out v == q);
    let u = Atlas.KeySchedule.ActiveAppRefusedState.next e z id offered cap c (Some? v) q in
    assert (finish q == D.Return (fst (fst u)));
    Inl u in
  FStar.Classical.forall_intro (Cmd.score f.policy e s id offered cap db);
  couple #128 #(N.quantum Ep.local N.Server av cap) #(Walk.branch e) #(T.state Ep.local) #(E.result (F.state & DB.state))
    weight out finish tag (fun v -> fst (Walk.boundary e v)) (fun v -> snd (Walk.boundary e v)) Inr?
    (fun ok -> E.Normal (Cmd.record e.index s id offered cap ok,db)) (T.step e.limits e.kernel st act)
    (E.run (Cmd.command f.policy e.index s id offered cap) (C.step e) db) ()
