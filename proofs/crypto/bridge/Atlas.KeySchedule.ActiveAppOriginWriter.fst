module Atlas.KeySchedule.ActiveAppOriginWriter

#set-options "--z3rlimit_factor 4"

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module W = Atlas.KeySchedule.ActiveAppOriginWalk
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module GI = Atlas.KeySchedule.ActiveAppOriginIngress
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement
module Cmd = Atlas.KeySchedule.ActiveAppDispatchNormal
module Sign = Atlas.KeySchedule.ActiveAppWriterSign
module R = Atlas.KeySchedule.ActiveAppWriterReplay
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module F = Atlas.KeySchedule.ActiveAppFlightCache
module SZ = FStar.SizeT
module D = SSProve.Distribution
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module Q = Atlas.KeySchedule.ActiveAppQuiet
module O = SSProve.Oracle

let exclusive (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (e:C.setup)
  (z:W.state e{Client.both pub clock rd e.kernel (fst (fst z)).world})
  (id:N.sid{Some? (F.lookup id (snd z))}) :
  Lemma (let h = (F.control e z).base.log in Client.fresh id h == None /\ I.replay pub clock rd id h == None) =
  let st,db = fst z in let pc = F.control e z in let w = st.world in
  let Some slot = F.lookup id (snd z) in assert (Ag.linked_at e z id); let Some c = w.at id in
  assert (c.live /\ c.side == N.Server);
  assert (Client.agrees e.kernel (Client.fresh id pc.base.log) (w.at id));
  (match Client.fresh id pc.base.log with | Some _ -> false_elim () | None -> ());
  GI.replay pub clock rd id pc.base.log;
  match I.replay pub clock rd id pc.base.log with | None -> () | Some v ->
    assert (I.agrees (Some v) (w.at id));
    eliminate exists (l:Atlas.KeySchedule.ActiveAgreement.local) (sel:TLS13.Spec.StateMachine.server_handshake_selection) (bit:bool).
      Ag.anchored c.local.conn l sel /\ F.matches slot l /\
      F.tracked (Atlas.KeySchedule.ActiveTraceProjection.trace Ep.project st.past) slot l.shared bit db
    with (assert False)

let command (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (z:W.state e{Client.both pub clock f.reader e.kernel (fst (fst z)).world})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap) /\ Some? (F.lookup id (snd z))}) :
  Lemma (let pc = F.control e z in let a = N.Drive id offered cap in
    Cmd.dispatch keys bs f clock expand limit e rest pc a == Sign.dispatch keys bs f clock expand e rest pc a) =
  exclusive pub clock f.reader e z id;
  let pc = F.control e z in let xs = Reg.leaves (Alias.directory bs) in
  assert (I.prefix_tick pub clock f.reader e.index pc id offered cap == None);
  assert (not (I.eligible_refresh pub clock f.reader xs pc id));
  assert (not (Atlas.KeySchedule.ActiveAppRefusalCommand.selected pub clock f.reader xs pc id));
  let a = N.Drive id offered cap in
  assert (Cmd.dispatch keys bs f clock expand limit e rest pc a == Sign.dispatch keys bs f clock expand e rest pc a) by (
    FStar.Tactics.norm [delta_only [`%Cmd.dispatch;`%Client.dispatch;`%Client.fallback;
      `%Atlas.KeySchedule.ActiveAppRefusalCommand.dispatch;`%I.dispatch;`%Atlas.KeySchedule.ActiveAppRefusalCommand.fallback];iota;zeta];
    FStar.Tactics.smt ())

let installation (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (expand:Write.expansions)
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (limit:nat) (rest:CW.drive e)
  (z:W.state e{Client.both pub clock f.reader e.kernel (fst (fst z)).world})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap)})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server})
  (img:R.image{R.install_at pub clock f.reader (Reg.leaves (Alias.directory bs)) n (F.control e z) id == Some img /\
    R.installing n c.local img}) :
  Tot (d:D.dist (W.branch e){G.coupled e (Cmd.dispatch keys bs f clock expand limit e rest) z (N.Drive id offered cap) 0.0R d /\
    D.probability d Inr? == 0.0R}) =
  let st = fst (fst z) in let pc = F.control e z in let a = N.Drive id offered cap in let xs = Reg.leaves (Alias.directory bs) in
  Q.decide e.limits e.kernel st.world (Q.replay e.limits st.world.public_log) a;
  (match snd (R.replay pub clock f.reader xs id pc.base.log), F.lookup id pc.flights with
   | Some v,Some slot -> assert (v == img /\ (R.WriteInstall? v.R.stage \/ R.ReadInstall? v.R.stage))
   | _,_ -> false_elim ());
  command keys bs f clock expand limit e rest z id offered cap;
  Ag.installation keys bs f clock tail () e z id offered cap c img;
  let u = R.turn keys bs f clock tail () e z id offered cap c img in
  assert (Cmd.dispatch keys bs f clock expand limit e rest pc a == O.Ret (F.control e u));
  GI.deterministic e (Cmd.dispatch keys bs f clock expand limit e rest) z a u

private let writing (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (n:nat)
  (pc:F.state) (id:N.sid) (addr:Write.address{R.locate pub clock rd xs n pc id == Some addr}) :
  Lemma (R.install_at pub clock rd xs n pc id == None /\
    (match snd (R.replay pub clock rd xs id pc.base.log) with | None -> False | Some img -> not (R.Sign? img.stage))) =
  let Some img = snd (R.replay pub clock rd xs id pc.base.log) in let Some slot = F.lookup id pc.flights in
  match img.stage,slot.progress with | R.Extensions,F.Hellos | R.Certificate,F.Extensions _ | R.Verify,F.Signature _ _ -> ()

let protected_write (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (expand:Write.expansions)
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (limit:nat) (rest:CW.drive e)
  (z:W.state e{Client.both pub clock f.reader e.kernel (fst (fst z)).world})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap)})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server})
  (addr:Write.address{R.locate pub clock f.reader (Reg.leaves (Alias.directory bs)) n (F.control e z) id == Some addr /\
    Write.selected c.local addr.msg /\ c.local.pc == Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick addr.ticks)})
  (slot:F.entry{F.lookup id (snd z) == Some slot /\ Write.aligned c.local addr.msg slot /\
    Write.keys_for c.local addr.alg slot (expand addr.alg)}) :
  Tot (d:D.dist (W.branch e){G.coupled e (Cmd.dispatch keys bs f clock expand limit e rest) z (N.Drive id offered cap) 0.0R d /\
    D.probability d Inr? == 0.0R}) =
  let st = fst (fst z) in let pc = F.control e z in let a = N.Drive id offered cap in let xs = Reg.leaves (Alias.directory bs) in
  Q.decide e.limits e.kernel st.world (Q.replay e.limits st.world.public_log) a;
  command keys bs f clock expand limit e rest z id offered cap;
  writing pub clock f.reader xs n pc id addr;
  let u = Ag.protected_turn keys bs f clock tail () e z id offered cap c addr.msg addr.ticks addr.alg (expand addr.alg) slot in
  assert (Cmd.dispatch keys bs f clock expand limit e rest pc a == O.Ret (F.control e u));
  GI.deterministic e (Cmd.dispatch keys bs f clock expand limit e rest) z a u

module Sig = Atlas.KeySchedule.ActiveSigningLaw
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Instr = Atlas.KeySchedule.ActiveCredentialProgram
module T = Atlas.KeySchedule.ActiveChronology
module E = SSProve.Stopped
module B = TLS13.Bytes

private let length (data:B.bytes) (n:nat{n <= B.length data}) : Lemma (B.length (B.take n data) == n) = ()

let signing (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid})
  (expand:Write.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (limit:nat) (rest:CW.drive e)
  (z:W.state e{Client.both pub clock f.reader e.kernel (fst (fst z)).world})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap)})
  (img:R.image{img.stage == R.Sign /\ snd (R.replay pub clock f.reader (Reg.leaves (Alias.directory bs)) id (F.control e z).base.log) == Some img})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server /\ c.local.pc == Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick img.ticks)})
  (b:Alias.binding keys{Server.by_leaf bs img.chain == Some b /\ Server.route bs c.local == Some b})
  (src:Atlas.KeySchedule.ActiveAuthBranches.source{src == Server.source keys b c.local.conn.cs_model.model_config /\ Sign.sign_entry n src c.local})
  (v:F.entry{F.lookup id (snd z) == Some v /\ v.progress == F.Certificate (F.transcript c.local) /\
    Write.keys_for c.local img.alg v (expand img.alg)}) :
  Tot (d:D.dist (W.branch e){G.coupled e (Cmd.dispatch keys bs f clock expand limit e rest) z (N.Drive id offered cap) 0.0R d /\
    D.probability d Inr? == 0.0R}) =
  [@@FStar.Attributes.inline_let_vc] let st = fst (fst z) in
  [@@FStar.Attributes.inline_let_vc] let db = snd (fst z) in
  [@@FStar.Attributes.inline_let_vc] let pc = F.control e z in let w = st.world in let a = N.Drive id offered cap in
  Q.decide e.limits e.kernel w (Q.replay e.limits w.public_log) a;
  command keys bs f clock expand limit e rest z id offered cap;
  let ep = c.local in let av = min offered (B.length c.pending) in let work = min e.limits.per_drive w.work_left in
  let input = B.take av c.pending in length c.pending av;
  [@@FStar.Attributes.inline_let_vc] let sign = f.protected.signing in
  [@@FStar.Attributes.inline_let_vc] let weight = f.policy w.rng 32 in
  [@@FStar.Attributes.inline_let_vc] let draw = Instr.signing_draw Atlas.KeySchedule.ActivePrefix.signing_nonces weight in
  [@@FStar.Attributes.inline_let_vc] let emit = Sig.run sign src ep img.ticks av cap in
  [@@FStar.Attributes.inline_let_vc] let finish = T.drive_result e.kernel st id c av cap work a in
  Sign.routed keys bs f clock tail () ep b src w.rng input cap work;
  Sign.issue_map sign src ep img.ticks av cap work weight;
  let base:D.dist (N.quantum Ep.local N.Server av cap) = e.kernel.drive c.side ep w.rng input cap work in
  let mapped:D.dist (N.quantum Ep.local N.Server av cap) = D.map emit draw in
  T.driven_step e.limits e.kernel st id offered cap c;
  Atlas.KeySchedule.ActiveAppRefusedTurn.change_draw base mapped finish (T.step e.limits e.kernel st a);
  let t = F.transcript ep in let cmd = Sign.command sign src.signer f.policy e.index pc id offered cap img.ticks v t in
  assert (Cmd.dispatch keys bs f clock expand limit e rest pc a == cmd);
  [@@FStar.Attributes.inline_let_vc] let answer nonce : E.result (F.state & TLS.Components.state) =
    E.Normal (Sign.observed e.index pc id offered cap img.ticks v (Atlas.KeySchedule.ActiveSigningCall.observed src.signer (sign t) nonce),db) in
  let tag (nonce:option Atlas.KeySchedule.Signing.nonce) : b:W.branch e{let bd = W.boundary e b in
    finish (emit nonce) == D.Return (fst bd) /\ snd bd == answer nonce /\ Inl? b} =
    let u = Ag.signing sign e z id offered cap c src img.ticks img.alg (expand img.alg) v nonce in
    let q = Sig.sample sign src ep img.ticks av cap nonce in
    assert (emit nonce == q);
    assert (finish q == D.Return (fst (fst u)));
    assert (E.Normal (F.control e u,snd (fst u)) == answer nonce);
    assert (W.boundary e (Inl u) == (fst (fst u),answer nonce)); Inl u in
  let right (r:E.result (F.state & TLS.Components.state) -> Tot real) :
    Lemma (D.expect (E.run cmd (C.step e) db) r == D.expect draw (fun x -> r (answer x))) =
    Sign.score sign src.signer f.policy e pc id offered cap img.ticks v t db r in
  FStar.Classical.forall_intro right;
  let d = Sign.sample_law #(option Atlas.KeySchedule.Signing.nonce) #(N.quantum Ep.local N.Server av cap) #(T.state Ep.local)
    #(E.result (F.state & TLS.Components.state)) #(W.branch e) draw emit finish tag
    (fun b -> fst (W.boundary e b)) (fun b -> snd (W.boundary e b)) Inr? answer (T.step e.limits e.kernel st a) (E.run cmd (C.step e) db) () in
  d
