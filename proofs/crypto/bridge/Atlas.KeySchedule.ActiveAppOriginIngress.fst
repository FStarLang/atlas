module Atlas.KeySchedule.ActiveAppOriginIngress

open FStar.Real
module D = SSProve.Distribution
module E = SSProve.Stopped
module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Init = Atlas.KeySchedule.ActiveServerStartupInstance
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module Hello = Atlas.KeySchedule.ActiveServerHelloRead
module T = Atlas.KeySchedule.ActiveChronology
module C = Atlas.KeySchedule.ActiveAppController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module W = Atlas.KeySchedule.ActiveAppOriginWalk
module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module Cmd = Atlas.KeySchedule.ActiveAppDispatchNormal
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Sign = Atlas.KeySchedule.ActiveAppWriterSign
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Q = Atlas.KeySchedule.ActiveAppQuiet
module SZ = FStar.SizeT
module B = TLS13.Bytes
module ST = TLS13.Impl.Server.Types
module M = TLS13.Messages

let unissued (ep:Ep.local) = None? ep.conn.cs_model.model_handshake.hs_server_hello

private let read (reader:Read.reader) (ep:Ep.local{Read.selected ep /\ unissued ep}) (input:B.bytes) (cap:nat) :
  Lemma (unissued (Read.issue reader ep input cap).local') =
  let Ep.Server (Atlas.KeySchedule.ActiveServerClock.Read _) = ep.pc in
  let r = Atlas.KeySchedule.ActiveReadSchedule.receive input ep.physical ep.ahead Hello.capacity (SZ.v reader.fuel) reader.width in
  if r.left > 0 then (
    let v = Atlas.KeySchedule.Encoding.from_bytes r.buffered in
    let status,n,msg = Hello.dispatch reader.decode (Hello.ready ep.conn) v in
    match status,msg with | ST.StepOk,Some (M.TlsHandshake (M.ClientHello _))
    | ST.StepOk,Some M.TlsChangeCipherSpec | ST.ConnectionFailed,Some (M.TlsAlert _) | _,_ -> ())

let rec replay (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (id:N.sid) (log:N.history) :
  Lemma (ensures (match I.replay pub clock rd id log with | Some v -> unissued v.ep | None -> True)) (decreases log) =
  match log with | [] -> () | (act,reply)::prior ->
  replay pub clock rd id prior;
  let old = I.replay pub clock rd id prior in
  match act,reply with
  | N.Start role name,N.Started _ -> (match role,I.certificate pub.certificates name with | N.Server,Some _ | _,_ -> ())
  | N.Feed _ _,N.Ok -> (match old with | None | Some _ -> ())
  | N.Drive j offered cap,N.Output _ _ -> if j = id then (match old with | None -> () | Some v ->
    let input = B.take (min offered (B.length v.pending)) v.pending in
    if not (Init.select v.ep) && not (Init.awaits_hello v.ep) && Read.selected v.ep then read rd v.ep input cap)
  | _,_ -> ()

private let length (data:B.bytes) (av:nat{av <= B.length data}) : Lemma (B.length (B.take av data) == av) = ()

let deterministic (e:C.setup) (go:CW.drive e) (z:W.state e) (a:N.action{CW.enabled e (F.control e z) a})
  (u:W.state e{T.step e.limits e.kernel (fst (fst z)) a == D.Return (fst (fst u)) /\
    E.run (go (F.control e z) a) (C.step e) (snd (fst z)) == D.Return (E.Normal (F.control e u,snd (fst u)))}) :
  Tot (d:D.dist (W.branch e){G.coupled e go z a 0.0R d /\ D.probability d Inr? == 0.0R}) =
  D.Return (Inl u)

let prefix (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid}) (expand:Atlas.KeySchedule.ActiveAppProtectedWrite.expansions)
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (limit:nat) (rest:CW.drive e)
  (z:W.state e{let w = (fst (fst z)).world in Client.tracks e.kernel w /\ I.tracks pub clock f.reader w})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap)})
  (s:F.state{I.prefix_tick pub clock f.reader e.index (F.control e z) id offered cap == Some s}) :
  Tot (d:D.dist (W.branch e){G.coupled e (Cmd.dispatch keys bs f clock expand limit e rest) z (N.Drive id offered cap) 0.0R d /\
    D.probability d Inr? == 0.0R}) =
  let st = fst (fst z) in let w = st.world in let pc = F.control e z in let a = N.Drive id offered cap in
  let xs = Reg.leaves (Alias.directory bs) in
  let Some v = I.replay pub clock f.reader id pc.base.log in assert (I.agrees (Some v) (w.at id)); let Some c = w.at id in
  replay pub clock f.reader id pc.base.log;
  assert (Ag.linked_at e z id);
  (match F.lookup id (snd z) with | Some slot ->
    eliminate exists (l:Atlas.KeySchedule.ActiveAgreement.local) (sel:TLS13.Spec.StateMachine.server_handshake_selection) (bit:bool).
      Ag.anchored c.local.conn l sel /\ F.matches slot l /\
      F.tracked (Atlas.KeySchedule.ActiveTraceProjection.trace Ep.project st.past) slot l.shared bit (snd (fst z))
    with (assert False) | None -> ());
  I.provisioned keys bs f clock tail ();
  Q.decide e.limits e.kernel w (Q.replay e.limits w.public_log) a;
  let av = min offered (B.length c.pending) in let work = min e.limits.per_drive w.work_left in let input = B.take av c.pending in
  length c.pending av;
  let Some q = I.drive f.reader v.ep input cap in
  Client.server_command pub time clock f.reader xs f.hello f.policy f.p256 limit e (Sign.dispatch keys bs f clock expand e rest) z id offered cap;
  let u = I.prefix_turn pub clock f.reader e z id offered cap s in
  T.driven_step e.limits e.kernel st id offered cap c;
  assert (e.kernel.drive c.side c.local w.rng input cap work == D.Return q);
  assert (fst (fst u) == T.driven e.kernel st id c av cap work a q);
  Ag.server_frame e z id offered cap c q u;
  assert (Cmd.dispatch keys bs f clock expand limit e rest pc a == SSProve.Oracle.Ret s);
  deterministic e (Cmd.dispatch keys bs f clock expand limit e rest) z a u
