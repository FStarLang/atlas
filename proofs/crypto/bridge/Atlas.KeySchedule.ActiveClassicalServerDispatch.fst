module Atlas.KeySchedule.ActiveClassicalServerDispatch

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Read = Atlas.KeySchedule.ActiveServerFinishedIngress
module Dsp = Atlas.KeySchedule.ActiveClassicalWriterDispatch
module Live = Atlas.KeySchedule.ActiveClassicalLiveWriter
module Q = Atlas.KeySchedule.ActivePairWriterDispatch
module V = Atlas.KeySchedule.ActivePairWriterState
module Room = Atlas.KeySchedule.ActivePairWriterRoom
module J = Atlas.KeySchedule.ActivePairJointState
module K = Atlas.KeySchedule.ActivePairInstalledKernel
module A = Atlas.KeySchedule.ActivePairInstalledInduction
module T = Atlas.KeySchedule.ActiveChronology
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Alias = Atlas.KeySchedule.ActiveAliases
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module CS = TLS13.Spec.StateMachine
module L = FStar.List.Tot
module B = TLS13.Bytes
module SZ = FStar.SizeT

let slot (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time TB.limit) (fuel:SZ.t) (rest:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (d:Read.decoder) (g:J.issued) (#db:Type0) (x:A.context g db) (t:K.tools g{K.agrees x t})
  (cred:Alias.binding s{L.memP cred bs /\ (match g.src.cfg.config_server with | Some cfg ->
    cfg.CS.server_credential_identity == cred.leaf | _ -> False) /\ g.src.cred == Alias.credential cred})
  (w:V.progress) (st:T.state E.local{st.world.work_left > 0}) (o c:nat)
  (cell:N.cell E.local{st.world.at g.server == Some cell /\
    Room.active g.src g.alg g.kc g.ks g.handle g.ingress w cell.local}) :
  Lemma (requires x.k == EP.kernel s bs f fuel (Read.kernel f.protected.installs d f.mac g.profile.width g.profile.other rest) () /\
    x.tools.writer.policy st.world.rng 32 == f.policy st.world.rng 32)
    (ensures exists i. K.dispatches x t st o c i) =
  let ep = cell.local in let p = g.profile in let tail = Read.kernel f.protected.installs d f.mac p.width p.other rest in
  let action = Dsp.action g w ep in
  let i : K.inputs = {history=[]; net=B.empty; app=B.empty; action} in
  let input = B.take (min o (B.length cell.pending)) cell.pending in let work = min x.b.per_drive st.world.work_left in
  let cv = x.tools.writer.input in let h = st.world.rng in
  (match w with
   | V.Live v -> Live.live s bs f fuel tail () g t v ep cred h input c work cv
   | _ ->
     let Some v = V.tail_cursor g.ingress w in
     (match v.phase with | Atlas.KeySchedule.ActivePairServerTail.Read | Atlas.KeySchedule.ActivePairServerTail.Probe
       | Atlas.KeySchedule.ActivePairServerTail.Install -> ());
     Q.after_finished g.src g.alg g.kc v ep action t.chain input c [] p.width p.other B.empty B.empty cv (f.policy h 32);
     Dsp.after_finished s bs f fuel rest () d g v ep h input c work);
  introduce exists i. K.dispatches x t st o c i with i and ()

module Tools = Atlas.KeySchedule.ActivePairFlightTools
module P = Atlas.KeySchedule.ActivePairPendingKeys
module R = Atlas.KeySchedule.ActivePairReaderState
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Mac = Atlas.KeySchedule.ActiveFinished

let selected (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time TB.limit) (fuel:SZ.t) (rest:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (d:Read.decoder) (g:J.issued) (#db:Type0) (x:A.context g db) (t:K.tools g{K.agrees x t})
  (m:Tools.material{g.src.cred == m.server}) (capacity:nat)
  (name:B.bytes{N.lookup name (Alias.directory bs) == Some m.server})
  (w:V.progress) (rd:R.result) (r:nat) (pc:option Setup.cursor) (seen:list Mac.word) (st:T.state E.local) (o c:nat) :
  Lemma (requires x.k == EP.kernel s bs f fuel (Read.kernel f.protected.installs d f.mac g.profile.width g.profile.other rest) () /\
    x.tools == Tools.provision g.alg g.profile.cfg capacity x.b.actions m f.policy /\
    (match g.src.cfg.config_server with | Some cfg -> cfg.CS.server_credential_identity == m.server.identity | _ -> False) /\
    (match pc with | None -> A.case_at x r rd w seen st g.server o c
     | Some cur -> P.case_at x r cur rd w seen st g.server o c))
    (ensures exists i. K.dispatches x t st o c i) =
  let cred = Alias.registered s bs name m.server in
  let Some cell = st.world.at g.server in
  (match pc with | None | Some _ -> ());
  Room.selected g.server g.server_point (Room.active g.src g.alg g.kc g.ks g.handle g.ingress w) st st cell;
  slot s bs f fuel rest () d g x t cred w st o c cell
