module Atlas.KeySchedule.ActiveAppReplayWalk

open FStar.Real
module B = Atlas.KeySchedule.ActiveAppBackedWalk
module RD = Atlas.KeySchedule.ActiveAppReplayDomain
module First = Atlas.KeySchedule.ActiveAppFirstInstallReplay
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Origin = Atlas.KeySchedule.ActiveAppOriginWalk
module R = Atlas.KeySchedule.ActiveAppOriginRouting
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module F = Atlas.KeySchedule.ActiveAppFlightCache
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module C = Atlas.KeySchedule.ActiveAppController
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module SZ = FStar.SizeT
module D = SSProve.Distribution
module Seed = Atlas.KeySchedule.ActiveAppClientOfferSeed
module Tracks = Atlas.KeySchedule.ActiveAppClientTracks
module CD = Atlas.KeySchedule.ActiveAppClientDispatch
module KT = Atlas.KeySchedule.ActiveAppClientKeyTurn
module RT = Atlas.KeySchedule.ActiveAppClientReadTurn
module MT = Atlas.KeySchedule.ActiveAppClientMissTurn
module Apart = Atlas.KeySchedule.ActiveAppApart
module RS = Atlas.KeySchedule.ActiveAppReadSim
module E = SSProve.Stopped
module Names = Atlas.KeySchedule.ActiveAppClientNames
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module SC = Atlas.KeySchedule.ActiveAppSeedCells
module MCov = Atlas.KeySchedule.ActiveAppMissCovered
module Live = Atlas.KeySchedule.ActiveAppClientLive

let replay (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\ Atlas.KeySchedule.ActiveTranscriptBounds.limit <= n /\
    n == Atlas.KeySchedule.ActiveTranscriptBounds.limit /\ Atlas.KeySchedule.ClientCertificate.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget /\ Tl.served f sh tail})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.pub == pub}) :
  dom:B.domain e{(forall s. dom.B.hold s) /\ (forall (st:T.state Ep.local). dom.ok st <==>
    RD.domain pub clock f.reader e.kernel st.world /\
    First.tracks pub clock f.reader (Reg.leaves (Alias.directory bs)) n st.world /\ Seed.tracks st.world /\
    Tracks.ok f.profiles clock st /\ Names.tracks e.kernel st.world /\
    Tl.tracks pub clock f.reader (Reg.leaves (Alias.directory bs)) sh.Tl.decoder f.mac sh.Tl.width (SZ.v sh.Tl.other) st.world /\
    SC.held st /\ Live.live f.profiles clock st)} =
  I.provisioned keys bs f clock tail ();
  let xs = Reg.leaves (Alias.directory bs) in
  [@@FStar.Attributes.inline_let_vc] let first (st:T.state Ep.local) = First.tracks pub clock f.reader xs n st.world in
  [@@FStar.Attributes.inline_let_vc] let tl (st:T.state Ep.local) = Tl.tracks pub clock f.reader xs sh.Tl.decoder f.mac sh.Tl.width (SZ.v sh.Tl.other) st.world in
  [@@FStar.Attributes.inline_let_vc] let ok (st:T.state Ep.local) = RD.domain pub clock f.reader e.kernel st.world /\ first st /\
    Seed.tracks st.world /\ Tracks.ok f.profiles clock st /\ Names.tracks e.kernel st.world /\ tl st /\ SC.held st /\ Live.live f.profiles clock st in
  let start () : Lemma (ok (fst (fst (Origin.initial e)))) =
    I.initial pub clock f.reader e.limits; Seed.initial #Ep.local e.limits;
    assert ((fst (fst (Origin.initial e))).world == N.initial e.limits);
    Tracks.initial f.profiles clock (fst (fst (Origin.initial e)));
    Names.initial e.kernel e.limits;
    Tl.initial pub clock f.reader xs sh.Tl.decoder f.mac sh.Tl.width (SZ.v sh.Tl.other) e.limits;
    SC.held_initial (fst (fst (Origin.initial e)));
    Live.initial f.profiles clock e.limits (fst (fst (Origin.initial e))) in
  let round (st:T.state Ep.local{ok st}) (a:N.action) :
    Lemma (D.supported (T.step e.limits e.kernel st a) (fun u -> ok u)) =
    [@@FStar.Attributes.inline_let_vc] let d = T.step e.limits e.kernel st a in
    RD.round pub clock f.reader e.limits e.kernel st a;
    First.round keys bs f clock tail () e.limits st.world a;
    Atlas.KeySchedule.ActivePairStartupResidual.pull d (fun u -> u.T.world) (First.tracks pub clock f.reader xs n);
    Seed.round e.limits e.kernel st.world a;
    Atlas.KeySchedule.ActivePairStartupResidual.pull d (fun u -> u.T.world) (Seed.tracks #Ep.local);
    Tracks.round keys bs f clock tail () e.limits e.pr e.parse st a;
    D.supported_conj d (fun u -> first u) (fun u -> Seed.tracks u.T.world);
    let mid (u:T.state Ep.local) : prop = first u /\ Seed.tracks u.world in
    D.supported_conj d mid (Tracks.ok f.profiles clock);
    let base (u:T.state Ep.local) : prop = RD.domain pub clock f.reader e.kernel u.world in
    let extra (u:T.state Ep.local) = mid u /\ Tracks.ok f.profiles clock u in
    D.supported_conj d base extra;
    Names.round e.limits e.kernel st.world a;
    Atlas.KeySchedule.ActivePairStartupResidual.pull d (fun u -> u.T.world) (Names.tracks e.kernel);
    D.supported_conj d (fun u -> base u /\ extra u) (fun u -> Names.tracks e.kernel u.T.world);
    Tl.shaped keys bs f clock sh tail () e.limits st.world a;
    Atlas.KeySchedule.ActivePairStartupResidual.pull d (fun u -> u.T.world) (Tl.tracks pub clock f.reader xs sh.Tl.decoder f.mac sh.Tl.width (SZ.v sh.Tl.other));
    D.supported_conj d (fun u -> (base u /\ extra u) /\ Names.tracks e.kernel u.T.world) tl;
    SC.kernel keys bs f clock tail (); SC.held_round e.limits e.kernel st a;
    D.supported_conj d (fun u -> ((base u /\ extra u) /\ Names.tracks e.kernel u.T.world) /\ tl u) SC.held;
    Live.round keys bs f clock tail () e.limits st a;
    D.supported_conj d (fun u -> (((base u /\ extra u) /\ Names.tracks e.kernel u.T.world) /\ tl u) /\ SC.held u) (Live.live f.profiles clock);
    D.supported_mono d (fun u -> ((((base u /\ extra u) /\ Names.tracks e.kernel u.T.world) /\ tl u) /\ SC.held u) /\ Live.live f.profiles clock u) (fun u -> ok u) in
  let transfer (x:T.state Ep.local{ok x}) (y:T.state Ep.local{Atlas.KeySchedule.ActiveAppReachableCells.matches x y}) :
    Lemma (ok y) =
    First.transfer pub clock f.reader xs n x y; Seed.transfer pub clock f.reader x y;
    Tracks.transfer pub f.reader f.profiles clock x y; Names.transfer e.kernel x y;
    Tl.transfer pub clock f.reader xs sh.Tl.decoder f.mac sh.Tl.width (SZ.v sh.Tl.other) x y;
    SC.held_transfer x y; Live.transfer f.profiles clock x y;
    RD.transfer pub clock f.reader e.kernel x.world y.world
      (fun id -> Atlas.KeySchedule.ActiveAppReachableCells.at x y id) in
  Atlas.KeySchedule.ActiveAppReachableCells.domain e ok start round transfer

private let certificate_receipt (ep:Ep.local) (v:F.entry) (t:TLS13.Bytes.bytes) :
  Lemma (requires Atlas.KeySchedule.ActiveAppWriterAgreement.signature_receipt ep v /\ v.F.progress == F.Certificate t)
    (ensures F.transcript ep == t) = ()

let route (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (j:nat) (pc:F.state) (a:N.action) =
  match a with
  | N.Drive id offered cap -> R.select pub clock f.reader (Reg.leaves (Alias.directory bs)) j pc id offered cap
  | _ -> R.Remaining

module Writer = Atlas.KeySchedule.ActiveAppWriterReplay
module OW = Atlas.KeySchedule.ActiveAppOriginWriter

let installation (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (pc:F.state) (a:N.action) =
  match a with | N.Drive id _ _ ->
    (match Writer.install_at pub clock f.reader (Reg.leaves (Alias.directory bs)) n pc id with
     | Some p -> if n >= 16762 then Some p else None
     | None -> None)
  | _ -> None

private let covered (msg:Write.message) = Write.Extensions? msg || Write.Certificate? msg

let protected (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (pc:F.state) (a:N.action) =
  match a with | N.Drive id _ _ ->
    (match Writer.locate pub clock f.reader (Reg.leaves (Alias.directory bs)) n pc id with
     | Some addr -> if n >= 16762 && covered addr.msg then Some addr else None
     | None -> None)
  | _ -> None

module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Bytes = TLS13.Bytes
module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement

private let signing (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (pc:F.state) (a:N.action) =
  match a with | N.Drive id _ _ ->
    (match snd (Writer.replay pub clock f.reader (Reg.leaves (Alias.directory bs)) id pc.base.log),F.lookup id pc.flights with
     | Some img,Some slot -> (match img.Writer.stage,slot.F.progress with
       | Writer.Sign,F.Certificate t ->
         n >= 16762 && Some? (Server.by_leaf bs img.Writer.chain) && Bytes.length t <= n
       | _,_ -> false)
     | _,_ -> false)
  | _ -> false

private let verify_at (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (pc:F.state) (a:N.action) =
  match a with | N.Drive id _ _ ->
    (match Writer.locate pub clock f.reader (Reg.leaves (Alias.directory bs)) n pc id with
     | Some addr -> Write.Verify? addr.Write.msg && First.verify_table n
     | None -> false)
  | _ -> false

private let finish_at (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (pc:F.state) (a:N.action) =
  match a with | N.Drive id _ _ ->
    (match snd (Writer.replay pub clock f.reader (Reg.leaves (Alias.directory bs)) id pc.base.log),F.lookup id pc.flights with
     | Some img,Some slot -> First.verify_table n && Writer.Finished? img.Writer.stage && F.Signed? slot.F.progress
     | _,_ -> false)
  | _ -> false

let handled #pub #time #n #count keys bs (f:End.parameters pub time n) clock pc a =
  Some? (installation #pub #time #n #count keys bs f clock pc a) ||
  Some? (protected keys bs f clock pc a) || signing keys bs f clock pc a || verify_at keys bs f clock pc a || finish_at keys bs f clock pc a

private let verify_cursor (pub:N.public_setup) (clock:SZ.t) (rd:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (xs:list Reg.leaf) (n:nat) (s:F.state) (id:N.sid) (addr:Write.address{Write.Verify? addr.msg /\
    Writer.locate pub clock rd xs n s id == Some addr}) :
  Lemma ((match snd (Writer.replay pub clock rd xs id s.base.log) with | Some img -> img.Writer.stage == Writer.Verify /\
    img.Writer.ticks == addr.ticks /\ img.Writer.alg == addr.alg | _ -> False) /\
    (match F.lookup id s.flights with | None -> False | Some slot ->
    match slot.F.progress with | F.Signature prior bytes -> addr.msg == Write.Verify bytes /\
      Bytes.length prior + 8 + Bytes.length bytes <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len | _ -> False)) =
  let Some img = snd (Writer.replay pub clock rd xs id s.base.log) in let Some slot = F.lookup id s.flights in
  match img.Writer.stage,slot.F.progress with | Writer.Extensions,F.Hellos | Writer.Certificate,F.Extensions _ |
    Writer.Verify,F.Signature _ _ | _,_ -> ()

private let installed_image (pub:N.public_setup) (clock:SZ.t) (rd:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (xs:list Reg.leaf) (n:nat) (s:F.state) (id:N.sid) (v:Writer.image{Writer.install_at pub clock rd xs n s id == Some v}) :
  Lemma (snd (Writer.replay pub clock rd xs id s.base.log) == Some v /\ (Writer.WriteInstall? v.stage \/ Writer.ReadInstall? v.stage)) =
  let Some img = snd (Writer.replay pub clock rd xs id s.base.log) in let Some slot = F.lookup id s.flights in ()

private let write_image (pub:N.public_setup) (clock:SZ.t) (rd:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (xs:list Reg.leaf) (n:nat) (s:F.state) (id:N.sid)
  (addr:Write.address{Writer.locate pub clock rd xs n s id == Some addr /\ covered addr.msg}) :
  Lemma (match snd (Writer.replay pub clock rd xs id s.base.log),F.lookup id s.flights with
    | Some v,Some slot -> v.Writer.alg == addr.alg /\ v.Writer.ticks == addr.ticks /\
      (match addr.msg with | Write.Extensions -> v.Writer.stage == Writer.Extensions /\ F.Hellos? slot.F.progress
       | Write.Certificate chain -> v.Writer.stage == Writer.Certificate /\ chain == v.Writer.chain /\
         F.Extensions? slot.F.progress | _ -> False)
    | _,_ -> False) =
  let Some v = snd (Writer.replay pub clock rd xs id s.base.log) in let Some slot = F.lookup id s.flights in
  match v.Writer.stage,slot.F.progress with | Writer.Extensions,F.Hellos | Writer.Certificate,F.Extensions _ | Writer.Verify,F.Signature _ _ | _,_ -> ()

private let limited (#pub:N.public_setup) (#time:SZ.t) (#n:nat{n == Atlas.KeySchedule.ActiveTranscriptBounds.limit})
  (f:End.parameters pub time n) : g:End.parameters pub time Atlas.KeySchedule.ActiveTranscriptBounds.limit{g == f} = f

// Registered clients' later drives (offer, DH, key installation, protected
// reads, including X25519 reads served through Core on a cache miss) are
// served by the verified client dispatchers, ahead of the writer-side
// controller.
let chosen (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t) (parse:TLS.Check.transcript) (d:N.directory) (j:nat) (pc:F.state) (a:N.action) =
  if SZ.v clock > 0 then (match RT.select rt f clock d j pc a with | Some next -> Some next | None ->
    match MT.select rt f clock parse d j pc a with | Some _ -> Some pc | None ->
    match KT.select f.profiles clock j pc a with
    | Some next -> Some next | None -> CD.select f clock j pc a) else None

let controller (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (rt:RS.tools) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) : CW.drive e =
  let go = Fin.controller keys bs f clock expand limit e rest in
  if SZ.v clock > 0 then RT.dispatch rt f clock e (MT.dispatch rt f clock e (KT.dispatch f.profiles clock e (CD.dispatch f clock e go))) else go

let cost (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape)
  (profile:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\ Atlas.KeySchedule.ActiveTranscriptBounds.limit <= n /\
    n == Atlas.KeySchedule.ActiveTranscriptBounds.limit /\ Atlas.KeySchedule.ClientCertificate.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget /\ Tl.served f sh tail})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.pub == pub})
  (residual:B.costs e (replay keys bs f clock tail sh profile e)) : B.costs e (replay keys bs f clock tail sh profile e) =
  fun z a -> let pc = F.control e z in
    if Some? (chosen rt f clock e.parse e.kernel.N.credentials e.index pc a) then
      (if SZ.v clock > 0 && None? (RT.select rt f clock e.kernel.N.credentials e.index pc a) then
        (if Some? (MT.select rt f clock e.parse e.kernel.N.credentials e.index pc a) then MT.risk rt f clock e z a
         else if None? (KT.select f.profiles clock e.index pc a) then CD.risk f clock e z a else 0.0R) else 0.0R) else
    R.charge f.x f.policy pc (snd (fst z)) (C.shares e (fst z)) (route keys bs f clock e.index pc a)
      (if handled keys bs f clock pc a then 0.0R else residual z a)

private let install_branch (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (u:unit{not TLS13.KEX.client_offers_hybrid}) (expand:Write.expansions)
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (limit:nat) (rest:CW.drive e)
  (z:Origin.state e{Atlas.KeySchedule.ActiveAppClientReplay.both pub clock f.reader e.kernel (fst (fst z)).world})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap)})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server})
  (img:Writer.image{Writer.install_at pub clock f.reader (Reg.leaves (Alias.directory bs)) n (F.control e z) id == Some img /\
    Writer.installing n c.local img}) :
  Tot (d:D.dist (Origin.branch e){G.coupled e (Fin.controller keys bs f clock expand limit e rest) z (N.Drive id offered cap) 0.0R d}) =
  let fin = Fin.dispatch pub clock f.reader (Reg.leaves (Alias.directory bs)) f.protected.finished f.mac e rest in
  OW.installation keys bs f clock tail u expand e limit fin z id offered cap c img

private let inner (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\ Atlas.KeySchedule.ActiveTranscriptBounds.limit <= n /\
    n == Atlas.KeySchedule.ActiveTranscriptBounds.limit /\ Atlas.KeySchedule.ClientCertificate.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget /\ Tl.served f sh tail})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.pub == pub /\ e.dh == f.x /\
    Atlas.KeySchedule.Primitives.agrees n e.pr /\ Atlas.KeySchedule.Transcript.agrees n e.parse})
  (expand:Write.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) (rest:CW.drive e)
  (residual:B.costs e (replay keys bs f clock tail sh () e))
  (other:(z:B.state e (replay keys bs f clock tail sh () e) -> a:N.action{CW.enabled e (F.control e z) a /\
      R.Remaining? (route keys bs f clock e.index (F.control e z) a) /\
      not (handled keys bs f clock (F.control e z) a) /\ chosen rt f clock e.parse e.kernel.N.credentials e.index (F.control e z) a == None} ->
    Tot (d:D.dist (Origin.branch e){G.coupled e (Fin.controller keys bs f clock expand limit e rest) z a (residual z a) d})))
  (z:B.state e (replay keys bs f clock tail sh () e))
  (a:N.action{CW.enabled e (F.control e z) a /\ chosen rt f clock e.parse e.kernel.N.credentials e.index (F.control e z) a == None}) :
  Tot (d:D.dist (Origin.branch e){let pc = F.control e z in G.coupled e (Fin.controller keys bs f clock expand limit e rest) z a
      (R.charge f.x f.policy pc (snd (fst z)) (C.shares e (fst z)) (route keys bs f clock e.index pc a)
        (if handled keys bs f clock pc a then 0.0R else residual z a)) d}) =
  match a with
    | N.Drive id offered cap ->
      let fin = Fin.dispatch pub clock f.reader (Reg.leaves (Alias.directory bs)) f.protected.finished f.mac e rest in
      let pc = F.control e z in let xs = Reg.leaves (Alias.directory bs) in
      let selected = installation keys bs f clock pc a in
      let write = protected keys bs f clock pc a in
      let cost = if handled keys bs f clock pc a then 0.0R else residual z a in
      assert (chosen rt f clock e.parse e.kernel.N.credentials e.index pc a == None);
      let remaining (_:unit{R.Remaining? (route keys bs f clock e.index pc a)}) :
        Tot (d:D.dist (Origin.branch e){G.coupled e (Fin.controller keys bs f clock expand limit e rest) z a cost d}) =
        let w = (fst (fst z)).world in
        assert (First.agrees n (snd (Writer.replay pub clock f.reader xs id w.public_log)) (w.at id));
        match selected,write with | None,None ->
          if signing keys bs f clock pc a then (
            let Some img = snd (Writer.replay pub clock f.reader xs id w.public_log) in
            let Some slot = F.lookup id (snd z) in let Some cell = w.at id in
            let Some b = Server.by_leaf bs img.chain in
            let src = Server.source keys b cell.local.conn.cs_model.model_config in
            assert (First.signing n cell.local img /\ Atlas.KeySchedule.ActiveAppWriterAgreement.linked_at e z id);
            First.signing_keys n cell.local img slot (Atlas.KeySchedule.ActiveTraceProjection.trace Ep.project (fst (fst z)).past) (snd (fst z));
            let F.Certificate t = slot.progress in
            assert (Ag.signature_receipt cell.local slot /\ Bytes.length t <= n);
            certificate_receipt cell.local slot t;
            assert (F.transcript cell.local == t /\ src.cred.identity == img.chain);
            assert (Write.keys_for cell.local img.alg slot (expand img.alg));
            assert (cost == 0.0R);
            let d = OW.signing keys bs f clock tail () expand e limit fin z id offered cap img cell b src slot in
            assert (G.coupled e (Fin.controller keys bs f clock expand limit e rest) z a 0.0R d) by
              (FStar.Tactics.norm [delta_only [`%Fin.controller];iota;zeta]; FStar.Tactics.smt ());
            d)
          else if verify_at keys bs f clock pc a then (
            let Some addr = Writer.locate pub clock f.reader xs n pc id in
            verify_cursor pub clock f.reader xs n pc id addr;
            let Some cell = w.at id in let Some slot = F.lookup id (snd z) in
            let Some img = snd (Writer.replay pub clock f.reader xs id w.public_log) in
            assert (First.address cell.local img);
            assert (Atlas.KeySchedule.ActiveAppWriterAgreement.linked_at e z id);
            assert (Atlas.KeySchedule.ActiveAppWriterAgreement.signature_receipt cell.local slot);
            let F.Signature prior bytes = slot.progress in
            assert (addr.msg == Write.Verify bytes /\ Bytes.length prior + 8 + Bytes.length bytes <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len);
            Ag.verify_receipt cell.local addr.alg slot prior bytes (expand addr.alg);
            assert (cost == 0.0R);
            let d = OW.protected_write keys bs f clock tail () expand e limit fin z id offered cap cell addr slot in
            assert (G.coupled e (Fin.controller keys bs f clock expand limit e rest) z a 0.0R d) by
              (FStar.Tactics.norm [delta_only [`%Fin.controller];iota;zeta]; FStar.Tactics.smt ());
            d)
          else if finish_at keys bs f clock pc a then (
            let Some img = snd (Writer.replay pub clock f.reader xs id w.public_log) in
            let Some slot = F.lookup id (snd z) in let Some cell = w.at id in
            assert (First.producing n cell.local img);
            First.registered pub clock f.reader xs id w.public_log;
            Reg.registered (Alias.directory bs) img.chain; I.bound bs img.chain;
            let Some cred = Server.by_leaf bs img.chain in
            assert (Ag.linked_at e z id /\ Ag.signature_receipt cell.local slot);
            assert (slot.progress == F.Signed (F.transcript cell.local));
            assert (cost == 0.0R);
            Fin.law keys bs f clock tail () e expand limit rest z id offered cap cell cred slot img ())
          else other z a
        | Some img,_ ->
          installed_image pub clock f.reader xs n pc id img;
          let Some cell = w.at id in
          assert (Writer.installing n cell.local img);
          install_branch keys bs f clock tail () expand e limit rest z id offered cap cell img
        | None,Some addr ->
          assert (Writer.locate pub clock f.reader xs n pc id == Some addr /\ covered addr.Write.msg);
          write_image pub clock f.reader xs n pc id addr;
          let Some img = snd (Writer.replay pub clock f.reader xs id w.public_log) in
          let Some slot = F.lookup id (snd z) in
          let Some cell = w.at id in
          assert (Atlas.KeySchedule.ActiveAppWriterAgreement.linked_at e z id);
          assert (Ag.signature_receipt cell.local slot);
          let ts = Atlas.KeySchedule.ActiveTraceProjection.trace Ep.project (fst (fst z)).past in
          (match addr.Write.msg with | Write.Extensions -> First.extensions cell.local img slot ts (snd (fst z)) (expand img.alg)
           | Write.Certificate _ -> First.certificate_keys cell.local img slot ts (snd (fst z)) (expand img.alg)
           | Write.Verify _ -> false_elim ());
          let d = OW.protected_write keys bs f clock tail () expand e limit fin z id offered cap cell addr slot in
          assert (G.coupled e (Fin.controller keys bs f clock expand limit e rest) z a cost d) by
            (FStar.Tactics.norm [delta_only [`%Fin.controller];iota;zeta]; FStar.Tactics.smt ());
          d in
      R.drive keys bs f clock tail () expand e limit fin z id offered cap cost remaining
    | _ -> other z a

private let fallthrough (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (rt:RS.tools) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (pc:F.state) (a:N.action{CW.enabled e pc a /\ chosen rt f clock e.parse e.kernel.N.credentials e.index pc a == None}) :
  Lemma (controller keys bs f clock rt expand limit e rest pc a == Fin.controller keys bs f clock expand limit e rest pc a) =
  if SZ.v clock > 0 then (
    assert (RT.select rt f clock e.kernel.N.credentials e.index pc a == None /\
      MT.select rt f clock e.parse e.kernel.N.credentials e.index pc a == None /\
      KT.select f.profiles clock e.index pc a == None /\ CD.select f clock e.index pc a == None);
    assert (controller keys bs f clock rt expand limit e rest pc a == Fin.controller keys bs f clock expand limit e rest pc a) by
      (FStar.Tactics.norm [delta_only [`%controller;`%RT.dispatch;`%MT.dispatch;`%KT.dispatch;`%CD.dispatch];iota;zeta];
       FStar.Tactics.smt ()))

private let selecting (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (rt:RS.tools) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (pc:F.state) (a:N.action{CW.enabled e pc a}) :
  Lemma (controller keys bs f clock rt expand limit e rest pc a ==
    RT.dispatch rt f clock e (MT.dispatch rt f clock e (KT.dispatch f.profiles clock e (CD.dispatch f clock e (Fin.controller keys bs f clock expand limit e rest)))) pc a) =
  assert (controller keys bs f clock rt expand limit e rest pc a ==
    RT.dispatch rt f clock e (MT.dispatch rt f clock e (KT.dispatch f.profiles clock e (CD.dispatch f clock e (Fin.controller keys bs f clock expand limit e rest)))) pc a) by
    (FStar.Tactics.norm [delta_only [`%controller];iota;zeta]; FStar.Tactics.smt ())

private let bypass (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock == 0}) (rt:RS.tools) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (pc:F.state) (a:N.action{CW.enabled e pc a}) :
  Lemma (controller keys bs f clock rt expand limit e rest pc a == Fin.controller keys bs f clock expand limit e rest pc a) =
  assert (controller keys bs f clock rt expand limit e rest pc a == Fin.controller keys bs f clock expand limit e rest pc a) by
    (FStar.Tactics.norm [delta_only [`%controller];iota;zeta]; FStar.Tactics.smt ())

let normalized (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (rt:RS.tools) (expand:Write.expansions)
  (limit:nat{not TLS13.KEX.client_offers_hybrid}) (e:C.setup) (rest:CW.drive e)
  (norm:Atlas.KeySchedule.ActiveAppBackedController.normalized e rest) :
  Atlas.KeySchedule.ActiveAppBackedController.normalized e (controller keys bs f clock rt expand limit e rest) =
  let go = Fin.controller keys bs f clock expand limit e rest in
  let inner = Atlas.KeySchedule.ActiveAppBackedController.controller keys bs f clock expand limit () e rest norm in
  fun s a db -> if SZ.v clock > 0 then (
      selecting keys bs f clock rt expand limit e rest s a;
      let kt = KT.dispatch f.profiles clock e (CD.dispatch f clock e go) in
      RT.served rt f clock e (MT.dispatch rt f clock e kt) s a;
      MT.served rt f clock e kt s a;
      KT.served f.profiles clock e (CD.dispatch f clock e go) s a; CD.served f clock e go s a;
      match RT.select rt f clock e.kernel.N.credentials e.index s a with
      | Some next -> assert (E.run (SSProve.Oracle.Ret next) (C.step e) db == D.Return (E.Normal (next,db)))
      | None -> if Some? (MT.select rt f clock e.parse e.kernel.N.credentials e.index s a) then
          MT.command_normal rt f clock e s a db
        else match KT.select f.profiles clock e.index s a,CD.select f clock e.index s a with
        | Some next,_ | None,Some next ->
          assert (E.run (SSProve.Oracle.Ret next) (C.step e) db == D.Return (E.Normal (next,db)))
        | None,None -> inner s a db)
    else (bypass keys bs f clock rt expand limit e rest s a; inner s a db)

let turns (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape)
  (profile:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\ Atlas.KeySchedule.ActiveTranscriptBounds.limit <= n /\
    n == Atlas.KeySchedule.ActiveTranscriptBounds.limit /\ Atlas.KeySchedule.ClientCertificate.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget /\ Tl.served f sh tail})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.pub == pub /\ e.dh == f.x /\
    Atlas.KeySchedule.Primitives.agrees n e.pr /\ Atlas.KeySchedule.Transcript.agrees n e.parse})
  (expand:Write.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) (rest:CW.drive e)
  (norm:Atlas.KeySchedule.ActiveAppBackedController.normalized e rest)
  (residual:B.costs e (replay keys bs f clock tail sh profile e))
  (other:(z:B.state e (replay keys bs f clock tail sh profile e) -> a:N.action{CW.enabled e (F.control e z) a /\
      R.Remaining? (route keys bs f clock e.index (F.control e z) a) /\
      not (handled keys bs f clock (F.control e z) a) /\ chosen rt f clock e.parse e.kernel.N.credentials e.index (F.control e z) a == None} ->
    Tot (d:D.dist (Origin.branch e){G.coupled e (Fin.controller keys bs f clock expand limit e rest) z a (residual z a) d}))) :
  B.turns e (replay keys bs f clock tail sh profile e) (controller keys bs f clock rt expand limit e rest)
    (cost keys bs f clock tail sh profile rt e residual) =
  fun z a ->
    B.always_held e (replay keys bs f clock tail sh profile e) (controller keys bs f clock rt expand limit e rest) z a;
    let pc = F.control e z in
    let go = Fin.controller keys bs f clock expand limit e rest in
    match chosen rt f clock e.parse e.kernel.N.credentials e.index pc a with
    | Some _ ->
      KT.registration e f.profiles clock z;
      selecting keys bs f clock rt expand limit e rest pc a;
      let cd = CD.dispatch f clock e go in
      let kt = KT.dispatch f.profiles clock e cd in
      let mt = MT.dispatch rt f clock e kt in
      RT.served rt f clock e mt pc a;
      MT.served rt f clock e kt pc a;
      if Some? (RT.select rt f clock e.kernel.N.credentials e.index pc a) then
        RT.selected keys bs (limited f) clock tail () rt e mt z a
      else if Some? (MT.select rt f clock e.parse e.kernel.N.credentials e.index pc a) then (
        if MT.covered rt f clock e z a then
          MT.selected keys bs (limited f) clock tail () rt e kt z a
        else
          Apart.apart e (controller keys bs f clock rt expand limit e rest)
            (normalized keys bs f clock rt expand limit e rest norm) z a)
      else (
        KT.served f.profiles clock e cd pc a;
        if Some? (KT.select f.profiles clock e.index pc a) then
          KT.selected keys bs f clock tail () e cd z a
        else CD.selected keys bs f clock tail profile e go z a)
    | None ->
      let d = inner keys bs f clock tail sh profile rt e expand limit rest residual other z a in
      fallthrough keys bs f clock rt expand limit e rest pc a;
      d

// Under the curve fact `scalar_blind`, the selected client turns (offer,
// P-256, X25519 DH) cost nothing: the X25519 probe mismatch never occurs.
let blind_cost (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape)
  (profile:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\ Atlas.KeySchedule.ActiveTranscriptBounds.limit <= n /\
    n == Atlas.KeySchedule.ActiveTranscriptBounds.limit /\ Atlas.KeySchedule.ClientCertificate.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget /\ Tl.served f sh tail})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.pub == pub})
  (residual:B.costs e (replay keys bs f clock tail sh profile e))
  (z:B.state e (replay keys bs f clock tail sh profile e)) (a:N.action) :
  Lemma (requires Atlas.KeySchedule.X25519CurveGuard.scalar_blind /\
      Some? (chosen rt f clock e.parse e.kernel.N.credentials e.index (F.control e z) a) /\
      (SZ.v clock > 0 ==> None? (MT.select rt f clock e.parse e.kernel.N.credentials e.index (F.control e z) a)))
    (ensures cost keys bs f clock tail sh profile rt e residual z a == 0.0R) =
  if SZ.v clock > 0 && None? (RT.select rt f clock e.kernel.N.credentials e.index (F.control e z) a) &&
    None? (KT.select f.profiles clock e.index (F.control e z) a) then (
    Tracks.registration e f.profiles clock z;
    CD.no_risk f () clock e z a)

// On reachable states the X25519 miss turn is charged only when the read
// simulator does not cover the read under the client's native handshake
// keys: Core's DH value never differs from the client's shared secret.
let miss_cost (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape)
  (profile:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\ Atlas.KeySchedule.ActiveTranscriptBounds.limit <= n /\
    n == Atlas.KeySchedule.ActiveTranscriptBounds.limit /\ Atlas.KeySchedule.ClientCertificate.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget /\ Tl.served f sh tail})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.pub == pub /\ e.dh == f.x})
  (z:B.state e (replay keys bs f clock tail sh profile e)) (a:N.action) :
  Lemma (MT.risk rt f clock e z a == (if MCov.reply_covered rt f clock e z a then 0.0R else 1.0R)) =
  KT.registration e f.profiles clock z;
  MCov.covered rt f clock e z a

module CU = Atlas.KeySchedule.ActiveAppControllerUnread
module Budget = Atlas.KeySchedule.ActiveAppControllerBudget

private let unfolded (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (rt:RS.tools) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) :
  Lemma (controller keys bs f clock rt expand limit e rest == (if SZ.v clock > 0
    then RT.dispatch rt f clock e (MT.dispatch rt f clock e (KT.dispatch f.profiles clock e (CD.dispatch f clock e (Fin.controller keys bs f clock expand limit e rest))))
    else Fin.controller keys bs f clock expand limit e rest)) =
  assert (controller keys bs f clock rt expand limit e rest == (if SZ.v clock > 0
    then RT.dispatch rt f clock e (MT.dispatch rt f clock e (KT.dispatch f.profiles clock e (CD.dispatch f clock e (Fin.controller keys bs f clock expand limit e rest))))
    else Fin.controller keys bs f clock expand limit e rest)) by
    (FStar.Tactics.norm [delta_only [`%controller];zeta]; FStar.Tactics.trefl ())

private let unread_reads (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (go:CW.drive e) (u:CU.unread_drive e go) :
  CU.unread_drive e (RT.dispatch rt f clock e go) =
  fun s a -> match RT.select rt f clock e.kernel.N.credentials e.index s a with Some _ -> () | None -> u s a

private let bounded_reads (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (go:CW.drive e) (calls:nat) (u:Budget.bounded e go calls) :
  Budget.bounded e (RT.dispatch rt f clock e go) calls =
  fun s a -> match RT.select rt f clock e.kernel.N.credentials e.index s a with Some _ -> () | None -> u s a

// The replay drive never reads a sealed application key.
let reads (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (rt:RS.tools) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (tail:CU.unread_drive e rest) (s:F.state) (a:N.action) :
  Lemma (Atlas.KeySchedule.ActiveAppCoreTest.unread (CW.tick e (controller keys bs f clock rt expand limit e rest) s a)) =
  unfolded keys bs f clock rt expand limit e rest;
  let u : CU.unread_drive e (if SZ.v clock > 0
    then RT.dispatch rt f clock e (MT.dispatch rt f clock e (KT.dispatch f.profiles clock e (CD.dispatch f clock e (Fin.controller keys bs f clock expand limit e rest))))
    else Fin.controller keys bs f clock expand limit e rest) =
    fun s a -> if SZ.v clock > 0 then unread_reads rt f clock e _ (MT.unread rt f clock e _ (CU.dispatched keys bs f clock expand limit e rest tail)) s a
      else CU.controller keys bs f clock expand limit e rest tail s a in
  CU.tick e (controller keys bs f clock rt expand limit e rest) u s a

// ... and keeps the fallback's per-turn query budget.
let budget (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (rt:RS.tools) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (calls:nat{calls >= 11}) (tail:Budget.bounded e rest calls) (s:F.state) (a:N.action) :
  Lemma (SSProve.QueryBound.bounded (CW.tick e (controller keys bs f clock rt expand limit e rest) s a) calls) =
  unfolded keys bs f clock rt expand limit e rest;
  let u : Budget.bounded e (if SZ.v clock > 0
    then RT.dispatch rt f clock e (MT.dispatch rt f clock e (KT.dispatch f.profiles clock e (CD.dispatch f clock e (Fin.controller keys bs f clock expand limit e rest))))
    else Fin.controller keys bs f clock expand limit e rest) calls =
    fun s a -> if SZ.v clock > 0 then bounded_reads rt f clock e _ calls (MT.bounded rt f clock e _ calls (Budget.dispatched keys bs f clock expand limit e rest calls tail)) s a
      else Budget.controller keys bs f clock expand limit e rest calls tail s a in
  Budget.tick e (controller keys bs f clock rt expand limit e rest) calls u s a

let application (#t:Type0) (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape)
  (profile:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\ Atlas.KeySchedule.ActiveTranscriptBounds.limit <= n /\
    n == Atlas.KeySchedule.ActiveTranscriptBounds.limit /\ Atlas.KeySchedule.ClientCertificate.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget /\ Tl.served f sh tail})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.pub == pub /\ e.dh == f.x /\
    Atlas.KeySchedule.Primitives.agrees n e.pr /\ Atlas.KeySchedule.Transcript.agrees n e.parse})
  (expand:Write.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) (rest:CW.drive e)
  (norm:Atlas.KeySchedule.ActiveAppBackedController.normalized e rest)
  (rest_reads:CU.unread_drive e rest)
  (residual:B.costs e (replay keys bs f clock tail sh profile e))
  (other:(z:B.state e (replay keys bs f clock tail sh profile e) -> a:N.action{CW.enabled e (F.control e z) a /\
      R.Remaining? (route keys bs f clock e.index (F.control e z) a) /\
      not (handled keys bs f clock (F.control e z) a) /\ chosen rt f clock e.parse e.kernel.N.credentials e.index (F.control e z) a == None} ->
    Tot (d:D.dist (Origin.branch e){G.coupled e (Fin.controller keys bs f clock expand limit e rest) z a (residual z a) d}))) =
  [@@FStar.Attributes.inline_let_vc] let dom = replay #pub #time #n #count keys bs f clock tail sh profile e in
  [@@FStar.Attributes.inline_let_vc] let go = controller keys bs f clock rt expand limit e rest in
  [@@FStar.Attributes.inline_let_vc] let normal = normalized keys bs f clock rt expand limit e rest norm in
  [@@FStar.Attributes.inline_let_vc] let cost = cost keys bs f clock tail sh profile rt e residual in
  [@@FStar.Attributes.inline_let_vc] let run = turns keys bs f clock tail sh profile rt e expand limit rest norm residual other in
  B.application #t e dom go normal cost run (reads keys bs f clock rt expand limit e rest rest_reads)

// The closed form: no scheduler certificate; the query budget is `calls`
// per turn for any `calls >= 11` that bounds the fallback drive.
let closed (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape)
  (profile:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\ Atlas.KeySchedule.ActiveTranscriptBounds.limit <= n /\
    n == Atlas.KeySchedule.ActiveTranscriptBounds.limit /\ Atlas.KeySchedule.ClientCertificate.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget /\ Tl.served f sh tail})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.pub == pub /\ e.dh == f.x /\
    Atlas.KeySchedule.Primitives.agrees n e.pr /\ Atlas.KeySchedule.Transcript.agrees n e.parse})
  (expand:Write.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) (rest:CW.drive e)
  (norm:Atlas.KeySchedule.ActiveAppBackedController.normalized e rest)
  (rest_reads:CU.unread_drive e rest) (calls:nat{calls >= 11}) (rest_calls:Budget.bounded e rest calls)
  (residual:B.costs e (replay keys bs f clock tail sh profile e))
  (other:(z:B.state e (replay keys bs f clock tail sh profile e) -> a:N.action{CW.enabled e (F.control e z) a /\
      R.Remaining? (route keys bs f clock e.index (F.control e z) a) /\
      not (handled keys bs f clock (F.control e z) a) /\ chosen rt f clock e.parse e.kernel.N.credentials e.index (F.control e z) a == None} ->
    Tot (d:D.dist (Origin.branch e){G.coupled e (Fin.controller keys bs f clock expand limit e rest) z a (residual z a) d})))
  (lim:nat{2*(e.limits.actions*calls+(2+2*e.limits.actions)) <= lim})
  (adv:N.adversary{adv.act == e.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires B.primitive (B.reduction e (replay keys bs f clock tail sh profile e) (controller keys bs f clock rt expand limit e rest)
      (normalized keys bs f clock rt expand limit e rest norm) (cost keys bs f clock tail sh profile rt e residual)
      (turns keys bs f clock tail sh profile rt e expand limit rest norm residual other)
      calls (budget keys bs f clock rt expand limit e rest calls rest_calls) e.pr lim adv preprocess
      entry sodh xtr xpd hash endpoint_hash early outputs))
    (ensures B.secure e (replay keys bs f clock tail sh profile e) (controller keys bs f clock rt expand limit e rest)
      (normalized keys bs f clock rt expand limit e rest norm) (cost keys bs f clock tail sh profile rt e residual)
      (turns keys bs f clock tail sh profile rt e expand limit rest norm residual other)
      calls (budget keys bs f clock rt expand limit e rest calls rest_calls) e.pr lim adv preprocess
      entry sodh xtr xpd hash endpoint_hash early outputs) =
  [@@FStar.Attributes.inline_let_vc] let dom = replay #pub #time #n #count keys bs f clock tail sh profile e in
  [@@FStar.Attributes.inline_let_vc] let go = controller keys bs f clock rt expand limit e rest in
  [@@FStar.Attributes.inline_let_vc] let normal = normalized keys bs f clock rt expand limit e rest norm in
  [@@FStar.Attributes.inline_let_vc] let cost = cost keys bs f clock tail sh profile rt e residual in
  [@@FStar.Attributes.inline_let_vc] let run = turns keys bs f clock tail sh profile rt e expand limit rest norm residual other in
  B.closed e dom go normal cost run (reads keys bs f clock rt expand limit e rest rest_reads)
    calls (budget keys bs f clock rt expand limit e rest calls rest_calls) e.pr lim adv preprocess
    entry sodh xtr xpd hash endpoint_hash early outputs


// Every turn no exact dispatcher covers yet is run apart and charged in full.
let uncovered (e:C.setup) (dom:B.domain e) : B.costs e dom = fun _ _ -> 1.0R

let apart (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape)
  (profile:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\ Atlas.KeySchedule.ActiveTranscriptBounds.limit <= n /\
    n == Atlas.KeySchedule.ActiveTranscriptBounds.limit /\ Atlas.KeySchedule.ClientCertificate.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget /\ Tl.served f sh tail})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.pub == pub /\ e.dh == f.x /\
    Atlas.KeySchedule.Primitives.agrees n e.pr /\ Atlas.KeySchedule.Transcript.agrees n e.parse})
  (expand:Write.expansions) (limit:nat) (rest:CW.drive e)
  (norm:Atlas.KeySchedule.ActiveAppBackedController.normalized e rest)
  (z:B.state e (replay keys bs f clock tail sh profile e)) (a:N.action{CW.enabled e (F.control e z) a /\
      R.Remaining? (route keys bs f clock e.index (F.control e z) a) /\
      not (handled keys bs f clock (F.control e z) a) /\ chosen rt f clock e.parse e.kernel.N.credentials e.index (F.control e z) a == None}) :
  Tot (d:D.dist (Origin.branch e){G.coupled e (Fin.controller keys bs f clock expand limit e rest) z a
    (uncovered e (replay keys bs f clock tail sh profile e) z a) d}) =
  Apart.apart e (Fin.controller keys bs f clock expand limit e rest)
    (Atlas.KeySchedule.ActiveAppBackedController.controller keys bs f clock expand limit () e rest norm) z a

// Fully closed: no residual-coupling premise remains; uncovered turns are an
// explicit cost inside `W.budget`.
let exhaustive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape)
  (profile:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256 /\ Atlas.KeySchedule.ActiveTranscriptBounds.limit <= n /\
    n == Atlas.KeySchedule.ActiveTranscriptBounds.limit /\ Atlas.KeySchedule.ClientCertificate.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget /\ Tl.served f sh tail})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.pub == pub /\ e.dh == f.x /\
    Atlas.KeySchedule.Primitives.agrees n e.pr /\ Atlas.KeySchedule.Transcript.agrees n e.parse})
  (expand:Write.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) (rest:CW.drive e)
  (norm:Atlas.KeySchedule.ActiveAppBackedController.normalized e rest)
  (rest_reads:CU.unread_drive e rest) (calls:nat{calls >= 11}) (rest_calls:Budget.bounded e rest calls)
  (lim:nat{2*(e.limits.actions*calls+(2+2*e.limits.actions)) <= lim})
  (adv:N.adversary{adv.act == e.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires B.primitive (B.reduction e (replay keys bs f clock tail sh profile e) (controller keys bs f clock rt expand limit e rest)
      (normalized keys bs f clock rt expand limit e rest norm) (cost keys bs f clock tail sh profile rt e (uncovered e (replay keys bs f clock tail sh profile e)))
      (turns keys bs f clock tail sh profile rt e expand limit rest norm (uncovered e (replay keys bs f clock tail sh profile e))
        (apart keys bs f clock tail sh profile rt e expand limit rest norm))
      calls (budget keys bs f clock rt expand limit e rest calls rest_calls) e.pr lim adv preprocess
      entry sodh xtr xpd hash endpoint_hash early outputs))
    (ensures B.secure e (replay keys bs f clock tail sh profile e) (controller keys bs f clock rt expand limit e rest)
      (normalized keys bs f clock rt expand limit e rest norm) (cost keys bs f clock tail sh profile rt e (uncovered e (replay keys bs f clock tail sh profile e)))
      (turns keys bs f clock tail sh profile rt e expand limit rest norm (uncovered e (replay keys bs f clock tail sh profile e))
        (apart keys bs f clock tail sh profile rt e expand limit rest norm))
      calls (budget keys bs f clock rt expand limit e rest calls rest_calls) e.pr lim adv preprocess
      entry sodh xtr xpd hash endpoint_hash early outputs) =
  closed keys bs f clock tail sh profile rt e expand limit rest norm rest_reads calls rest_calls
    (uncovered e (replay keys bs f clock tail sh profile e)) (apart keys bs f clock tail sh profile rt e expand limit rest norm)
    lim adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs

// The fallback for uncovered turns is irrelevant to soundness (they are run
// apart and charged), so an idle drive suffices: no drive premise remains.
let idle (e:C.setup) : CW.drive e = fun s _ -> SSProve.Oracle.Ret s

let idle_normal (e:C.setup) : Atlas.KeySchedule.ActiveAppBackedController.normalized e (idle e) =
  fun s a db -> assert (E.run (SSProve.Oracle.Ret #TLS.Core.request #TLS.Core.response s) (C.step e) db == D.Return (E.Normal (s,db)))

let idle_reads (e:C.setup) : CU.unread_drive e (idle e) = fun s a -> ()

let idle_calls (e:C.setup) (calls:nat) : Budget.bounded e (idle e) calls = fun s a -> ()
