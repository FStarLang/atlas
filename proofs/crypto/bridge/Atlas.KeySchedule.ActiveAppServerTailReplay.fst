module Atlas.KeySchedule.ActiveAppServerTailReplay

// The server after its Finished write: a public-log replay of the tail
// (application-key install, probe, protected reads of the client Finished).
// The log fixes the tail's start (from the writer replay) and the attacker's
// later feeds and drives; `current` reruns them through the tail machine
// ActivePairServerTail.drive under a client handshake traffic secret. Under
// the session's own secret the replayed cursor and pending input are the
// native ones (`tracks`), for every attacker schedule.

module R = Atlas.KeySchedule.ActiveAppWriterReplay
module Tail = Atlas.KeySchedule.ActivePairServerTail
module TS = Atlas.KeySchedule.ActivePairServerTailSteps
module In = Atlas.KeySchedule.ActiveServerFinishedIngress
module Hello = Atlas.KeySchedule.ActiveServerHelloIngress
module Mac = Atlas.KeySchedule.Finished
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module RK = Atlas.KeySchedule.ActiveServerReadKeys
module KP = Atlas.KeySchedule.ServerKeyInstallation
module SF = Atlas.KeySchedule.ActiveServerFinishedWrite
module P = Atlas.KeySchedule.ActiveProductionLaw
module S = Atlas.KeySchedule.ServerInput
module X = Atlas.KeySchedule.Encoding
module V = Atlas.KeySchedule.ActivePairWriterState
module First = Atlas.KeySchedule.ActiveAppFirstInstallReplay
module Ingress = Atlas.KeySchedule.ActiveAppIngressReplay
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Clock = Atlas.KeySchedule.ActiveServerClock
module ST = TLS13.Impl.Server.Types
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module SZ = FStar.SizeT
module D = SSProve.Distribution

type event = | Fed : B.bytes -> event | Drove : nat -> event

// The tail's start, fixed when the Finished write returned Running, and the
// attacker's later feeds and drives of the session, newest first.
type image = {alg:Cr.aead_alg; ticks:pos; saved:Tail.ingress; queue:B.bytes; trail:list event}

let update (id:N.sid) (writer:option R.image) (old:option image) (a:N.action) (r:N.reply) : option image =
  match a,r with
  | N.Start _ _,N.Started i | N.Disconnect i,N.Ok -> if i = id then None else old
  | N.Drive i offered _,N.Output _ status -> if i <> id then old else
    if status <> N.Running then None else
    (match writer with
     | Some v -> if R.Finished? v.R.stage && v.R.ticks > 1 then
         Some {alg=v.R.alg;ticks=v.R.ticks-1;saved=v.R.saved;queue=v.R.queue;trail=[]} else None
     | None -> match old with | Some t -> Some {t with trail=Drove offered::t.trail} | None -> None)
  | N.Feed i bs,N.Ok -> if i <> id then old else
    (match old with | Some t -> Some {t with trail=Fed bs::t.trail} | None -> None)
  | _ -> old

let rec replay (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf)
  (id:N.sid) (h:N.history) : Tot (option image) (decreases h) =
  match h with | [] -> None | (a,r)::tl ->
    update id (snd (R.replay pub clock rd xs id tl)) (replay pub clock rd xs id tl) a r

// The tail machine rerun under client handshake traffic secret `kc`, from
// the cursor right after the Finished write over transcript `raw`.
let rec run (d:In.decoder) (mac:Mac.builder) (width:nat -> nat) (fuel:pos) (kc:TLS.Secrets.secret)
  (raw:B.bytes) (t:image) (es:list event) : Tot (option (Tail.cursor & B.bytes)) (decreases es) =
  match es with
  | [] -> Some ({Tail.phase=Tail.Install;ticks=t.ticks;raw=raw;input=t.saved},t.queue)
  | Fed bs::rest -> (match run d mac width fuel kc raw t rest with
    | Some (c,p) -> Some (c,B.append p bs) | None -> None)
  | Drove o::rest -> (match run d mac width fuel kc raw t rest with | None -> None | Some (c,p) ->
    let r = Tail.drive (d.In.message t.alg) mac kc width fuel c (B.take (min o (B.length p)) p) in
    match r.Tail.next with | Some c' -> Some (c',B.drop r.Tail.used p) | None -> None)

let rec retrail (d:In.decoder) (mac:Mac.builder) (width:nat -> nat) (fuel:pos) (kc:TLS.Secrets.secret)
  (raw:B.bytes) (t:image) (tr:list event) (es:list event) :
  Lemma (ensures run d mac width fuel kc raw ({t with trail=tr}) es == run d mac width fuel kc raw t es) (decreases es) =
  match es with | [] -> () | _::rest -> retrail d mac width fuel kc raw t tr rest

let drove (d:In.decoder) (mac:Mac.builder) (width:nat -> nat) (fuel:pos) (kc:TLS.Secrets.secret)
  (raw:B.bytes) (t:image) (o:nat) (cur:Tail.cursor) (pend:B.bytes) :
  Lemma (requires run d mac width fuel kc raw t t.trail == Some (cur,pend))
    (ensures (let r = Tail.drive (d.In.message t.alg) mac kc width fuel cur (B.take (min o (B.length pend)) pend) in
      run d mac width fuel kc raw ({t with trail=Drove o::t.trail}) (Drove o::t.trail) ==
      (match r.Tail.next with | Some c' -> Some (c',B.drop r.Tail.used pend) | None -> None))) =
  retrail d mac width fuel kc raw t (Drove o::t.trail) t.trail

let current (d:In.decoder) (mac:Mac.builder) (width:nat -> nat) (fuel:pos) (kc:TLS.Secrets.secret)
  (raw:B.bytes) (t:image) = run d mac width fuel kc raw t t.trail

let transcript (ep:Ep.local) = ep.conn.cs_model.model_handshake.hs_transcript

let agrees (d:In.decoder) (mac:Mac.builder) (width:nat -> nat) (fuel:pos) (t:option image) (slot:option (N.cell Ep.local)) =
  match t,slot with
  | Some t,Some c -> c.N.live ==> c.N.side == N.Server /\ (exists (traffic:Cr.secret). S.reading c.N.local.Ep.conn t.alg 0 traffic /\
    (match current d mac width fuel (X.encode traffic) (transcript c.N.local) t with
     | Some (cur,pend) -> TS.aligned t.alg traffic cur c.N.local /\ c.N.pending == pend
     | None -> False))
  | _,_ -> True

let tracks (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf)
  (d:In.decoder) (mac:Mac.builder) (width:nat -> nat) (fuel:pos) (w:N.world Ep.local) =
  forall id. agrees d mac width fuel (replay pub clock rd xs id w.public_log) (w.at id)

let initial (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf)
  (d:In.decoder) (mac:Mac.builder) (width:nat -> nat) (fuel:pos) (b:N.limits) :
  Lemma (tracks pub clock rd xs d mac width fuel (N.initial #Ep.local b)) = ()

// The traffic secret of a reading server is unique.
let unique (st:CS.connection_state) (alg:Cr.aead_alg) (a b:Cr.secret) :
  Lemma (requires S.reading st alg 0 a /\ S.reading st alg 0 b) (ensures a == b) =
  let Some m = st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic in
  assert (m.CS.traffic_secret == a /\ m.CS.traffic_secret == b)

// The Finished write starts the tail aligned with the session's own reader.
let begun (src:Auth.source) (alg:Cr.aead_alg) (ticks:pos)
  (x:Ep.local{Ep.synchronized x /\ ST.server_end_to_end_invariant x.conn /\ SF.enabled x.conn /\
    x.pc == Ep.Server (Clock.Tick ticks) /\ x.conn.cs_model.model_config == src.cfg /\ RK.reads x.conn alg})
  (n cap:nat) (saved:Tail.ingress{saved.Tail.ahead == x.ahead /\ saved.Tail.physical == x.physical}) :
  Lemma (let q = Ep.server_finished_write src x n cap in
    let post = V.Produced (transcript x) (SF.tag x.conn) (if cap < 58 then 0 else ticks-1) in
    match V.tail_cursor saved post with | None -> q.outcome == N.Failure
    | Some v -> q.outcome == N.Running /\ ticks > 1 /\ v == {Tail.phase=Tail.Install;ticks=ticks-1;raw=transcript q.local';input=saved} /\
      (exists (traffic:Cr.secret). TS.aligned alg traffic v q.local')) =
  TS.production src ticks x n cap;
  let q = Ep.server_finished_write src x n cap in
  let tag = SF.tag x.conn in
  TLS13.Impl.Server.Send.lemma_serialize_handshake_finished_len tag;
  Mac.wire_realizes tag;
  X.bytes_inverse (TLS13.Wire.Spec.serialize_handshake (TLS13.Messages.Finished tag));
  SF.generates x.conn cap src.cred.identity src.cred.scalar;
  RK.exposed x.conn alg;
  let post = V.Produced (transcript x) tag (if cap < 58 then 0 else ticks-1) in
  match V.tail_cursor saved post with | None -> () | Some v ->
    assert (cap >= 58 /\ ticks > 1);
    eliminate exists (kc:Cr.secret). x.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic ==
        Some (CS.traffic_key_material_for_secret alg kc) /\
      x.conn.cs_model.model_record.record_read == Atlas.KeySchedule.ActivePairServerInstall.record alg kc
    with (
      assert (S.reading q.local'.conn alg 0 kc);
      assert (KP.application_pending q.local'.conn);
      assert (B.length v.Tail.raw <= TB.limit);
      assert (TS.aligned alg kc v q.local'))

module Dsp = Atlas.KeySchedule.ActiveClassicalWriterDispatch
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Offer = Atlas.KeySchedule.ActiveNamedOfferLaw
module Prod = Atlas.KeySchedule.ActiveProductionLaw
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module Inst = Atlas.KeySchedule.ActiveInstallLaw
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw
module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module End = Atlas.KeySchedule.ActiveClassicalEndpoints

// The endpoint kernel with the Finished-ingress tail runs an aligned tail
// cursor through the native tail step.
let routed (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (s:U.provisioning count) (bs:list (Alias.binding s))
  (f:End.parameters pub time TB.limit) (fuel:SZ.t) (rest:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (d:In.decoder) (alg:Cr.aead_alg) (kc:Cr.secret) (width:nat -> nat)
  (other:SZ.t{SZ.v other > 0}) (v:Tail.cursor) (ep:Ep.local{TS.aligned alg kc v ep})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (let tail = In.kernel f.protected.installs d f.mac width other rest in
    (End.kernel s bs f fuel tail ()).drive N.Server ep h input cap work ==
      D.Return (TS.native alg kc v ep [] input cap width other B.empty B.empty)) =
  let tail = In.kernel f.protected.installs d f.mac width other rest in
  let next = Offer.kernel f.profiles (End.after_offer f tail) in
  let k = End.kernel s bs f fuel tail () in let n = B.length input in
  Dsp.routed s bs f fuel tail () ep h input cap work;
  assert (not (Prod.selected TB.limit ep) /\ not (CV.selected ep) /\ not (Cert.selected ep) /\ not (EE.selected ep));
  (match Server.route bs ep with | None -> () | Some b ->
    let src = Server.source s b ep.conn.cs_model.model_config in assert (not (Sig.selected TB.limit src ep)));
  assert (k.drive N.Server ep h input cap work == (Inst.dispatch f.protected.installs next).drive N.Server ep h input cap work);
  match v.Tail.phase with
  | Tail.Install ->
    assert (Inst.selected TB.limit ep);
    Inst.native f.protected.installs ep n cap
  | Tail.Probe | Tail.Read ->
    assert (not (Inst.selected TB.limit ep) /\ In.selected ep.conn);
    introduce exists (s:Cr.secret). S.reading ep.conn ep.conn.cs_model.model_record.record_read.alg 0 s with kc and ();
    assert (In.handled d ep.conn);
    Atlas.KeySchedule.ActiveClientResidueLaw.server tail ep h input cap work;
    assert (next.drive N.Server ep h input cap work == tail.drive N.Server ep h input cap work);
    (match v.Tail.phase with | Tail.Probe -> assert (In.probe ep n cap == Ep.server_probe ep n cap)
     | Tail.Read -> In.native f.protected.installs d f.mac alg kc ep input cap width other [] B.empty B.empty)

let keeps (rd:Atlas.KeySchedule.RecordRead.message_decoder) (mac:Mac.builder) (kc:TLS.Secrets.secret)
  (width:nat -> nat) (fuel:pos) (v:Tail.cursor) (input:B.bytes) :
  Lemma (match (Tail.drive rd mac kc width fuel v input).Tail.next with
    | Some n -> n.Tail.raw == v.Tail.raw | None -> True) = ()

let after (#cap:nat) (c:N.cell Ep.local) (#av:nat{av <= B.length c.N.pending}) (q:N.quantum Ep.local c.N.side av cap) : N.cell Ep.local =
  {c with N.local=q.N.local'; live=(q.N.outcome = N.Running); pending=B.drop q.N.consumed c.N.pending}

let kernel (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count) (bs:list (Alias.binding keys))
  (f:End.parameters pub time TB.limit) (clock:SZ.t) (d:In.decoder) (width:nat -> nat)
  (other:SZ.t{SZ.v other > 0}) (rest:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid}) =
  End.kernel keys bs f clock (In.kernel f.protected.installs d f.mac width other rest) ()

// A drive's answer keeps the replay for a session whose new cell agrees.
private let answered (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf)
  (d:In.decoder) (mac:Mac.builder) (width:nat -> nat) (fuel:pos)
  (w:N.world Ep.local{tracks pub clock rd xs d mac width fuel w}) (i:N.sid) (c:N.cell Ep.local{w.at i == Some c})
  (offered:nat) (cap:nat{cap <= w.output_left}) (work:nat{work <= w.work_left})
  (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap) :
  Lemma (requires agrees d mac width fuel (update i (snd (R.replay pub clock rd xs i w.public_log))
      (replay pub clock rd xs i w.public_log) (N.Drive i offered cap) (N.Output q.emitted q.outcome)) (Some (after c q)))
    (ensures D.supported (N.drive_answer w i c (min offered (B.length c.pending)) cap work (N.Drive i offered cap) q)
      (tracks pub clock rd xs d mac width fuel)) =
  let av = min offered (B.length c.pending) in
  Atlas.KeySchedule.ActiveSessionChain.drive_table w i c av cap work q;
  let u = N.finish_drive w i c av cap work q in
  let a = N.Drive i offered cap in let reply = N.Output q.emitted q.outcome in
  let sigs = match c.side,c.intended with | N.Server,Some p -> FStar.List.Tot.append w.signatures (N.tag_attempts i p q.attempts)
    | _ -> w.signatures in
  Atlas.KeySchedule.ActiveAppQuiet.unchanged {w with signatures=sigs;work_left=w.work_left-work;output_left=w.output_left-cap;
    rng=FStar.List.Tot.append w.rng q.draws} i c.intended q.milestones;
  let u' = {u with N.public_log=(a,reply)::u.N.public_log} in
  assert (u.N.public_log == w.public_log);
  let slot (id:N.sid) : Lemma (agrees d mac width fuel (replay pub clock rd xs id u'.N.public_log) (u'.N.at id)) =
    assert (agrees d mac width fuel (replay pub clock rd xs id w.public_log) (w.at id));
    assert (replay pub clock rd xs id u'.N.public_log ==
      update id (snd (R.replay pub clock rd xs id w.public_log)) (replay pub clock rd xs id w.public_log) a reply) in
  FStar.Classical.forall_intro slot;
  assert (tracks pub clock rd xs d mac width fuel u');
  assert (N.drive_answer w i c av cap work a q == D.Return u')

// Feeding a session appends to the replayed pending input.
private let fed (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf)
  (d:In.decoder) (mac:Mac.builder) (width:nat -> nat) (fuel:pos) (t:option image) (c:N.cell Ep.local)
  (bs:B.bytes) :
  Lemma (requires agrees d mac width fuel t (Some c))
    (ensures agrees d mac width fuel (match t with | Some t -> Some {t with trail=Fed bs::t.trail} | None -> None)
      (Some {c with N.pending=B.append c.N.pending bs})) =
  match t with | None -> () | Some t -> if c.N.live then
    eliminate exists (traffic:Cr.secret). S.reading c.N.local.Ep.conn t.alg 0 traffic /\
      (match current d mac width fuel (X.encode traffic) (transcript c.N.local) t with
       | Some (cur,pend) -> TS.aligned t.alg traffic cur c.N.local /\ c.N.pending == pend | None -> False)
    with (let t' = {t with trail=Fed bs::t.trail} in
      retrail d mac width fuel (X.encode traffic) (transcript c.N.local) t (Fed bs::t.trail) t.trail;
      assert (current d mac width fuel (X.encode traffic) (transcript c.N.local) t' ==
        (match current d mac width fuel (X.encode traffic) (transcript c.N.local) t with
         | Some (cur,pend) -> Some (cur,B.append pend bs) | None -> None)))

// The Finished write of a producing server starts an agreeing tail.
private let produced (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time TB.limit) (clock:SZ.t) (d:In.decoder) (width:nat -> nat)
  (other:SZ.t{SZ.v other > 0}) (rest:N.kernel Ep.local) (u:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits)
  (w:N.world Ep.local{First.tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) TB.limit w /\
    tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) d f.End.mac width (SZ.v other) w})
  (i:N.sid) (offered cap:nat) (v:R.image) :
  Lemma (requires snd (R.replay pub clock f.End.reader (Reg.leaves (Alias.directory bs)) i w.public_log) == Some v /\
      R.Finished? v.R.stage /\ cap <= w.output_left /\ w.work_left > 0 /\ Some? (w.at i))
    (ensures D.supported (N.step b (kernel keys bs f clock d width other rest u) w (N.Drive i offered cap))
      (tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) d f.End.mac width (SZ.v other))) =
  let xs = Reg.leaves (Alias.directory bs) in let Some c = w.at i in
  assert (First.agrees TB.limit (Some v) (Some c));
  assert (First.install_stage TB.limit v);
  assert (First.producing TB.limit c.local v);
  First.registered pub clock f.reader xs i w.public_log;
  Reg.registered (Alias.directory bs) v.R.chain; Ingress.bound bs v.R.chain;
  let Some cred = Server.by_leaf bs v.R.chain in
  let tail = In.kernel f.protected.installs d f.mac width other rest in
  End.production keys bs f clock tail () b w i c cred offered cap;
  let src = Server.source keys cred c.local.conn.cs_model.model_config in
  let av = min offered (B.length c.pending) in let work = min b.per_drive w.work_left in
  let q = Ep.server_finished_write src c.local av cap in
  begun src v.R.alg v.R.ticks c.local av cap v.R.saved;
  FStar.Seq.lemma_eq_intro (B.drop 0 c.pending) c.pending;
  let a = N.Drive i offered cap in let reply = N.Output q.emitted q.outcome in
  let old = replay pub clock f.reader xs i w.public_log in
  let mac = f.mac in let fuel = SZ.v other in
  let post = V.Produced (transcript c.local) (SF.tag c.local.conn) (if cap < 58 then 0 else v.R.ticks-1) in
  (match V.tail_cursor v.R.saved post with
   | None -> assert (update i (Some v) old a reply == None)
   | Some cur ->
     let t0 = {alg=v.R.alg;ticks=v.R.ticks-1;saved=v.R.saved;queue=v.R.queue;trail=[]} in
     assert (update i (Some v) old a reply == Some t0);
     let c' = after c q in
     assert (c'.N.local == q.local' /\ c'.N.pending == v.R.queue /\ c'.N.live /\ c'.N.side == N.Server);
     eliminate exists (traffic:Cr.secret). TS.aligned v.R.alg traffic cur q.local'
     with (
       assert (current d mac width fuel (X.encode traffic) (transcript q.local') t0 == Some (cur,v.R.queue));
       assert (S.reading q.local'.conn v.R.alg 0 traffic);
       assert (transcript c'.N.local == transcript q.local');
       introduce exists (tr:Cr.secret). S.reading c'.N.local.Ep.conn t0.alg 0 tr /\
         (match current d mac width fuel (X.encode tr) (transcript c'.N.local) t0 with
          | Some (cur,pend) -> TS.aligned t0.alg tr cur c'.N.local /\ c'.N.pending == pend | None -> False)
       with traffic and ();
       assert (agrees d mac width fuel (Some t0) (Some c'))));
  answered pub clock f.reader xs d f.mac width (SZ.v other) w i c offered cap work q

// A tail drive reruns the replayed tail machine.
private let stepped (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time TB.limit) (clock:SZ.t) (d:In.decoder) (width:nat -> nat)
  (other:SZ.t{SZ.v other > 0}) (rest:N.kernel Ep.local) (u:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits)
  (w:N.world Ep.local{tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) d f.End.mac width (SZ.v other) w})
  (i:N.sid) (offered cap:nat) (t:image) :
  Lemma (requires snd (R.replay pub clock f.End.reader (Reg.leaves (Alias.directory bs)) i w.public_log) == None /\
      replay pub clock f.End.reader (Reg.leaves (Alias.directory bs)) i w.public_log == Some t /\
      cap <= w.output_left /\ w.work_left > 0 /\ (match w.at i with | Some c -> c.N.live | None -> False))
    (ensures D.supported (N.step b (kernel keys bs f clock d width other rest u) w (N.Drive i offered cap))
      (tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) d f.End.mac width (SZ.v other))) =
  let xs = Reg.leaves (Alias.directory bs) in let Some c = w.at i in
  let fuel = SZ.v other in let mac = f.mac in
  let k = kernel keys bs f clock d width other rest u in
  assert (agrees d mac width fuel (Some t) (Some c));
  let av = min offered (B.length c.pending) in let input = B.take av c.pending in
  let work = min b.per_drive w.work_left in
  N.scheduled_drive b k w i c offered cap;
  eliminate exists (traffic:Cr.secret). S.reading c.N.local.Ep.conn t.alg 0 traffic /\
    (match current d mac width fuel (X.encode traffic) (transcript c.N.local) t with
     | Some (cur,pend) -> TS.aligned t.alg traffic cur c.N.local /\ c.N.pending == pend | None -> False)
  with (
    let Some (cur,pend) = current d mac width fuel (X.encode traffic) (transcript c.local) t in
    routed keys bs f clock rest () d t.alg traffic width other cur c.local w.rng input cap work;
    let q = TS.native t.alg traffic cur c.local [] input cap width other B.empty B.empty in
    TS.exact t.alg traffic cur c.local (d.In.message t.alg) mac [] input cap width other B.empty B.empty;
    let r = Tail.drive (d.In.message t.alg) mac (X.encode traffic) width fuel cur input in
    keeps (d.In.message t.alg) mac (X.encode traffic) width fuel cur input;
    (match r.Tail.next with | None -> () | Some next ->
      let t' = {t with trail=Drove offered::t.trail} in
      drove d mac width fuel (X.encode traffic) (transcript c.local) t offered cur pend;
      assert (transcript q.local' == transcript c.local);
      assert (current d mac width fuel (X.encode traffic) (transcript q.local') t' == Some (next,B.drop r.Tail.used pend));
      let c' = after c q in
      assert (c'.N.local == q.local' /\ c'.N.pending == B.drop r.Tail.used pend /\ c'.N.live /\ c'.N.side == N.Server);
      assert (TS.aligned t.alg traffic next q.local');
      introduce exists (tr:Cr.secret). S.reading c'.N.local.Ep.conn t'.alg 0 tr /\
        (match current d mac width fuel (X.encode tr) (transcript c'.N.local) t' with
         | Some (cur,pend) -> TS.aligned t'.alg tr cur c'.N.local /\ c'.N.pending == pend | None -> False)
      with traffic and ();
      assert (agrees d mac width fuel (Some t') (Some c')));
    answered pub clock f.reader xs d mac width fuel w i c offered cap work q)

// Steps that refuse, start, corrupt or disconnect keep the invariant for any kernel.
private let untouched (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf)
  (d:In.decoder) (mac:Mac.builder) (width:nat -> nat) (fuel:pos) (b:N.limits) (k:N.kernel Ep.local)
  (w:N.world Ep.local{tracks pub clock rd xs d mac width fuel w}) (a:N.action) :
  Lemma (requires (match a with
      | N.Feed i bytes -> (match w.N.at i with | Some c -> not (c.N.live && B.length bytes <= w.N.input_left) | None -> True)
      | N.Drive i _ cap -> (match w.N.at i with | Some c -> not (c.N.live && cap <= w.N.output_left && w.N.work_left > 0) | None -> True)
      | _ -> True))
    (ensures D.supported (N.step b k w a) (tracks pub clock rd xs d mac width fuel)) =
  match a with
  | N.Start r name -> (match r,N.lookup name k.N.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.N.credentials with | None | Some _ -> ())
  | N.Disconnect id -> (match w.N.at id with | None | Some _ -> ())
  | N.Feed id _ -> (match w.N.at id with | None | Some _ -> ())
  | N.Drive id _ _ -> (match w.N.at id with | None | Some _ -> ())

let round (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time TB.limit) (clock:SZ.t) (d:In.decoder) (width:nat -> nat)
  (other:SZ.t{SZ.v other > 0}) (rest:N.kernel Ep.local) (u:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits)
  (w:N.world Ep.local{First.tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) TB.limit w /\
    tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) d f.End.mac width (SZ.v other) w})
  (a:N.action) :
  Lemma (D.supported (N.step b (kernel keys bs f clock d width other rest u) w a)
    (tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) d f.End.mac width (SZ.v other))) =
  let xs = Reg.leaves (Alias.directory bs) in let fuel = SZ.v other in let mac = f.mac in
  let k = kernel keys bs f clock d width other rest u in
  let old id = replay pub clock f.reader xs id w.public_log in
  let writer id = snd (R.replay pub clock f.reader xs id w.public_log) in
  match a with
  | N.Start _ _ | N.CorruptSigningKey _ | N.Disconnect _ -> untouched pub clock f.reader xs d mac width fuel b k w a
  | N.Feed id bytes -> (match w.at id with | None -> untouched pub clock f.reader xs d mac width fuel b k w a | Some c ->
    if c.live && B.length bytes <= w.input_left then (
      let u = N.put {w with N.input_left=w.input_left - B.length bytes} id {c with N.pending=B.append c.pending bytes} in
      fed pub clock f.reader xs d mac width fuel (old id) c bytes;
      let slot (j:N.sid) : Lemma (agrees d mac width fuel (update j (writer j) (old j) a N.Ok) (u.N.at j)) =
        assert (agrees d mac width fuel (old j) (w.at j)) in
      FStar.Classical.forall_intro slot) else untouched pub clock f.reader xs d mac width fuel b k w a)
  | N.Drive i offered cap -> match w.at i with | None -> untouched pub clock f.reader xs d mac width fuel b k w a | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      match writer i,old i with
      | Some v,_ -> if R.Finished? v.R.stage then produced keys bs f clock d width other rest u b w i offered cap v else (
        let av = min offered (B.length c.pending) in let work = min b.per_drive w.work_left in
        N.scheduled_drive b k w i c offered cap;
        let law = k.drive c.side c.local w.rng (B.take av c.pending) cap work in
        let each (q:N.quantum Ep.local c.side av cap) : Lemma
          (D.supported (N.drive_answer w i c av cap work a q) (tracks pub clock f.reader xs d mac width fuel)) =
          answered pub clock f.reader xs d mac width fuel w i c offered cap work q in
        FStar.Classical.forall_intro each;
        D.supported_all law (fun q -> D.supported (N.drive_answer w i c av cap work a q) (tracks pub clock f.reader xs d mac width fuel));
        D.supported_bind law (N.drive_answer w i c av cap work a) (tracks pub clock f.reader xs d mac width fuel))
      | None,Some t -> stepped keys bs f clock d width other rest u b w i offered cap t
      | None,None ->
        let av = min offered (B.length c.pending) in let work = min b.per_drive w.work_left in
        N.scheduled_drive b k w i c offered cap;
        let law = k.drive c.side c.local w.rng (B.take av c.pending) cap work in
        let each (q:N.quantum Ep.local c.side av cap) : Lemma
          (D.supported (N.drive_answer w i c av cap work a q) (tracks pub clock f.reader xs d mac width fuel)) =
          answered pub clock f.reader xs d mac width fuel w i c offered cap work q in
        FStar.Classical.forall_intro each;
        D.supported_all law (fun q -> D.supported (N.drive_answer w i c av cap work a q) (tracks pub clock f.reader xs d mac width fuel));
        D.supported_bind law (N.drive_answer w i c av cap work a) (tracks pub clock f.reader xs d mac width fuel)) else untouched pub clock f.reader xs d mac width fuel b k w a

module RD = Atlas.KeySchedule.ActiveAppReplayDomain
module T = Atlas.KeySchedule.ActiveChronology
module Cells = Atlas.KeySchedule.ActiveAppReachableCells

private let rec outside (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf)
  (h:N.history) (id:nat{id >= RD.limit h}) :
  Lemma (ensures R.replay pub clock rd xs id h == (None,None) /\ replay pub clock rd xs id h == None) (decreases h) =
  match h with | [] -> () | (a,r)::prior ->
    (match a,r with | N.Start _ _,N.Started _ | _,_ -> assert (id >= RD.limit prior));
    outside pub clock rd xs prior id;
    match a,r with | N.Start _ _,N.Started i -> assert (i <> id)
    | N.Drive _ _ _,N.Output _ _ | N.Feed _ _,N.Ok | N.Disconnect _,N.Ok | _,_ -> ()

let transfer (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf)
  (d:In.decoder) (mac:Mac.builder) (width:nat -> nat) (fuel:pos)
  (x:T.state Ep.local{tracks pub clock rd xs d mac width fuel x.world}) (y:T.state Ep.local{Cells.matches x y}) :
  Lemma (tracks pub clock rd xs d mac width fuel y.world) =
  let h = x.world.public_log in
  let one (id:N.sid) : Lemma (agrees d mac width fuel (replay pub clock rd xs id h) (y.world.at id)) =
    if id >= RD.limit h then outside pub clock rd xs h id else Cells.at x y id in
  FStar.Classical.forall_intro one

// The server-Finished ingress kernel the authentication theorem runs
// (`ActiveClassicalHandshakeBound.configured`), named by its parameters.
noeq type shape = {decoder:In.decoder; width:nat -> nat; other:v:SZ.t{SZ.v v > 0}; rest:N.kernel Ep.local}

let limit_of (#pub:N.public_setup) (#time:SZ.t) (#n:nat{n == TB.limit}) (f:End.parameters pub time n) :
  g:End.parameters pub time TB.limit{g == f} = f

let served (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n) (sh:shape) (tail:N.kernel Ep.local) : prop =
  n == TB.limit /\ tail == (let g = limit_of #pub #time #n f in In.kernel g.End.protected.Server.installs sh.decoder g.End.mac sh.width sh.other sh.rest)

let shaped (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:shape) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ served f sh tail}) (b:N.limits)
  (w:N.world Ep.local{First.tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) n w /\
    tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh.decoder f.End.mac sh.width (SZ.v sh.other) w})
  (a:N.action) :
  Lemma (D.supported (N.step b (End.kernel keys bs f clock tail ()) w a)
    (tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh.decoder f.End.mac sh.width (SZ.v sh.other))) =
  round keys bs (limit_of f) clock sh.decoder sh.width sh.other sh.rest () b w a
