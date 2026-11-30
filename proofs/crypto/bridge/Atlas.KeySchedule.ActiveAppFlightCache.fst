module Atlas.KeySchedule.ActiveAppFlightCache

open FStar.Real
module C = Atlas.KeySchedule.ActiveAppController
module FP = Atlas.KeySchedule.ActiveAppFlightPlan
module R = Atlas.KeySchedule.ActiveAppRefreshLedger
module F = Atlas.KeySchedule.ActivePairHelloGame
module N = Atlas.KeySchedule.ActiveHandshake
module A = Atlas.KeySchedule.Adaptive
module P = Atlas.KeySchedule.Plan
module Nodes = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.Encoding
module B = TLS13.Bytes
module DB = TLS.Components
module E = SSProve.Stopped
module D = SSProve.Distribution
module T = Atlas.KeySchedule.ActiveChronology
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Peer = Atlas.KeySchedule.ActiveAppPeerFlight
module Store = Atlas.KeySchedule.ActiveSharedSchedule
module HS = Atlas.KeySchedule.ActiveAppPeerHandshake
module M = Atlas.KeySchedule.Derivations
module Ans = Atlas.KeySchedule.AdaptiveExecution
module Cr = TLS13.Crypto.Spec
module Ext = TLS.StateExtension
module Slots = Atlas.KeySchedule.ActiveAppPeerHistory
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin

// Neither the returned key bytes nor the simulator honesty bit is part of
// the public history. Keep the bytes; the bit is only used in the proof.
type cursor = | Hellos | Extensions of B.bytes | Certificate of B.bytes
  | Signature : prior:B.bytes -> signature:B.bytes{B.length signature <= 4096} -> cursor
  | Signed of B.bytes
  // After the server Finished write: the transcript through server Finished.
  // The slot is kept so the tail (client Finished read) can be replayed
  // under the session's client handshake traffic secret.
  | Finished of B.bytes
type entry = {peer:Cr.x25519_public; own:nat; transcript:B.bytes; client:TLS.Store.tagged; server:TLS.Store.tagged; progress:cursor}
type cache = list (N.sid & option entry)
type state = {base:C.control; flights:cache}
let history (s:state) = s.base.log
let rec lookup (id:N.sid) (xs:cache) : Tot (option entry) (decreases xs) =
  match xs with | [] -> None | (other,v)::rest -> if id = other then v else lookup id rest

let running (r:N.reply) = match r with | N.Output _ N.Running -> true | _ -> false

let save (peer:Cr.x25519_public) (receipt:F.receipt) (answers:option (A.answer & A.answer)) =
  match running receipt.reply,receipt.issued,answers with
  | true,Some (own,transcript),Some (c,s) -> Some {peer;own;transcript;client=fst c;server=fst s;progress=Hellos}
  | _ -> None

let finish (j:nat) (s:state) (id offered cap:nat) (peer:Cr.x25519_public) : R.resume state =
  fun h receipt answers ->
    {base=C.flight_view j s.base (N.Drive id offered cap) h receipt;
     flights=(id,save peer receipt answers)::s.flights}

let nodes (v:entry) =
  let hello = X.from_bytes v.transcript in Nodes.make_nodes (DH.encode v.peer) v.own hello hello
let resident (v:entry) (key:Cr.x25519_shared_secret) (bit:bool) (s:DB.state) =
  let r = nodes v in let m = M.atlas key v.transcript v.transcript in
  let row = HS.stored in
  Store.key s (P.address r.master) == Some (row m.master bit) /\
  Store.key s (P.address r.client_handshake) == Some (row m.client_handshake bit) /\
  Store.key s (P.address r.server_handshake) == Some (row m.server_handshake bit) /\
  v.client == fst (Ans.answer (P.address r.client_handshake) (row m.client_handshake bit)) /\
  v.server == fst (Ans.answer (P.address r.server_handshake) (row m.server_handshake bit))

let frame (v:entry) (key:Cr.x25519_shared_secret) (bit:bool) (s t:DB.state{resident v key bit s /\ Ext.extends s t}) :
  Lemma (resident v key bit t) =
  let r = nodes v in let m = M.atlas key v.transcript v.transcript in
  let keep (h:TLS.Handles.handle) (k:TLS.Secrets.secret{Store.key s h == Some (HS.stored k bit)}) =
    Ext.lookup s t (TLS.Handles.name_of h) h (HS.stored k bit) in
  keep (P.address r.master) m.master; keep (P.address r.client_handshake) m.client_handshake;
  keep (P.address r.server_handshake) m.server_handshake

let tracked (ts:Slots.past) (v:entry) (key:Cr.x25519_shared_secret) (bit:bool) (db:DB.state) =
  resident v key bit db /\ Slots.stamp ts db v.peer v.own key bit

// Every recorded entry, including one masked by a later tombstone, keeps
// its server exponent and resident rows. Readers may consult masked rows.
let vouched (ts:Slots.past) (db:DB.state) (v:entry) =
  exists (seed:Cr.x25519_private) (key:Cr.x25519_shared_secret) (bit:bool).
    v.own == DH.encode (Cr.x25519_public_from_private seed) /\ Cr.x25519_shared seed v.peer == Some key /\
    tracked ts v key bit db

let archived (ts:Slots.past) (xs:cache) (db:DB.state) =
  forall (id:N.sid) (v:entry). FStar.List.Tot.memP (id,Some v) xs ==> vouched ts db v

let sound (ts:Slots.past) (xs:cache) (db:DB.state) =
  (forall (id:N.sid) (v:entry). lookup id xs == Some v ==>
    (exists key bit. tracked ts v key bit db)) /\ archived ts xs db

let rec lookup_mem (id:N.sid) (xs:cache) :
  Lemma (ensures (match lookup id xs with | None -> True | Some v -> FStar.List.Tot.memP (id,Some v) xs)) (decreases xs) =
  match xs with | [] -> () | (other,_)::rest -> if id = other then () else lookup_mem id rest

let archive_sound (ts:Slots.past) (xs:cache) (db:DB.state) :
  Lemma (requires archived ts xs db) (ensures sound ts xs db) =
  let each (id:N.sid) (v:entry) : Lemma (lookup id xs == Some v ==> (exists key bit. tracked ts v key bit db)) =
    lookup_mem id xs in
  FStar.Classical.forall_intro_2 each

let archive_cons (ts:Slots.past) (xs:cache) (db:DB.state) (id:N.sid) (o:option entry) :
  Lemma (requires archived ts xs db /\ (match o with | None -> True | Some v -> vouched ts db v))
    (ensures archived ts ((id,o)::xs) db) = ()

let vouched_progress (ts:Slots.past) (db:DB.state) (v:entry) (c:cursor) :
  Lemma (requires vouched ts db v) (ensures vouched ts db ({v with progress=c})) =
  let w = {v with progress=c} in
  eliminate exists (seed:Cr.x25519_private) (key:Cr.x25519_shared_secret) (bit:bool).
    v.own == DH.encode (Cr.x25519_public_from_private seed) /\ Cr.x25519_shared seed v.peer == Some key /\
    tracked ts v key bit db
  with (
    assert (w.peer == v.peer /\ w.own == v.own /\ w.transcript == v.transcript /\ w.client == v.client /\ w.server == v.server);
    assert (tracked ts w key bit db) by (
      FStar.Tactics.norm [delta_only [`%tracked;`%resident;`%nodes];iota;zeta]; FStar.Tactics.smt ());
    introduce exists (seed:Cr.x25519_private) (key:Cr.x25519_shared_secret) (bit:bool).
      w.own == DH.encode (Cr.x25519_public_from_private seed) /\ Cr.x25519_shared seed w.peer == Some key /\
      tracked ts w key bit db with seed key bit and ())

let advance (p:TLS.Crypto.primitives) (prior:Slots.past) (t:Atlas.KeySchedule.ActiveCut.tick TLS13.Spec.StateMachine.connection_state)
  (v:entry) (key:Cr.x25519_shared_secret) (bit:bool)
  (db:DB.state{Store.valid p db /\ tracked prior v key bit db}) (next:DB.state{Ext.extends db next}) :
  Lemma (requires (match Origin.issued t with | None -> True | Some pk ->
    not (FStar.List.Tot.mem (DH.encode pk) (Atlas.KeySchedule.ActiveSharedPreplay.prior db))))
    (ensures tracked (t::prior) v key bit next) =
  frame v key bit db next; Slots.advance p prior t v.peer v.own key bit db next

let vouched_advance (p:TLS.Crypto.primitives) (prior:Slots.past) (t:Atlas.KeySchedule.ActiveCut.tick TLS13.Spec.StateMachine.connection_state)
  (v:entry) (db:DB.state{Store.valid p db /\ vouched prior db v}) (next:DB.state{Ext.extends db next}) :
  Lemma (requires (match Origin.issued t with | None -> True | Some pk ->
    not (FStar.List.Tot.mem (DH.encode pk) (Atlas.KeySchedule.ActiveSharedPreplay.prior db))))
    (ensures vouched (t::prior) next v) =
  eliminate exists (seed:Cr.x25519_private) (key:Cr.x25519_shared_secret) (bit:bool).
    v.own == DH.encode (Cr.x25519_public_from_private seed) /\ Cr.x25519_shared seed v.peer == Some key /\
    tracked prior v key bit db
  with (advance p prior t v key bit db next)

let archive_advance (p:TLS.Crypto.primitives) (prior:Slots.past) (t:Atlas.KeySchedule.ActiveCut.tick TLS13.Spec.StateMachine.connection_state)
  (xs:cache) (db:DB.state{Store.valid p db /\ archived prior xs db}) (next:DB.state{Ext.extends db next}) :
  Lemma (requires (match Origin.issued t with | None -> True | Some pk ->
    not (FStar.List.Tot.mem (DH.encode pk) (Atlas.KeySchedule.ActiveSharedPreplay.prior db))))
    (ensures archived (t::prior) xs next) =
  let each (id:N.sid) (v:entry) : Lemma (FStar.List.Tot.memP (id,Some v) xs ==> vouched (t::prior) next v) =
    introduce FStar.List.Tot.memP (id,Some v) xs ==> vouched (t::prior) next v with
      vouched_advance p prior t v db next in
  FStar.Classical.forall_intro_2 each

let sound_advance (p:TLS.Crypto.primitives) (prior:Slots.past) (t:Atlas.KeySchedule.ActiveCut.tick TLS13.Spec.StateMachine.connection_state)
  (xs:cache) (db:DB.state{Store.valid p db /\ sound prior xs db}) (next:DB.state{Ext.extends db next}) :
  Lemma (requires (match Origin.issued t with | None -> True | Some pk ->
    not (FStar.List.Tot.mem (DH.encode pk) (Atlas.KeySchedule.ActiveSharedPreplay.prior db))))
    (ensures sound (t::prior) xs next) =
  archive_advance p prior t xs db next; archive_sound (t::prior) xs next

let sound_entry (ts:Slots.past) (xs:cache) (db:DB.state) (id:N.sid) :
  Lemma (requires sound ts xs db)
    (ensures (match lookup id xs with | None -> True | Some v -> vouched ts db v)) =
  lookup_mem id xs;
  match lookup id xs with | None -> () | Some v -> assert (FStar.List.Tot.memP (id,Some v) xs)

let sound_tomb (ts:Slots.past) (xs:cache) (db:DB.state) (id:N.sid) :
  Lemma (requires sound ts xs db) (ensures sound ts ((id,None)::xs) db) =
  archive_cons ts xs db id None; archive_sound ts ((id,None)::xs) db

let sound_progress (ts:Slots.past) (xs:cache) (db:DB.state) (id:N.sid) (v:entry) (c:cursor) :
  Lemma (requires sound ts xs db /\ lookup id xs == Some v)
    (ensures sound ts ((id,Some ({v with progress=c}))::xs) db) =
  let w = {v with progress=c} in
  sound_entry ts xs db id; vouched_progress ts db v c;
  archive_cons ts xs db id (Some w);
  archive_sound ts ((id,Some w)::xs) db

let sound_map (ts ts':Slots.past) (xs:cache) (db db':DB.state) :
  Lemma (requires sound ts xs db /\
    (forall (v:entry) (key:Cr.x25519_shared_secret) (bit:bool). tracked ts v key bit db ==> tracked ts' v key bit db'))
    (ensures sound ts' xs db') =
  let each (id:N.sid) (v:entry) : Lemma (FStar.List.Tot.memP (id,Some v) xs ==> vouched ts' db' v) =
    introduce FStar.List.Tot.memP (id,Some v) xs ==> vouched ts' db' v with (
      eliminate exists (seed:Cr.x25519_private) (key:Cr.x25519_shared_secret) (bit:bool).
        v.own == DH.encode (Cr.x25519_public_from_private seed) /\ Cr.x25519_shared seed v.peer == Some key /\
        tracked ts v key bit db
      with introduce exists (seed:Cr.x25519_private) (key:Cr.x25519_shared_secret) (bit:bool).
        v.own == DH.encode (Cr.x25519_public_from_private seed) /\ Cr.x25519_shared seed v.peer == Some key /\
        tracked ts' v key bit db' with seed key bit and ()) in
  FStar.Classical.forall_intro_2 each; archive_sound ts' xs db'

private let issuance_offers (e:C.setup) (z:C.joint e) (act:N.action) (limit:nat) (peer:Cr.x25519_public)
  (out:R.resumed state{R.pre_read e.limits e.index limit e.pr e.parse e.dh (fst z) act (snd z) peer out /\ not (fst out).prior_hit}) :
  Lemma (match (fst out).core with | E.Win -> False | E.Normal (_,mid) ->
    Slots.offers e.dh (Proj.trace Ep.project (fst out).native.past) mid) =
  let sample,_ = out in let E.Normal (_,mid) = sample.core in
  let prior = Proj.trace Ep.project (fst z).past in let t::_ = sample.native.past in
  reveal_opaque (`%R.written_core) (R.written_core e.dh (snd z) sample);
  reveal_opaque (`%R.drawn_hit) (R.drawn_hit e.dh (snd z) (fst z) sample);
  assert (R.shares (fst z) == Atlas.KeySchedule.ActiveSeedTable.shares prior);
  Slots.flight_offers e.pr e.parse e.dh prior (Proj.tick Ep.project t) (snd z) mid (R.exponent_of sample.draw) None;
  assert (Proj.trace Ep.project sample.native.past == Proj.tick Ep.project t::prior)

private let read_entry (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:Atlas.KeySchedule.X25519.functions)
  (peer:Cr.x25519_public) (own:nat) (key:Cr.x25519_shared_secret) (raw:B.bytes)
  (mid db:DB.state{Peer.readback p parse f mid db (DH.encode peer) own key raw}) :
  Lemma (let x = DH.encode peer in let msg = X.from_bytes raw in let r = Nodes.make_nodes x own msg msg in
    let answers = R.replies p r mid x key raw in
    resident {peer;own;transcript=raw;client=fst (fst answers);server=fst (snd answers);progress=Hellos} key (Some? (mid.exponents x)) db) =
  assert (let x = DH.encode peer in let msg = X.from_bytes raw in let r = Nodes.make_nodes x own msg msg in
    let answers = R.replies p r mid x key raw in
    resident {peer;own;transcript=raw;client=fst (fst answers);server=fst (snd answers);progress=Hellos} key (Some? (mid.exponents x)) db)
    by (FStar.Tactics.norm [delta_only [`%resident;`%nodes;`%R.replies;`%fst;`%snd];iota;zeta]; FStar.Tactics.smt ())

let clean_result (e:C.setup) (z:C.joint e) (old:cache) (id offered cap:nat) (peer:Cr.x25519_public)
  (out:R.resumed state) =
  let sample,end_ = out in match sample.core,end_ with | E.Normal (receipt,mid),E.Normal (s,db) ->
    let native = sample.native in
    s.base == C.observed e.index native /\
    native.world.public_log == (N.Drive id offered cap,receipt.F.reply)::(fst z).world.public_log /\
    (match s.flights with | (sid,value)::prior -> sid == id /\ prior == old /\
      (match value with | None -> True | Some v -> running receipt.F.reply /\ v.progress == Hellos /\ v.peer == peer /\ receipt.F.issued == Some (v.own,v.transcript) /\
        (exists material key. sample.draw == Some material /\ e.dh.shared (F.exponent material) peer == Some key /\
          v.own == DH.encode (e.dh.public (F.exponent material)) /\
          tracked (Proj.trace Ep.project native.past) v key (Some? (mid.DB.exponents (DH.encode peer))) db))
    | [] -> False)
  | _,_ -> False

let capture (e:C.setup) (z:C.joint e) (old:cache) (id offered cap limit:nat) (peer:Cr.x25519_public)
  (out:R.resumed state) :
  Lemma (requires (let act = N.Drive id offered cap in
    R.pre_read e.limits e.index limit e.pr e.parse e.dh (fst z) act (snd z) peer out /\
    R.observed_read limit e.pr e.parse e.dh peer (finish e.index {base=C.pc e z;flights=old} id offered cap peer) out /\
    not (fst out).prior_hit /\ not (fst out).mismatch))
    (ensures clean_result e z old id offered cap peer out) =
  let sample,end_ = out in let E.Normal (receipt,mid) = sample.core in let E.Normal (s,db) = end_ in
  let act = N.Drive id offered cap in let x = DH.encode peer in let ct = {base=C.pc e z;flights=old} in
  let done_ = finish e.index ct id offered cap peer in let h = sample.native.world.rng in
  issuance_offers e z act limit peer out;
  assert (C.flight_view e.index ct.base act h receipt == C.observed e.index sample.native);
  match receipt.F.issued with | None -> () | Some (y,raw) ->
    let msg = X.from_bytes raw in let r = Nodes.make_nodes x y msg msg in
    if B.length raw <= limit && Atlas.KeySchedule.ActivePairPrivateGenerate.matches e.parse x y msg then (
      eliminate exists material key. sample.draw == Some material /\ e.dh.shared (F.exponent material) peer == Some key /\
        Peer.readback e.pr e.parse e.dh mid db x y key raw /\
        s == done_ h receipt (Some (R.replies e.pr r mid x key raw)) with (
        let answers = R.replies e.pr r mid x key raw in
        let v = {peer;own=y;transcript=raw;client=fst (fst answers);server=fst (snd answers);progress=Hellos} in
        read_entry e.pr e.parse e.dh peer y key raw mid db;
        Slots.birth e.pr e.parse e.dh (Proj.trace Ep.project sample.native.past) peer y key raw mid db;
        assert (resident v key (Some? (mid.exponents x)) db);
        reveal_opaque (`%R.drawn_share) (R.drawn_share e.dh sample);
        assert (y == DH.encode (e.dh.public (F.exponent material)));
        introduce exists material' key'. sample.draw == Some material' /\ e.dh.shared (F.exponent material') peer == Some key' /\
          v.own == DH.encode (e.dh.public (F.exponent material')) /\
          tracked (Proj.trace Ep.project sample.native.past) v key' (Some? (mid.exponents x)) db with material key and ();
        assert (s.flights == (id,(if running receipt.reply then Some v else None))::old);
        assert (clean_result e z old id offered cap peer out) by (
          FStar.Tactics.norm [delta_only [`%clean_result];iota;zeta]; FStar.Tactics.smt ())))
    else (
      assert (s == done_ h receipt None);
      assert (s.flights == (id,None)::old);
      assert (clean_result e z old id offered cap peer out) by (
        FStar.Tactics.norm [delta_only [`%clean_result];iota;zeta]; FStar.Tactics.smt ()))

module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module RNG = Atlas.KeySchedule.RandomTrace
module St = Atlas.KeySchedule.ActiveClientStart
module Shared = Atlas.KeySchedule.ActiveSharedRefresh
module X25519 = Atlas.KeySchedule.X25519
module Buf = Atlas.KeySchedule.ActiveClassicalFlight

let preserved (e:C.setup) (z:C.joint e) (old:cache) (id:N.sid) (out:R.resumed state) =
  let sample,result = out in match result with | E.Win -> False | E.Normal (s,db) ->
    (forall (other:N.sid) (v:entry) (key:Cr.x25519_shared_secret) (bit:bool).
      other <> id /\ lookup other old == Some v /\ tracked (Proj.trace Ep.project (fst z).past) v key bit (snd z) ==>
      lookup other s.flights == Some v /\ tracked (Proj.trace Ep.project sample.native.past) v key bit db) /\
    (forall (v:entry). vouched (Proj.trace Ep.project (fst z).past) (snd z) v ==>
      vouched (Proj.trace Ep.project sample.native.past) db v)

private let preserve (e:C.setup) (z:C.joint e) (old:cache) (id offered cap:nat) (peer:Cr.x25519_public)
  (out:R.resumed state{clean_result e z old id offered cap peer out /\ R.read_post e.pr e.dh (snd z) out /\
    R.scheduled e.limits (fst z) (N.Drive id offered cap) (fst out)}) :
  Lemma (preserved e z old id out) =
  let sample,result = out in let E.Normal (s,db) = result in let (who,value)::rest = s.flights in
  let tick::_ = sample.native.past in let prior = Proj.trace Ep.project (fst z).past in
  let t = Proj.tick Ep.project tick in assert (Proj.trace Ep.project sample.native.past == t::prior);
  introduce forall (other:N.sid) (v:entry) (key:Cr.x25519_shared_secret) (bit:bool).
    other <> id /\ lookup other old == Some v /\ tracked prior v key bit (snd z) ==>
      lookup other s.flights == Some v /\ tracked (Proj.trace Ep.project sample.native.past) v key bit db
    with (if other <> id && lookup other old == Some v && tracked prior v key bit (snd z) then
      advance e.pr prior t v key bit (snd z) db);
  let keep (v:entry) : Lemma (vouched prior (snd z) v ==> vouched (Proj.trace Ep.project sample.native.past) db v) =
    introduce vouched prior (snd z) v ==> vouched (Proj.trace Ep.project sample.native.past) db v with
      vouched_advance e.pr prior t v (snd z) db in
  FStar.Classical.forall_intro keep

let command (e:C.setup) (codec:Buf.functions) (policy:RNG.failure_policy) (s:state)
  (id offered cap limit:nat) (p:FP.selection) =
  R.clocked policy s.base.rng e.parse limit p.pk (FP.build codec p.flight) (F.probe e.dh p.pk) (FP.room p.flight)
    cap p.ticks (finish e.index s id offered cap p.pk)

let refresh_draw (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat)
  (dir:N.directory) (f:End.parameters pub time n) (e:C.setup) (z:C.joint e) (old:cache)
  (id offered cap:nat{cap <= (fst z).world.output_left})
  (c:Atlas.KeySchedule.ActivePairRefresh.cell (fst z) id) (ep:Ep.local{Buf.selected dir ep})
  (limit:nat) (p:FP.selection) =
  let ctl = {base=C.pc e z;flights=old} in
  R.refresh_draw dir f e.limits e.kernel id offered cap (fst z) c ep p.ticks p.pk limit e.pr e.parse (snd z)
    (FP.build f.hello p.flight) (F.probe f.x p.pk) (FP.room p.flight) (finish e.index ctl id offered cap p.pk)

let sampled (#pub:N.public_setup) (#time:FStar.SizeT.t) (#n:nat) (#count:pos)
  (keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n)
  (clock:FStar.SizeT.t) (tail:N.kernel Ep.local{X25519.realizes f.x /\ Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (z:C.joint e) (old:cache) (id offered cap:nat{cap <= (fst z).world.output_left /\ (fst z).world.work_left > 0})
  (p:FP.selection{FP.select id (C.pc e z).arrivals == Some p}) (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (c:Atlas.KeySchedule.ActivePairRefresh.cell (fst z) id{Atlas.KeySchedule.ActiveSessionChain.slot (fst z).world (fst z).past id /\
    Buf.selected (Alias.directory bs) c.local}) (ep:Atlas.KeySchedule.ActiveMixedRefresh.endpoint src p.ticks{ep == c.local})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) (l:T.state Ep.local -> Tot real) (r:E.result (state & DB.state) -> Tot real) :
  Tot (law:D.dist (R.resumed state){let act = N.Drive id offered cap in let ctl = {base=C.pc e z;flights=old} in
    law == refresh_draw (Alias.directory bs) f e z old id offered cap c ep limit p /\
    D.expect law (fun out -> l (R.native (fst out))) == D.expect (T.step e.limits e.kernel (fst z) act) l /\
    D.expect law (fun out -> r (snd out)) == D.expect (E.run (command e f.hello f.policy ctl id offered cap limit p) (C.step e) (snd z)) r /\
    D.probability law (fun out -> R.hit (fst out)) <=. Shared.guarded_risk f.x (snd z) (R.shares (fst z)) /\
    D.probability law (fun out -> R.mismatch (fst out)) == D.probability #Shared.draw
      (RNG.ideal_source f.policy (St.representative ctl.base.rng) 128) (F.probe_mismatch f.x p.pk) /\
    D.supported law (R.read_post e.pr e.dh (snd z)) /\
    D.supported law (R.pre_read e.limits e.index limit e.pr e.parse e.dh (fst z) act (snd z) p.pk) /\
    D.supported law (R.observed_read limit e.pr e.parse e.dh p.pk (finish e.index ctl id offered cap p.pk)) /\
    D.supported law (fun out -> not (fst out).prior_hit /\ not (fst out).mismatch ==>
      clean_result e z old id offered cap p.pk out /\ preserved e z old id out)}) =
  let st = fst z in let db = snd z in let act = N.Drive id offered cap in
  let ctl = {base=C.pc e z;flights=old} in let done_ = finish e.index ctl id offered cap p.pk in
  let build = FP.build f.hello p.flight in let ready = F.probe f.x p.pk in let room = FP.room p.flight in
  FP.current st.world st.past id c p;
  assert (Atlas.KeySchedule.ActiveServerHelloWrite.ready ep.conn);
  FP.selected f.hello p.flight ep.conn p.pk ();
  let law = R.refresh_draw (Alias.directory bs) f e.limits e.kernel id offered cap st c ep p.ticks p.pk limit e.pr e.parse db
    build ready room done_ in
  R.clocked_refresh keys bs f clock tail () e.limits id offered cap st c src p.ticks ep p.pk e.index limit e.pr e.parse db done_ build l r;
  let first = R.pre_read #state e.limits e.index limit e.pr e.parse e.dh st act db p.pk in
  let seen = R.observed_read limit e.pr e.parse e.dh p.pk done_ in
  D.supported_conj law first seen;
  let post = R.read_post #state e.pr e.dh db in
  D.supported_conj law (fun out -> first out /\ seen out) post;
  let ok (out:R.resumed state) = not (fst out).prior_hit /\ not (fst out).mismatch ==>
    clean_result e z old id offered cap p.pk out /\ preserved e z old id out in
  let each (out:R.resumed state) : Lemma ((first out /\ seen out) /\ post out ==> ok out) =
    if first out && seen out && post out && not (fst out).prior_hit && not (fst out).mismatch then (
      capture e z old id offered cap limit p.pk out; preserve e z old id offered cap p.pk out) in
  FStar.Classical.forall_intro each; D.supported_mono law (fun out -> (first out /\ seen out) /\ post out) ok;
  law

let refresh_sound (e:C.setup{X25519.realizes e.dh}) (z:C.joint e)
  (xs:cache{sound (Proj.trace Ep.project (fst z).past) xs (snd z)}) (id offered cap:nat) (peer:Cr.x25519_public)
  (out:R.resumed state{clean_result e z xs id offered cap peer out /\ preserved e z xs id out}) :
  Lemma (match snd out with | E.Win -> False | E.Normal (s,db) ->
    sound (Proj.trace Ep.project (fst out).native.past) s.flights db) =
  let sample,result = out in let E.Normal (_,mid) = sample.core in let E.Normal (s,db) = result in
  let (who,value)::rest = s.flights in
  let prior = Proj.trace Ep.project (fst z).past in let next = Proj.trace Ep.project sample.native.past in
  (match value with | None -> () | Some v ->
    let bit = Some? (mid.DB.exponents (DH.encode peer)) in
    eliminate exists material key. sample.draw == Some material /\ e.dh.shared (F.exponent material) peer == Some key /\
      v.own == DH.encode (e.dh.public (F.exponent material)) /\ tracked next v key bit db
    with (let seed = F.exponent material in
      introduce exists (seed:Cr.x25519_private) (key:Cr.x25519_shared_secret) (bit:bool).
        v.own == DH.encode (Cr.x25519_public_from_private seed) /\ Cr.x25519_shared seed v.peer == Some key /\
        tracked next v key bit db with seed key bit and ()));
  let each (other:N.sid) (v:entry) : Lemma (FStar.List.Tot.memP (other,Some v) rest ==> vouched next db v) =
    introduce FStar.List.Tot.memP (other,Some v) rest ==> vouched next db v with
      assert (vouched prior (snd z) v) in
  FStar.Classical.forall_intro_2 each;
  archive_cons next rest db who value; archive_sound next s.flights db

module Quiet = Atlas.KeySchedule.ActiveAppQuiet
module Cut = Atlas.KeySchedule.ActiveCut
module O = SSProve.Oracle
module Scheduler = Atlas.KeySchedule.ActiveAppScheduler

unfold type aligned (e:C.setup) = z:(C.joint e & cache){
  sound (Proj.trace Ep.project (fst (fst z)).past) (snd z) (snd (fst z))}

let control (e:C.setup) (z:aligned e) : state = {base=C.pc e (fst z);flights=snd z}
let initial (e:C.setup) : aligned e = C.origin e,[]

let quiet_slots (xs:cache) (act:N.action) : cache =
  match act with | N.Disconnect id -> (id,None)::xs | _ -> xs

let administrative (e:C.setup) (s:state) (act:N.action) : Scheduler.code state =
  O.bind (C.admin e.decode e.pub.certificates (Quiet.disclose e.kernel.credentials) e.index e.limits s.base act)
    (fun base -> O.Ret {base;flights=quiet_slots s.flights act})

let quiet (e:C.setup) (z:aligned e) (act:N.action{not (C.ready e (control e z).base act)}) :
  Tot (u:aligned e{T.step e.limits e.kernel (fst (fst z)) act == D.Return (fst (fst u)) /\
    E.run (administrative e (control e z) act) (C.step e) (snd (fst z)) ==
      D.Return (E.Normal (control e u,snd (fst u)))}) =
  let joint,xs = z in let st,db = joint in
  let u = C.quiet_next e joint act in let next = fst u in
  Quiet.public_turn e.limits e.pub e.kernel e.decode e.index st act db (C.step e);
  let t:Cut.tick Ep.local = Cut.Quiet (T.disclosure e.kernel act) in
  assert (next.past == t::st.past);
  let prior = Proj.trace Ep.project st.past in let silent = Proj.tick Ep.project t in
  let slots = quiet_slots xs act in
  Ext.reflexive db; archive_advance e.pr prior silent xs db db;
  (match act with | N.Disconnect other -> archive_cons (silent::prior) xs db other None | _ -> ());
  archive_sound (silent::prior) slots db;
  assert (Proj.trace Ep.project next.past == silent::prior);
  assert (sound (Proj.trace Ep.project next.past) slots (snd u));
  let cmd = C.admin e.decode e.pub.certificates (Quiet.disclose e.kernel.credentials) e.index e.limits (C.pc e joint) act in
  assert (cmd == O.Ret (C.pc e u));
  u,slots

module Finished = Atlas.KeySchedule.Finished
module Writer = Atlas.KeySchedule.ActiveAppPeerWriter
module Ag = Atlas.KeySchedule.ActiveAgreement
module Prod = Atlas.KeySchedule.ActiveProductionLaw
module After = Atlas.KeySchedule.ActiveAppAfterReads

let operations (mac:Finished.builder) (v:entry) (before:B.bytes) =
  let fin = mac (X.from_bytes before) v.server.TLS.Store.value in
  A.application_commands (Nodes.make_nodes (DH.encode v.peer) v.own (X.from_bytes v.transcript) fin)

type part = | EE | Cert | CV
let wrote (v:entry) (kind:part) (body:B.bytes) =
  match v.progress,kind with
  | Hellos,EE -> Some {v with progress=Extensions (B.append v.transcript body)}
  | Extensions prior,Cert -> Some {v with progress=Certificate (B.append prior body)}
  | Certificate prior,CV -> Some {v with progress=Signed (B.append prior body)}
  | Signature prior _,CV -> Some {v with progress=Signed (B.append prior body)}
  | _ -> None

let vouched_wrote (ts:Slots.past) (db:DB.state) (v:entry) (kind:part) (body:B.bytes) :
  Lemma (requires vouched ts db v) (ensures (match wrote v kind body with | None -> True | Some u -> vouched ts db u)) =
  match v.progress,kind with
  | Hellos,EE -> vouched_progress ts db v (Extensions (B.append v.transcript body))
  | Extensions prior,Cert -> vouched_progress ts db v (Certificate (B.append prior body))
  | Certificate prior,CV -> vouched_progress ts db v (Signed (B.append prior body))
  | Signature prior _,CV -> vouched_progress ts db v (Signed (B.append prior body))
  | _ -> ()

let record_write (xs:cache) (id:N.sid) (kind:part) (body:B.bytes) (running:bool) : cache =
  let next = match lookup id xs with | Some v -> if running then wrote v kind body else None | None -> None in
  (id,next)::xs

module ExtensionsLaw = Atlas.KeySchedule.ActiveExtensionsLaw
module CertificateLaw = Atlas.KeySchedule.ActiveCertificateLaw
module VerifyLaw = Atlas.KeySchedule.ActiveCertificateVerifyLaw

let transcript (ep:Ep.local) = ep.conn.cs_model.model_handshake.hs_transcript

let extensions_cursor (f:ExtensionsLaw.functions) (ep:Ep.local{ExtensionsLaw.selected ep}) (av cap:nat)
  (xs:cache) (id:N.sid) (v:entry{lookup id xs == Some v /\ v.progress == Hellos /\ v.transcript == transcript ep}) :
  Lemma (let q = ExtensionsLaw.issue f ep av cap in let run = q.outcome = N.Running in
    lookup id (record_write xs id EE f.body run) ==
    (if run then Some {v with progress=Extensions (transcript q.local')} else None)) =
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  let wire = f.packet w.alg k iv in
  assert ((ExtensionsLaw.issue f ep av cap).local'.conn == ExtensionsLaw.sent f ep.conn wire)

let certificate_cursor (f:CertificateLaw.functions) (ep:Ep.local{CertificateLaw.selected ep}) (av cap:nat)
  (xs:cache) (id:N.sid) (v:entry{lookup id xs == Some v /\ v.progress == Extensions (transcript ep)}) :
  Lemma (let q = CertificateLaw.issue f ep av cap in let run = q.outcome = N.Running in
    let w = ep.conn.cs_model.model_record.record_write in let cfg = Some?.v ep.conn.cs_model.model_config.config_server in
    let _,body,_ = f w.alg (Some?.v w.key) (Some?.v w.static_iv) cfg.server_certificate_chain in
    lookup id (record_write xs id Cert body run) ==
    (if run then Some {v with progress=Certificate (transcript q.local')} else None)) =
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  let Some cfg = ep.conn.cs_model.model_config.config_server in let chain = cfg.server_certificate_chain in
  let cert,body,wire = f w.alg k iv chain in
  assert ((CertificateLaw.issue f ep av cap).local'.conn == CertificateLaw.sent ep.conn chain cert body wire)

let verify_cursor (f:VerifyLaw.functions) (ep:Ep.local{VerifyLaw.selected ep}) (av cap:nat)
  (xs:cache) (id:N.sid) (v:entry{lookup id xs == Some v /\ (match v.progress with
    | Certificate prior | Signature prior _ -> prior == transcript ep | _ -> False)}) :
  Lemma (let q = VerifyLaw.issue f ep av cap in let run = q.outcome = N.Running in
    let w = ep.conn.cs_model.model_record.record_write in let cv = Some?.v ep.conn.cs_model.model_handshake.hs_certificate_verify in
    let body,_ = f w.alg (Some?.v w.key) (Some?.v w.static_iv) cv.signature in
    lookup id (record_write xs id CV body run) ==
    (if run then Some {v with progress=Signed (transcript q.local')} else None)) =
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  let Some cv = ep.conn.cs_model.model_handshake.hs_certificate_verify in let body,wire = f w.alg k iv cv.signature in
  assert ((VerifyLaw.issue f ep av cap).local'.conn == VerifyLaw.sent ep.conn cv body wire);
  match v.progress with | Certificate _ | Signature _ _ -> () | _ -> false_elim ()

let writer_tick (mac:Finished.builder) (s:state) (id:N.sid) =
  match lookup id s.flights with | None -> None | Some v ->
    match v.progress with | Signed before -> Some (operations mac v before) | _ -> None

let matches (v:entry) (server:Ag.local) =
  v.transcript == Ag.hellos server.messages /\ v.peer == server.messages.client_public /\
  v.own == DH.encode server.messages.server_public

let finish_address (limit:nat) (mac:Finished.builder{Finished.realizes limit mac}) (v:entry)
  (server:Ag.local{matches v server}) (bit:bool) (db:DB.state{resident v server.shared bit db})
  (before:B.bytes{before == Ag.pre_finished server.messages /\ B.length before <= limit}) :
  Lemma (operations mac v before == A.application_commands (Writer.nodes server (Ag.tag server))) =
  assert (v.server.TLS.Store.value == X.encode (Ag.sht server));
  Finished.correspondence limit mac before (Ag.sht server);
  let fin = mac (X.from_bytes before) v.server.TLS.Store.value in
  X.bytes_roundtrip fin;
  assert (X.to_bytes fin == Ag.finished server.messages (Ag.tag server))

let write (#limit:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables limit) (codec:Prod.functions limit)
  (mac:Finished.builder{Finished.realizes limit mac}) (point:N.point) (b:N.limits) (st:T.state Ep.local)
  (tail:N.kernel Ep.local) (id:N.sid)
  (c:N.cell Ep.local{st.world.at id == Some c /\ c.live /\ c.side == N.Server /\ Prod.selected limit c.local})
  (offered cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0}) (v:entry)
  (server:Ag.local{Ag.server server /\ matches v server}) (sel:TLS13.Spec.StateMachine.server_handshake_selection)
  (before:B.bytes{before == Ag.pre_finished server.messages}) (bit:bool)
  (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees limit parse}) (dh:TLS.Core.dh)
  (db:DB.state{Store.valid p db /\ Atlas.KeySchedule.ActiveAppStartupLedger.ledger st db /\
    tracked (Proj.trace Ep.project st.past) v server.shared bit db}) :
  Lemma (requires (let h = c.local.conn.cs_model.model_handshake in h.hs_transcript == before /\
    Atlas.KeySchedule.ActiveServer.local_receipt server c.local.conn sel /\ Prod.coherent h /\
    (match h.hs_certificate_verify with | Some cv -> TLS13.Wire.Semantics.certificateVerify_scheme cv ==
      TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False)))
    (ensures After.joint_step (Origin.policy Ep.project st) p db
      (T.step b (Prod.kernel tab codec point tail) st (N.Drive id offered cap))
      (HS.run p parse dh db (operations mac v before))) =
  After.writer tab codec point c.local (min offered (B.length c.pending)) cap server sel;
  finish_address limit mac v server bit db before;
  assert (Writer.resident server bit db);
  Writer.stamped tab codec point b st tail id c offered cap server sel bit p parse dh db

module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types

private let same_return (b:N.limits) (k small:N.kernel Ep.local) (st:T.state Ep.local) (id:N.sid)
  (c:N.cell Ep.local{st.world.at id == Some c /\ c.live})
  (offered cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0})
  (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap) :
  Lemma (requires (let input = B.take (min offered (B.length c.pending)) c.pending in let work = min b.per_drive st.world.work_left in
    k.drive c.side c.local st.world.rng input cap work == D.Return q /\
    small.drive c.side c.local st.world.rng input cap work == D.Return q))
    (ensures T.step b k st (N.Drive id offered cap) == T.step b small st (N.Drive id offered cap)) =
  let av = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in let act = N.Drive id offered cap in
  let a = T.driven k st id c av cap work act q in let u = T.driven small st id c av cap work act q in
  T.driven_step b small st id offered cap c; T.driven_step b k st id offered cap c;
  assert (a.world == u.world /\ a.past == u.past);
  assert (T.step b k st act == D.Return a /\ T.step b small st act == D.Return u)

private let selected_issue (#n:nat) (tab:Atlas.KeySchedule.ActiveInstallLaw.tables n) (codec:Prod.functions n)
  (point:N.point) (tail:N.kernel Ep.local) (ep:Ep.local{Prod.selected n ep}) (rng:N.rng_history)
  (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((Prod.kernel tab codec point tail).drive N.Server ep rng input cap work ==
    D.Return (Prod.issue tab codec point ep (B.length input) cap)) = ()

private let prefix_length (data:B.bytes) (av:nat{av <= B.length data}) :
  Lemma (B.length (B.take av data) == av) = ()

let provisioned_write (#pub:N.public_setup) (#time:FStar.SizeT.t) (#limit:nat) (#count:pos)
  (keys:Atlas.KeySchedule.ActiveCredentialUnion.provisioning count) (bs:list (Alias.binding keys))
  (f:End.parameters pub time limit) (clock:FStar.SizeT.t) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (b:N.limits) (st:T.state Ep.local) (id:N.sid)
  (c:N.cell Ep.local{st.world.at id == Some c /\ c.live /\ c.side == N.Server /\ Prod.selected limit c.local /\
    Ep.synchronized c.local /\ ST.server_end_to_end_invariant c.local.conn})
  (cred:Alias.binding keys{FStar.List.Tot.memP cred bs /\ (match c.local.conn.cs_model.model_config.config_server with
    | Some cfg -> cfg.CS.server_credential_identity == cred.leaf | None -> False)})
  (offered cap:nat{cap <= st.world.output_left /\ st.world.work_left > 0}) (s:state) (v:entry{lookup id s.flights == Some v})
  (server:Ag.local{Ag.server server /\ matches v server}) (sel:CS.server_handshake_selection)
  (before:B.bytes{before == Ag.pre_finished server.messages}) (bit:bool)
  (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript{Atlas.KeySchedule.Transcript.agrees limit parse}) (dh:TLS.Core.dh)
  (db:DB.state{Store.valid p db /\ Atlas.KeySchedule.ActiveAppStartupLedger.ledger st db /\
    tracked (Proj.trace Ep.project st.past) v server.shared bit db}) :
  Lemma (requires (let h = c.local.conn.cs_model.model_handshake in h.hs_transcript == before /\
    v.progress == Signed before /\ Atlas.KeySchedule.ActiveServer.local_receipt server c.local.conn sel /\
    (match h.hs_certificate_verify with | Some cv -> TLS13.Wire.Semantics.certificateVerify_scheme cv ==
      TLS13.Types.Ecdsa_secp256r1_sha256 | None -> False)))
    (ensures (match writer_tick f.mac s id with | None -> False | Some ops ->
      After.joint_step (Origin.policy Ep.project st) p db
      (T.step b (End.kernel keys bs f clock tail ()) st (N.Drive id offered cap))
      (HS.run p parse dh db ops))) =
  let k = End.kernel keys bs f clock tail () in let act = N.Drive id offered cap in
  let src = Server.source keys cred c.local.conn.cs_model.model_config in let point = src.cred.verification_point in
  let small = Prod.kernel f.protected.installs f.protected.finished point tail in
  let av = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let q = Prod.issue f.protected.installs f.protected.finished point c.local av cap in
  let input = B.take av c.pending in
  prefix_length c.pending av;
  End.production keys bs f clock tail () b st.world id c cred offered cap;
  selected_issue f.protected.installs f.protected.finished point tail c.local st.world.rng input cap work;
  same_return b k small st id c offered cap q;
  Prod.checkpoint c.local.conn;
  write f.protected.installs f.protected.finished f.mac point b st tail id c offered cap v server sel before bit p parse dh db
