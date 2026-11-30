module Atlas.KeySchedule.ActiveAppClientRegistration

module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveAppController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module O = Atlas.KeySchedule.ActiveAppOriginWalk
module S = Atlas.KeySchedule.ActiveAppClientOfferSeed
module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module Game = Atlas.KeySchedule.ActivePairStartupGame
module P = Atlas.KeySchedule.ActivePairOfferCoupling
module W = Atlas.KeySchedule.ActivePairOfferWait
module Cursor = Atlas.KeySchedule.ActivePairOfferCursor
module CS = TLS13.Spec.StateMachine
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module SZ = FStar.SizeT
module B = TLS13.Bytes
module L = FStar.List.Tot

type cut = {name:TLS13.Types.hostname;start:nat;pending:B.bytes}

// A refused drive is not startup. An allocation or disconnect invalidates
// an older cut even when the receipt list still contains its offer.
let rec cut_at (id:N.sid) (h:N.history) : Tot (option cut) (decreases h) =
  match h with | [] -> None | (a,r)::prior ->
  match a,r with
  | N.Start _ _,N.Started i | N.Disconnect i,N.Ok -> if i = id then None else cut_at id prior
  | N.Drive i _ _,N.Output _ status -> if i <> id then cut_at id prior else
    (match Client.fresh id prior with | Some name ->
      if status = N.Running then Some {name;start=1 + L.length prior;pending=S.queued id prior} else None
     | None -> cut_at id prior)
  | _ -> cut_at id prior

// The oldest entry is the startup offer: a later tick of the same session
// cannot replace it.
let rec offer_at (id:N.sid) (xs:Ledger.offers) : Tot (option CS.handshake_start) (decreases xs) =
  match xs with | [] -> None | (i,v)::rest ->
    match offer_at id rest with | Some old -> Some old | None -> if id = i then Some v else None

let image (clock:SZ.t{SZ.v clock > 0}) (c:cut) (v:CS.handshake_start) : Turn.image =
  {cursor={W.progress=W.Prefix (Cursor.Live Cursor.StartupDrain (SZ.v clock) v);physical=B.empty;ahead=B.empty};
   pending=c.pending}

let registration (clock:SZ.t{SZ.v clock > 0}) (id:N.sid) (s:C.control) =
  match cut_at id s.log,offer_at id s.offers with
  | Some c,Some v -> Some (c,image clock c v)
  | _ -> None

let startup (clock:SZ.t{SZ.v clock > 0}) (id offered cap:nat) (s:C.control)
  (name:TLS13.Types.hostname{Client.fresh id s.log == Some name}) (r:Game.receipt)
  (v:CS.handshake_start{r.offer == Some v /\ r.reply == N.Output B.empty N.Running /\ offer_at id s.offers == None}) :
  Lemma (let a = N.Drive id offered cap in
    let s' = {s with log=(a,r.reply)::s.log;offers=Ledger.remember a r.offer s.offers} in
    let c = {name;start=1 + L.length s.log;pending=S.queued id s.log} in
    registration clock id s' == Some (c,image clock c v) /\ S.origin clock id s.log r == Some (image clock c v)) = ()

let command (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (id offered cap j:nat) (s:F.state) =
  match registration clock id s.base with | None -> None | Some (c,img) ->
    Turn.command (profiles c.name) id c.start (Some img) j s offered cap

let tracks (e:C.setup) (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (z:O.state e) =
  forall id. match registration clock id (F.control e z).base with
    | None -> True | Some (c,img) -> Turn.tracks (profiles c.name) id c.start (Some img) (fst (fst z)).world

let initial (e:C.setup) (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) :
  Lemma (tracks e profiles clock (O.initial e)) = ()

module Q = Atlas.KeySchedule.ActiveAppQuiet
module Cut = Atlas.KeySchedule.ActiveCut

private let quiet_cut (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s) (a:N.action) (id:N.sid) :
  Lemma (let next = cut_at id ((a,Q.observed b k w a)::w.public_log) in
    Some? next ==> next == cut_at id w.public_log) =
  match a with | N.Start _ _ | N.Disconnect _ | N.Feed _ _ | N.Drive _ _ _ | N.CorruptSigningKey _ -> ()

let quiet (e:C.setup) (profiles:(TLS13.Types.hostname -> P.profile){forall name. P.dispatch (profiles name) e.kernel})
  (clock:SZ.t{SZ.v clock > 0}) (z:O.state e{tracks e profiles clock z})
  (a:N.action{not (C.ready e (F.control e z).base a)}) :
  GTot (u:O.state e{u == F.quiet e z a /\ tracks e profiles clock u}) =
  Atlas.KeySchedule.ActiveAppWriterAgreement.administrative e z a;
  let u = F.quiet e z a in let st,db = fst z in let w = st.world in let next = fst (fst u) in
  Q.decide e.limits e.kernel w (Q.replay e.limits w.public_log) a;
  let r = Q.observed e.limits e.kernel w a in let point = T.disclosure e.kernel a in
  Q.paired e.index e.limits e.kernel st a db (C.step e);
  assert (next.past == Cut.Quiet point::st.past);
  (match point with | None | Some _ -> assert (next.world.public_log == (a,r)::w.public_log));
  let one (i:N.sid) : Lemma (match registration clock i (F.control e u).base with
    | None -> True | Some (c,img) -> Turn.tracks (profiles c.name) i c.start (Some img) next.world) =
    quiet_cut e.limits e.kernel w a i;
    match registration clock i (F.control e u).base with | None -> () | Some (c,img) ->
      assert (registration clock i (F.control e z).base == Some (c,img));
      let p = profiles c.name in let ok = Turn.tracks p i c.start (Some img) in
      assert (ok w); Turn.round p e.kernel e.limits i c.start (Some img) w a;
      Atlas.KeySchedule.ActivePairStartupResidual.pull (T.step e.limits e.kernel st a) (fun x -> x.T.world) ok in
  FStar.Classical.forall_intro one; u

private let rec used (id:N.sid) (h:N.history) :
  Lemma (ensures Some? (cut_at id h) ==> Client.fresh id h == None) (decreases h) =
  match h with | [] -> () | (a,r)::prior -> used id prior;
    match a,r with
    | N.Start _ _,N.Started _ | N.Disconnect _,N.Ok | N.Drive _ _ _,N.Output _ _ | _,_ -> ()

private let driven_cut (id i offered cap:nat) (h:N.history{Some? (cut_at id h)}) (bytes:B.bytes) (status:N.status) :
  Lemma (cut_at i ((N.Drive id offered cap,N.Output bytes status)::h) == cut_at i h) =
  used id h; if i = id then () else ()

let frame (e:C.setup) (profiles:(TLS13.Types.hostname -> P.profile){forall name. P.dispatch (profiles name) e.kernel})
  (clock:SZ.t{SZ.v clock > 0}) (z:O.state e{tracks e profiles clock z}) (id offered cap:nat)
  (u:O.state e) (bytes:B.bytes) (status:N.status) :
  Lemma (requires (let pc = (F.control e z).base in let next = (F.control e u).base in
    Some? (registration clock id pc) /\ next.offers == pc.offers /\
    next.log == (N.Drive id offered cap,N.Output bytes status)::pc.log /\
    T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u))))
    (ensures tracks e profiles clock u) =
  let pc = (F.control e z).base in let w = (fst (fst z)).world in
  let act = N.Drive id offered cap in used id pc.log;
  let one (i:N.sid) : Lemma (match registration clock i (F.control e u).base with
    | None -> True | Some (c,img) -> Turn.tracks (profiles c.name) i c.start (Some img) (fst (fst u)).world) =
    driven_cut id i offered cap pc.log bytes status;
    match registration clock i pc with | None -> () | Some (c,img) ->
      let ok = Turn.tracks (profiles c.name) i c.start (Some img) in
      assert (ok w); Turn.round (profiles c.name) e.kernel e.limits i c.start (Some img) w act;
      Atlas.KeySchedule.ActivePairStartupResidual.pull (T.step e.limits e.kernel (fst (fst z)) act) (fun x -> x.T.world) ok in
  FStar.Classical.forall_intro one

let reached (e:C.setup) (profiles:(TLS13.Types.hostname -> P.profile){forall name. P.dispatch (profiles name) e.kernel})
  (clock:SZ.t{SZ.v clock > 0}) (z:O.state e{tracks e profiles clock z})
  (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (pc:F.state{command profiles clock id offered cap e.index (F.control e z) == Some pc}) :
  GTot (u:O.state e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    F.control e u == pc /\ snd (fst u) == snd (fst z) /\ snd u == snd z /\ tracks e profiles clock u}) =
  let Some (c,img) = registration clock id (F.control e z).base in
  let p = profiles c.name in
  let u = Turn.reached e p id c.start (Some img) z offered cap pc in
  let Some v = Turn.replay p id c.start (Some img) (F.control e z).base.log in
  let Some (reply,_) = Turn.advance p v offered cap in
  let Some (_,op) = W.turn p.cfg p.ser (SZ.v p.network) cap p.width p.clear
    (B.take (min offered (B.length v.pending)) v.pending) v.cursor in
  (match op with | W.Output _ | W.Input _ _ -> assert (N.Output? reply));
  let N.Output bytes status = reply in frame e profiles clock z id offered cap u bytes status; u

module DH = Atlas.KeySchedule.ActiveAppClientOfferDH
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint

let alternate (profiles:TLS13.Types.hostname -> P.profile) (f:Atlas.KeySchedule.ActiveClassicalFlight.functions)
  (clock:SZ.t{SZ.v clock > 0}) (id:N.sid) (s:C.control) =
  match registration clock id s with | None -> None | Some (c,img) ->
    match Turn.replay (profiles c.name) id c.start (Some img) s.log with | None -> None | Some v ->
      DH.alternate f v.cursor

let alternate_reached (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (z:O.state e{tracks e f.profiles clock z})
  (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (v:option TLS13.Crypto.Spec.kex_shared_secret{alternate f.profiles f.hello clock id (F.control e z).base == Some v}) :
  GTot (u:O.state e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    F.control e u == Turn.observed e.index (F.control e z) id offered cap
      (N.Output B.empty (if Some? v then N.Running else N.Failure)) /\
    snd (fst u) == snd (fst z) /\ snd u == snd z /\ tracks e f.profiles clock u}) =
  let s = (F.control e z).base in let Some (c,img) = registration clock id s in
  let Some old = Turn.replay (f.profiles c.name) id c.start (Some img) s.log in
  let u = DH.alternate_turn keys bs f clock tail () e c.name id c.start (Some img) z offered cap old v in
  let profile (name:TLS13.Types.hostname) : Lemma (P.dispatch (f.profiles name) e.kernel) =
    End.dispatch keys bs f clock tail () name in
  FStar.Classical.forall_intro profile;
  frame e f.profiles clock z id offered cap u B.empty (if Some? v then N.Running else N.Failure); u

let refusal (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (id:N.sid) (s:C.control) =
  match registration clock id s with | None -> false | Some (c,img) ->
    match Turn.replay (profiles c.name) id c.start (Some img) s.log with | None -> false | Some v ->
      DH.refusing v.cursor

let refusal_reached (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (z:O.state e{tracks e f.profiles clock z})
  (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0 /\
    refusal f.profiles clock id (F.control e z).base}) :
  GTot (u:O.state e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    F.control e u == Turn.observed e.index (F.control e z) id offered cap (N.Output B.empty N.Failure) /\
    snd (fst u) == snd (fst z) /\ snd u == snd z /\ tracks e f.profiles clock u}) =
  let s = (F.control e z).base in let Some (c,img) = registration clock id s in
  let Some old = Turn.replay (f.profiles c.name) id c.start (Some img) s.log in
  let u = DH.refused_turn keys bs f clock tail () e c.name id c.start (Some img) z offered cap old in
  let profile (name:TLS13.Types.hostname) : Lemma (P.dispatch (f.profiles name) e.kernel) =
    End.dispatch keys bs f clock tail () name in
  FStar.Classical.forall_intro profile;
  frame e f.profiles clock z id offered cap u B.empty N.Failure; u

module Stopped = SSProve.Stopped

let installed (e:C.setup) (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0})
  (id:N.sid) (a:N.strategy) (fuel:nat) (out:Ledger.pair) =
  let u,result = out in let pc = C.observed e.index u in
  match result with | Stopped.Win -> False | Stopped.Normal (r,_) ->
    match registration clock id pc,r.offer with
    | None,None -> True
    | Some (c,img),Some v -> img == image clock c v /\
      D.supported (N.interact e.limits e.kernel a fuel u.world) (Turn.tracks (profiles c.name) id c.start (Some img))
    | _,_ -> False

private let failed (clock:SZ.t{SZ.v clock > 0}) (id offered cap:nat) (old next:C.control)
  (name:TLS13.Types.hostname{Client.fresh id old.log == Some name})
  (_:unit{next.log == (N.Drive id offered cap,N.Output B.empty N.Failure)::old.log}) :
  Lemma (registration clock id next == None) =
  assert (cut_at id next.log == None)

private let install (e:C.setup) (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0})
  (id offered cap:nat) (pc:C.control) (name:TLS13.Types.hostname{Client.fresh id pc.log == Some name})
  (a:N.strategy) (fuel:nat) (u:T.state Ep.local) (r:Game.receipt)
  (db:TLS.Components.state) :
  Lemma (requires (let next = C.observed e.index u in let act = N.Drive id offered cap in
    r.reply == N.Output B.empty (if Some? r.offer then N.Running else N.Failure) /\
    next.log == (act,r.reply)::pc.log /\ next.offers == Ledger.remember act r.offer pc.offers /\
    offer_at id pc.offers == None /\ S.replayed e (profiles name) clock id pc.log a fuel (u,Stopped.Normal (r,db))))
    (ensures installed e profiles clock id a fuel (u,Stopped.Normal (r,db))) =
  let next = C.observed e.index u in
  match r.offer with | None -> failed clock id offered cap pc next name ()
  | Some v ->
    let c = {name;start=1 + L.length pc.log;pending=S.queued id pc.log} in
    startup clock id offered cap pc name r v;
    assert (registration clock id next == Some (c,image clock c v));
    assert (S.origin clock id pc.log r == Some (image clock c v));
    assert (D.supported (N.interact e.limits e.kernel a fuel u.world) (Turn.tracks (profiles name) id c.start (Some (image clock c v))))

let sampled (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (z:F.aligned e{let w = (fst (fst z)).world in Client.tracks e.kernel w /\ S.tracks w})
  (id offered cap:nat{Atlas.KeySchedule.ActiveAppCachedWalk.enabled e (F.control e z) (N.Drive id offered cap) /\
    Some? (Client.fresh id (F.control e z).base.log) /\ offer_at id (F.control e z).base.offers == None})
  (a:N.strategy) (fuel:nat) :
  Tot (raw:D.dist Ledger.pair{let st,db = fst z in let Some name = Client.fresh id st.world.public_log in
    D.map fst raw == T.step e.limits e.kernel st (N.Drive id offered cap) /\
    S.marginal e f.policy f.p256 (f.profiles name).cfg st.world.rng db raw /\
    D.supported raw (installed e f.profiles clock id a fuel)}) =
  let st,db = fst z in let pc = C.observed e.index st in let act = N.Drive id offered cap in
  let Some name = Client.fresh id pc.log in let p = f.profiles name in
  let raw = S.registered keys bs f clock tail () e z id offered cap a fuel in
  let rel = Ledger.related e.pr f.x e.index st act db in
  let old = S.replayed e p clock id pc.log a fuel in let ok = installed e f.profiles clock id a fuel in
  let actual (out:Ledger.pair) : Lemma (rel out /\ old out ==> ok out) =
    if rel out /\ old out then (
      let u,Stopped.Normal (r,after) = out in
      install e f.profiles clock id offered cap pc name a fuel u r after) in
  FStar.Classical.forall_intro actual;
  D.supported_conj raw rel old; D.supported_mono raw (fun out -> rel out /\ old out) ok; raw

module Primary = Atlas.KeySchedule.ActiveAppClientPrimaryDH
module X = Atlas.KeySchedule.X25519
module Encode = Atlas.KeySchedule.DH
module Cr = TLS13.Crypto.Spec
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Core = TLS.Core
module Combine = Atlas.KeySchedule.ActiveAppPeerCombine
module Store = Atlas.KeySchedule.ActiveSharedSchedule
module HS = Atlas.KeySchedule.ActiveAppPeerHandshake
module H = TLS.Handles
module Value = Atlas.KeySchedule.Encoding

let fits (x:W.local) (s:F.entry) =
  match x.progress,Primary.coordinates x with | W.Received _ raw _ _,Some (a,b) ->
    s.peer = a && s.own = Encode.encode b && s.transcript = raw
  | _ -> false

// Every recorded entry, including one masked by a later tombstone (the
// server finished, disconnected or failed), stays vouched by F.archived,
// so the client consults the whole archive rather than live lookups.
private let rec find (x:W.local) (rest:F.cache) :
  Tot (v:option (N.sid & F.entry){match v with | None -> True | Some (i,s) -> L.memP (i,Some s) rest /\ fits x s}) (decreases rest) =
  match rest with | [] -> None
  | (i,Some s)::tail -> if fits x s then Some (i,s) else find x tail
  | _::tail -> find x tail

let vouched_of (e:C.setup) (z:F.aligned e) (server:N.sid) (slot:F.entry) :
  Lemma (requires L.memP (server,Some slot) (snd z))
    (ensures F.vouched (Atlas.KeySchedule.ActiveTraceProjection.trace Ep.project (fst (fst z)).T.past) (snd (fst z)) slot) = ()

let locate (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (id:N.sid) (pc:F.state) =
  match registration clock id pc.base with | None -> None | Some (c,img) ->
    match Turn.replay (profiles c.name) id c.start (Some img) pc.base.log with | None -> None | Some v ->
      match Primary.coordinates v.cursor,offer_at id pc.base.offers with | Some (a,_),Some o ->
        if a = o.CS.start_client_key_share_public then find v.cursor pc.flights else None
      | _ -> None

private let rec member (id:N.sid) (xs:Ledger.offers) (v:CS.handshake_start{offer_at id xs == Some v}) :
  Lemma (ensures L.mem (id,v) xs) (decreases xs) =
  match xs with | [] -> false_elim () | (i,_)::tl -> if Some? (offer_at id tl) then member id tl v

let matched (e:C.setup{X.realizes e.dh}) (profiles:TLS13.Types.hostname -> P.profile)
  (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (clock:SZ.t{SZ.v clock > 0})
  (z:O.state e{tracks e profiles clock z}) (id server:N.sid) (slot:F.entry{locate profiles clock id (F.control e z) == Some (server,slot)}) :
  Lemma (let st,db = fst z in match st.world.at id with | None -> False | Some c ->
    Derive.selected c.local /\ (match Derive.shared flight e.dh c.local with
    | None -> None? (Some?.v c.local.conn.cs_model.model_handshake.hs_start).start_client_key_share_private
    | Some key -> let a = Encode.encode slot.peer in let h = H.dh_handle a slot.own in
      let after = Combine.installed db a slot.own (Value.encode key) in
      C.step e (Core.Combine a slot.own) db == D.Return (Stopped.Normal (h,after)) /\
      Store.valid e.pr after /\ TLS.StateExtension.extends db after /\ F.resident slot key true after /\
      Store.key after h == Some (HS.stored (Value.encode key) true))) =
  let pc = F.control e z in let st,db = fst z in
  let Some (cut,img) = registration clock id pc.base in let p = profiles cut.name in
  let Some v = Turn.replay p id cut.start (Some img) pc.base.log in
  let Some (a,b) = Primary.coordinates v.cursor in let Some o = offer_at id pc.base.offers in
  member id pc.base.offers o;
  assert (Turn.agrees p (Some v) (st.world.at id));
  let Some c = st.world.at id in
  assert (L.memP (server,Some slot) (snd z) /\ fits v.cursor slot);
  vouched_of e z server slot;
  Primary.matched p v.cursor c.local flight e.dh slot st.past id o e.pr e.parse db

// The same lookup from a recorded ServerHello cursor, at any later state.
let search (x:W.local) (xs:F.cache) :
  v:option (N.sid & F.entry){match v with | None -> True | Some (i,s) -> L.memP (i,Some s) xs /\ fits x s} =
  find x xs

// A cache hit for a recorded cursor x fixes the client's DH value at every
// state aligned with x, and the hit's cached server handshake traffic secret
// is the one derived from it.
let anchored_match (e:C.setup{X.realizes e.dh}) (p:P.profile)
  (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (z:O.state e) (id:N.sid) (x:W.local)
  (c0:Atlas.KeySchedule.ActiveBufferedEndpoint.local{P.aligned p x c0}) (server:N.sid) (slot:F.entry)
  (o:CS.handshake_start) :
  Lemma (requires (let pc = F.control e z in search x pc.flights == Some (server,slot) /\
      offer_at id pc.base.offers == Some o /\
      (match Primary.coordinates x with | Some (a,_) -> a == o.CS.start_client_key_share_public | None -> False)))
    (ensures Derive.selected c0 /\ (match Derive.shared flight e.dh c0 with
      | None -> None? (Some?.v c0.conn.cs_model.model_handshake.hs_start).start_client_key_share_private
      | Some key -> Atlas.KeySchedule.Encoding.decode slot.F.server.TLS.Store.value ==
          Atlas.KeySchedule.ActiveAppClientReadKey.secret slot key)) =
  let pc = F.control e z in let st,db = fst z in
  member id pc.base.offers o;
  assert (L.memP (server,Some slot) (snd z) /\ fits x slot);
  vouched_of e z server slot;
  Primary.matched p x c0 flight e.dh slot st.past id o e.pr e.parse db;
  match Derive.shared flight e.dh c0 with | None -> () | Some key ->
    let a = Encode.encode slot.peer in
    Atlas.KeySchedule.ActiveAppClientReadKey.cached slot key true (Combine.installed db a slot.own (Value.encode key))
