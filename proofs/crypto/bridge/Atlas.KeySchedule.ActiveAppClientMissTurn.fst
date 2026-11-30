module Atlas.KeySchedule.ActiveAppClientMissTurn

// Controller-side dispatch for a registered X25519 client's protected read
// when the controller cannot take the handshake secrets from the flight cache,
// e.g. because the ServerHello carries an attacker-chosen share (a cache
// miss). The controller asks Core: it combines the client's resident
// exponent with the peer share, derives the no-PSK handshake schedule
// (ActiveAppMissCombine) and reads the two handshake traffic secrets, which
// are never sealed. It then replays the read with
// ActiveAppClientReadTurn.reply_keys on those secrets.
//
// The turn costs 0 when Core's DH value is the client's native shared
// secret and the simulator covers the read. Otherwise the turn is run apart
// and charged in full by `risk`. No cache hit is assumed and no attacker
// input is excluded.

open FStar.Real
module Keyed = Atlas.KeySchedule.ActiveAppClientKeyed
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module KT = Atlas.KeySchedule.ActiveAppClientKeyTurn
module RT = Atlas.KeySchedule.ActiveAppClientReadTurn
module Primary = Atlas.KeySchedule.ActiveAppClientPrimaryDH
module RS = Atlas.KeySchedule.ActiveAppReadSim
module RK = Atlas.KeySchedule.ActiveAppClientReadKey
module J = Atlas.KeySchedule.ActivePairJointState
module V = Atlas.KeySchedule.ActivePairReaderState
module W = Atlas.KeySchedule.ActivePairOfferWait
module P = Atlas.KeySchedule.ActivePairOfferCoupling
module Steps = Atlas.KeySchedule.ActivePairOfferSteps
module HS = Atlas.KeySchedule.ActiveClientHelloStable
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module CP = Atlas.KeySchedule.ActiveClientOfferProjection
module Cert = Atlas.KeySchedule.ClientCertificate
module C = Atlas.KeySchedule.ActiveAppController
module O = Atlas.KeySchedule.ActiveAppOriginWalk
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module F = Atlas.KeySchedule.ActiveAppFlightCache
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Q = Atlas.KeySchedule.ActiveAppQuiet
module X = Atlas.KeySchedule.Encoding
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module TK = TLS13.Keys
module Lem = TLS13.ConnectionState.Lemmas
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module B = TLS13.Bytes
module SZ = FStar.SizeT
module D = SSProve.Distribution
module Oracle = SSProve.Oracle
module E = SSProve.Stopped
module NJ = Atlas.KeySchedule.ActiveAppNominationJoint
module Names = Atlas.KeySchedule.ActiveAppClientNames
module Replay = Atlas.KeySchedule.ActiveAppClientReplay
module Cut = Atlas.KeySchedule.ActiveCut
module L = FStar.List.Tot
module DB = TLS.Components
module Core = TLS.Core
module Plan = Atlas.KeySchedule.Plan
module NP = Atlas.KeySchedule.NoPSKExecution
module M = Atlas.KeySchedule.Derivations
module Ad = Atlas.KeySchedule.Adaptive
module AE = Atlas.KeySchedule.AdaptiveExecution
module PF = Atlas.KeySchedule.ActiveAppPeerFlight
module MC = Atlas.KeySchedule.ActiveAppMissCombine
module Route = Atlas.KeySchedule.ActivePairPrivateGenerate
module DH = Atlas.KeySchedule.DH
module S = Atlas.KeySchedule.ActiveSharedSchedule
module Ext = TLS.StateExtension
module Back = Atlas.KeySchedule.ActiveAppBackedController
module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module OX = Atlas.KeySchedule.ActiveAppOfferExponents
module Grown = Atlas.KeySchedule.ActiveAppGrownExponents
module Cmd = Atlas.KeySchedule.ActiveAppDispatchNormal
module Hoare = SSProve.Hoare
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module Unread = Atlas.KeySchedule.ActiveAppUnread
module CU = Atlas.KeySchedule.ActiveAppControllerUnread
module QB = SSProve.QueryBound
module Budget = Atlas.KeySchedule.ActiveAppControllerBudget
module H = TLS.Handles
module Led = Atlas.KeySchedule.ActiveAppStartupLedger
module PH = Atlas.KeySchedule.ActiveAppPeerHistory
module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module FP = Atlas.KeySchedule.ActiveAppFlightPlan
module Share = Atlas.KeySchedule.ActiveAppShareOrigin

// A registered client's X25519 read that the controller serves through Core:
// the session's start name, stage, cursor, own share and peer share.
let miss (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (id:N.sid) (s:F.state) : option (TLS13.Types.hostname & Keyed.stage & W.local & Cr.x25519_public & Cr.x25519_public) =
  match Reg.registration clock id s.base with | None -> None | Some (c,img) ->
    let p = f.End.profiles c.Reg.name in
    match Keyed.replay p id c.Reg.start (Some (Keyed.Offering img)) s.base.log with
    | Some (Keyed.Reading x raw rd q0 trail) ->
      (match RT.p256_of f.End.hello x,Primary.coordinates x,Reg.offer_at id s.base.offers with
       | None,Some (own,peer),Some o ->
         if own = o.CS.start_client_key_share_public && B.length (RT.hello_of x) <= Bound.limit
         then Some (c.Reg.name,Keyed.Reading x raw rd q0 trail,x,own,peer) else None
       | _,_,_ -> None)
    | _ -> None

let hello_bytes (x:W.local) : TLS.Types.bytes = X.from_bytes (RT.hello_of x)

// The traffic secrets Core returns, as key functions for reply_keys.
let server_key (alg:Cr.aead_alg) (v:TLS.Secrets.secret) (_:W.local) : option (Cr.aead_alg & Cr.secret) =
  let k = X.decode v in if B.length k = 32 then Some (alg,(k <: Cr.secret)) else None

let client_key (v:TLS.Secrets.secret) (_:W.local) : option Cr.secret =
  let k = X.decode v in if B.length k = 32 then Some (k <: Cr.secret) else None

let keyed_reply (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (d:N.directory)
  (name:TLS13.Types.hostname) (id offered cap:nat) (x:W.local) (sv cv:TLS.Secrets.secret) (st:Keyed.stage) =
  RT.reply_keys rt f d name id offered cap (server_key (RT.alg_of x) sv) (client_key cv) st

let finish (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (d:N.directory)
  (name:TLS13.Types.hostname) (id offered cap:nat) (x:W.local) (j:nat) (s:F.state) (st:Keyed.stage)
  (c sv:Ad.answer) : PF.code F.state =
  match keyed_reply rt f d name id offered cap x (fst sv).TLS.Store.value (fst c).TLS.Store.value st with
  | Some (out,status,ev) -> Oracle.Ret (Turn.observed_event j s id offered cap (N.Output out status) ev)
  | None -> Oracle.Ret s

let command (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (parse:TLS.Check.transcript) (d:N.directory) (id offered cap j:nat) (s:F.state) : option (PF.code F.state) =
  match miss f clock id s with | None -> None | Some (name,st,x,own,peer) ->
    let t = hello_bytes x in
    if Route.matches parse (DH.encode peer) (DH.encode own) t then
      Some (PF.program (DH.encode peer) (DH.encode own) (NP.make_nodes (DH.encode peer) (DH.encode own) t t)
        (finish rt f d name id offered cap x j s st))
    else None

let select (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (parse:TLS.Check.transcript) (d:N.directory) (j:nat) (s:F.state) (a:N.action) =
  match a with | N.Drive id offered cap -> command rt f clock parse d id offered cap j s | _ -> None

let dispatch (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (e:C.setup)
  (rest:CW.drive e) : CW.drive e =
  fun s a -> match select rt f clock e.parse e.kernel.N.credentials e.index s a with | Some cmd -> cmd | None -> rest s a

// The charged event: Core's DH value for the pair is not the client's
// native shared secret, or the simulator does not cover the read under the
// derived secrets. This compares Core's resident exponent with the native
// scalar, so it also covers a Core exponent other than the client's own.
let covered (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (e:C.setup) (z:O.state e) (a:N.action) : bool =
  let s = F.control e z in let db = snd (fst z) in
  match a with
  | N.Drive id offered cap ->
    (match miss f clock id s with | None -> true | Some (name,st,x,own,peer) ->
      match (fst (fst z)).world.N.at id,db.DB.exponents (DH.encode own) with
      | Some cell,Some ex ->
        (let ep : Ep.local = cell.N.local in
         match ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret with
         | Some sh -> B.length (sh <: B.bytes) = 32 && (
             let v = MC.value e.dh db (DH.encode own) (DH.encode peer) ex in
             let t = hello_bytes x in let m = M.no_psk e.pr v t t in
             v = X.encode (sh <: B.bytes) &&
               Some? (keyed_reply rt f e.kernel.N.credentials name id offered cap x m.M.server_handshake m.M.client_handshake st))
         | None -> false)
      | _,_ -> false)
  | _ -> true

let risk (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (e:C.setup) (z:O.state e) (a:N.action) : real =
  if covered rt f clock e z a then 0.0R else 1.0R

private let rec offer_mem (id:N.sid) (xs:Led.offers) :
  Lemma (ensures (match Reg.offer_at id xs with | Some v -> L.mem (id,v) xs | None -> True)) (decreases xs) =
  match xs with | [] -> () | _::rest -> offer_mem id rest

private let singleton (#s:Type0) (d:D.dist s{D.Return? d}) : x:s{d == D.Return x} =
  let D.Return x = d in x

private let take_length (bs:B.bytes) (n:nat{n <= B.length bs}) : Lemma (B.length (B.take n bs) == n) = ()

private let simulated_of (p:P.profile) (s:Keyed.stage) (c:N.cell Ep.local) (t:RS.tools) :
  Lemma (requires Keyed.agrees p (Some s) (Some c) /\ Keyed.Reading? s)
    (ensures (let Keyed.Reading x raw rd q0 trail = s in
      Keyed.anchored p x c.local /\ Keyed.reading p.P.cfg raw c.local /\ CP.domain N.Client c.local /\
      c.side == N.Client /\ exists (g:J.reading). g.profile == p /\
      Keyed.schedule_of c.local == Some (g.alg,g.ks) /\
      (match Keyed.sim t p g.alg g.ks rd q0 trail with | None -> True | Some (r,qq) -> RS.held g r c.local /\ c.pending == qq) /\
      Keyed.followed g (Keyed.after t p g.alg g.ks rd q0 trail) c)) = ()

private let rec fresh_named (id:N.sid) (h:N.history) :
  Lemma (ensures (match Replay.fresh id h with | Some name -> Names.named id h == Some name | None -> True)) (decreases h) =
  match h with | [] -> () | _::prior -> fresh_named id prior

private let rec cut_named (id:N.sid) (h:N.history) :
  Lemma (ensures (match Reg.cut_at id h with | Some c -> Names.named id h == Some c.Reg.name | None -> True)) (decreases h) =
  match h with | [] -> () | _::prior -> cut_named id prior; fresh_named id prior

private let started (p:P.profile) (x:W.local) (ep:Ep.local) :
  Lemma (requires Keyed.anchored p x ep) (ensures Some? ep.conn.cs_model.model_handshake.hs_start) =
  eliminate exists (c0:Ep.local). P.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.conn.cs_model ep.conn.cs_model
  with ()

// The client's recorded ServerHello transcript and negotiated AEAD are the
// cursor's.
private let hello_at (p:P.profile) (x:W.local) (ep:Ep.local) :
  Lemma (requires Keyed.anchored p x ep /\ W.Received? x.W.progress /\
      Some? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.conn /\
      ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint)
    (ensures (let h = ep.conn.cs_model.model_handshake in
      Corr.transcript_checkpoint_bytes Id.TH_SH h == Some (RT.hello_of x) /\
      CS.negotiated_aead_alg h == RT.alg_of x)) =
  let W.Received sh raw _ off = x.W.progress in
  eliminate exists (c0:Ep.local). P.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.conn.cs_model ep.conn.cs_model
  with (
    let h0 = c0.conn.cs_model.model_handshake in let h = ep.conn.cs_model.model_handshake in
    assert (Steps.current x.W.progress == Some off);
    assert (Steps.aligned p.P.cfg (SZ.v p.P.network) x c0);
    assert (Some? h0.hs_start);
    assert (h0.hs_server_hello == Some sh);
    assert (Corr.transcript_checkpoint_bytes Id.TH_SH h0 == Some raw);
    assert (h.hs_server_hello == Some sh /\ h.hs_start == h0.hs_start /\ Some? h0.hs_client_hello);
    assert (CS.negotiated_aead_alg h == RT.alg_of x);
    Lem.lemma_consistent_shared_secret_stable_client_x25519_projection ep.conn;
    RK.checkpoint c0.conn.cs_model ep.conn.cs_model)

// On the client's native shared secret, Core's derived handshake secrets
// are the client's own server key and client handshake secret.
private let scheduled (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees Bound.limit pr})
  (p:P.profile) (x:W.local) (ep:Ep.local) (sh:Cr.kex_shared_secret_any) :
  Lemma (requires Keyed.anchored p x ep /\ W.Received? x.W.progress /\ B.length sh == 32 /\
      ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret == Some sh /\
      B.length (RT.hello_of x) <= Bound.limit /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.conn /\
      ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint)
    (ensures (let m = M.no_psk pr (X.encode (sh <: B.bytes)) (hello_bytes x) (hello_bytes x) in
      (match server_key (RT.alg_of x) m.M.server_handshake x with
       | Some k -> Keyed.schedule_of ep == Some k | None -> True) /\
      (match client_key m.M.client_handshake x with
       | Some kc -> (forall (alg:Cr.aead_alg) (kc':Cr.secret).
         ep.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret alg kc') ==> kc == kc')
       | None -> True))) =
  let raw = RT.hello_of x in
  let key : Cr.secret = sh in
  hello_at p x ep;
  M.correspondence Bound.limit pr key raw raw;
  let base = TK.handshake_secret (TK.early_secret B.empty) key in
  X.decode_encode (TK.server_handshake_traffic_secret base (Cr.sha256 raw));
  X.decode_encode (TK.client_handshake_traffic_secret base (Cr.sha256 raw));
  let one (alg:Cr.aead_alg) (kc':Cr.secret) : Lemma
    (ep.conn.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic == Some (CS.traffic_key_material_for_secret alg kc') ==>
      kc' == TK.client_handshake_traffic_secret base (Cr.sha256 raw)) =
    introduce _ ==> _ with
      Atlas.KeySchedule.Reachable.client_handshake_material ep.conn sh raw (CS.traffic_key_material_for_secret alg kc') in
  FStar.Classical.forall_intro_2 one

// The Core state after the miss program: the turn's tick is appended to
// the trace and the Core state is the derived one.
private let journal (id:N.sid) (c:N.cell Ep.local{c.side == N.Client}) (input:B.bytes) (cap work:nat)
  (q:N.quantum Ep.local c.side (B.length input) cap) (past:list (Cut.tick Ep.local)) :
  Lemma (FP.journal_at (Cut.Ran id c input cap work q::past) == (id,None)::FP.journal_at past) =
  assert (FP.entry (Cut.Ran id c input cap work q) == None)

let advanced (e:C.setup) (z:O.state e) (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\
  (fst (fst z)).world.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Client /\
    Some? c.local.conn.cs_model.model_handshake.hs_start})
  (q:N.quantum Ep.local c.side (min offered (B.length c.pending)) cap{q.draws == []})
  (after:DB.state{S.valid e.pr after /\ Ext.extends (snd (fst z)) after /\ after.DB.exponents == (snd (fst z)).DB.exponents /\
    (Atlas.KeySchedule.ActiveSeedTable.rows e.dh (snd (fst z)) ==> Atlas.KeySchedule.ActiveSeedTable.rows e.dh after)}) :
  GTot (u:O.state e{let st,db = fst z in let act = N.Drive id offered cap in
    fst (fst u) == T.driven e.kernel st id c (min offered (B.length c.pending)) cap
      (min e.limits.per_drive st.world.work_left) act q /\
    snd (fst u) == after /\ snd u == snd z /\
    F.control e u == Turn.observed_event e.index (F.control e z) id offered cap (N.Output q.emitted q.outcome)
      (NJ.event_of (Cut.Ran id c (B.take (min offered (B.length c.pending)) c.pending) cap (min e.limits.per_drive (fst (fst z)).world.work_left) q))}) =
  let (st,db),xs = z in let w = st.world in let act = N.Drive id offered cap in
  let av = min offered (B.length c.pending) in let input = B.take av c.pending in let work = min e.limits.per_drive w.work_left in
  let next = T.driven e.kernel st id c av cap work act q in let head = Cut.Ran id c input cap work q in
  let past = Proj.trace Ep.project st.past in let t = Proj.tick Ep.project head in
  Q.drive_counters e.index e.limits e.kernel st (Q.replay e.limits w.public_log) id c offered cap q;
  assert (Led.offer_at head == None /\ Share.issued t == None);
  journal id c input cap work q st.past;
  FStar.List.Tot.Properties.append_l_nil w.rng;
  C.rooted db after;
  Led.grow st next head db after;
  assert (Led.preserves_slots e.dh db after);
  assert (Atlas.KeySchedule.ActiveSeedTable.kept db after /\ Atlas.KeySchedule.ActiveExponentPrefix.populated e.dh after);
  PH.offer_step e.dh past t db after;
  assert (C.valid e.limits e.pr e.dh next after /\ Proj.trace Ep.project next.past == t::past);
  Atlas.KeySchedule.ActiveSessionChain.drive_table w id c av cap work q;
  let each (i:N.sid) : Lemma (Ag.origin_at next after xs i) =
    match F.lookup i xs with | None -> () | Some v ->
      assert (Ag.origin_at st db xs i);
      let Some old = w.at i in assert (i <> id /\ next.world.at i == Some old);
      Ag.preserve e.pr past t old.local old.local v v.progress db after in
  FStar.Classical.forall_intro each;
  F.sound_advance e.pr past t xs db after; (next,after),xs

// The Core run of a selected miss command from a state where the client
// share has resident exponent ex.
private let combined_rows (f:Atlas.KeySchedule.X25519.functions) (db:DB.state) (yy xx ex:nat) (after:DB.state) :
  Lemma (requires Atlas.KeySchedule.ActiveSeedTable.rows f db /\ db.DB.exponents yy == Some ex /\
      after.DB.exponents == db.DB.exponents /\
      after.DB.stores TLS.Types.DH == (Atlas.KeySchedule.ActiveAppPeerCombine.installed db yy xx (DH.shared f ex xx)).DB.stores TLS.Types.DH)
    (ensures Atlas.KeySchedule.ActiveSeedTable.rows f after) =
  Atlas.KeySchedule.ActiveSeedTable.combine f db yy xx ex;
  Atlas.KeySchedule.ActiveSeedTable.frame f (Atlas.KeySchedule.ActiveAppPeerCombine.installed db yy xx (DH.shared f ex xx)) after

private let core_run (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n)
  (e:C.setup) (d:N.directory) (name:TLS13.Types.hostname) (id offered cap j:nat) (s:F.state) (st:Keyed.stage) (x:W.local)
  (own peer:Cr.x25519_public) (ex:nat)
  (db:DB.state{S.valid e.pr db /\ Atlas.KeySchedule.ActiveSharedDH.roots db /\ db.DB.exponents (DH.encode own) == Some ex /\
    Route.matches e.parse (DH.encode peer) (DH.encode own) (hello_bytes x)}) :
  GTot (after:DB.state{let t = hello_bytes x in
    let xx = DH.encode peer in let yy = DH.encode own in
    let m = M.no_psk e.pr (MC.value e.dh db yy xx ex) t t in
    let cmd = PF.program xx yy (NP.make_nodes xx yy t t) (finish rt f d name id offered cap x j s st) in
    S.valid e.pr after /\ Ext.extends db after /\ after.DB.exponents == db.DB.exponents /\
    (Atlas.KeySchedule.ActiveSeedTable.rows e.dh db ==> Atlas.KeySchedule.ActiveSeedTable.rows e.dh after) /\
    E.run cmd (C.step e) db ==
      D.Return (E.Normal ((match keyed_reply rt f d name id offered cap x m.M.server_handshake m.M.client_handshake st with
        | Some (out,status,ev) -> Turn.observed_event j s id offered cap (N.Output out status) ev
        | None -> s),after))}) =
  let t = hello_bytes x in let xx = DH.encode peer in let yy = DH.encode own in
  let r = NP.make_nodes xx yy t t in
  let k = finish rt f d name id offered cap x j s st in
  let out = MC.resident_at e.pr e.parse e.dh own peer ex t db in
  let after,client,server = out in
  let step = Plan.checked_handler e.pr e.parse (DH.completion e.dh) in
  assert (C.step e == step);
  let ca = AE.answer (Plan.address r.NP.client_handshake) client in
  let sa = AE.answer (Plan.address r.NP.server_handshake) server in
  eliminate forall (a:Type0) (kk:Ad.answer -> Ad.answer -> PF.code a).
    E.run (PF.program xx yy r kk) step db == E.run (kk ca sa) step after with F.state k;
  AE.answer_value (Plan.address r.NP.client_handshake) client;
  AE.answer_value (Plan.address r.NP.server_handshake) server;
  let m = M.no_psk e.pr (MC.value e.dh db yy xx ex) t t in
  (match keyed_reply rt f d name id offered cap x m.M.server_handshake m.M.client_handshake st with
   | Some (o,status,ev) ->
     assert (k ca sa == Oracle.Ret (Turn.observed_event j s id offered cap (N.Output o status) ev))
   | None -> assert (k ca sa == Oracle.Ret s));
  FStar.Classical.move_requires (combined_rows e.dh db yy xx ex) after;
  after

#push-options "--z3rlimit 160"
let reached (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit{Cert.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget})
  (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x})
  (rt:RS.tools)
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x /\ Atlas.KeySchedule.Primitives.agrees Bound.limit e.pr})
  (z:O.state e{RT.tracks e f.profiles clock z /\ Reg.tracks e f.profiles clock z /\ Names.tracks e.kernel (fst (fst z)).T.world})
  (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (cmd:PF.code F.state{command rt f clock e.parse e.kernel.N.credentials id offered cap e.index (F.control e z) == Some cmd /\
    covered rt f clock e z (N.Drive id offered cap)}) :
  GTot (u:O.state e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    E.run cmd (C.step e) (snd (fst z)) == D.Return (E.Normal (F.control e u,snd (fst u))) /\
    snd u == snd z /\ Reg.tracks e f.profiles clock u}) =
  let s = F.control e z in let st = fst (fst z) in let w = st.world in let db = snd (fst z) in
  let d = e.kernel.N.credentials in
  let Some (c,img) = Reg.registration clock id s.base in
  let p = f.profiles c.Reg.name in
  let Some (name,stg,x,own,peer) = miss f clock id s in
  let Keyed.Reading _ raw rd q0 trail = stg in
  assert (name == c.Reg.name /\ Keyed.replay p id c.Reg.start (Some (Keyed.Offering img)) s.base.log == Some stg);
  assert (Keyed.agrees p (Some stg) (w.at id));
  let Some cell = w.at id in
  let Some ex = db.DB.exponents (DH.encode own) in
  let Some sh = cell.local.conn.cs_model.model_handshake.hs_keys.ks_shared_secret in
  let t = hello_bytes x in
  let xx = DH.encode peer in let yy = DH.encode own in
  let v = MC.value e.dh db yy xx ex in
  assert (v == X.encode (sh <: B.bytes));
  let m = M.no_psk e.pr v t t in
  let Some (out,status,ev) = keyed_reply rt f d name id offered cap x m.M.server_handshake m.M.client_handshake stg in
  let after = core_run rt f e d name id offered cap e.index s stg x own peer ex db in
  let av = min offered (B.length cell.pending) in let input = B.take av cell.pending in
  let work = min e.limits.per_drive w.work_left in
  take_length cell.pending av;
  cut_named id s.base.log;
  Names.driven e.limits e.kernel w id cell;
  assert (cell.intended == Names.point_of d name);
  simulated_of p stg cell rt;
  scheduled e.pr p x cell.local sh;
  let ko = server_key (RT.alg_of x) m.M.server_handshake in
  let kco = client_key m.M.client_handshake in
  assert (RT.reply_keys rt f d name id offered cap ko kco stg == Some (out,status,ev));
  RT.read_drive_keys keys bs f clock tail () rt e d name id x raw rd q0 trail cell offered cap work w.rng out status ev ko kco;
  let q : N.quantum Ep.local N.Client av cap = singleton (e.kernel.drive cell.side cell.local w.rng input cap work) in
  assert (q.outcome == status /\ q.emitted == out /\ q.draws == [] /\
    NJ.event_of (Cut.Ran id cell input cap work q) == ev);
  started p x cell.local;
  T.driven_step e.limits e.kernel st id offered cap cell;
  Atlas.KeySchedule.ActiveSessionChain.drive_table w id cell av cap work q;
  let u = advanced e z id offered cap cell q after in
  assert (T.step e.limits e.kernel st (N.Drive id offered cap) == D.Return (fst (fst u)));
  let profile (nm:TLS13.Types.hostname) : Lemma (P.dispatch (f.profiles nm) e.kernel) =
    End.dispatch keys bs f clock tail () nm in
  FStar.Classical.forall_intro profile;
  Reg.frame e f.profiles clock z id offered cap u out status; u
#pop-options

private let exact (e:C.setup) (go:CW.drive e) (z u:O.state e)
  (a:N.action{CW.enabled e (F.control e z) a}) :
  Lemma (requires T.step e.limits e.kernel (fst (fst z)) a == D.Return (fst (fst u)) /\
    E.run (go (F.control e z) a) (C.step e) (snd (fst z)) == D.Return (E.Normal (F.control e u,snd (fst u))))
    (ensures G.coupled e go z a 0.0R (D.Return (Inl u))) = ()

let selected (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit{Cert.wire_bound <= f.leaf_bound /\ Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.names /\ None? f.read_budget})
  (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x})
  (rt:RS.tools) (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x /\ Atlas.KeySchedule.Primitives.agrees Bound.limit e.pr})
  (rest:CW.drive e)
  (z:O.state e{RT.tracks e f.profiles clock z /\ Reg.tracks e f.profiles clock z /\ Names.tracks e.kernel (fst (fst z)).T.world})
  (a:N.action{CW.enabled e (F.control e z) a /\ Some? (select rt f clock e.parse e.kernel.N.credentials e.index (F.control e z) a) /\
    covered rt f clock e z a}) :
  Tot (d:D.dist (O.branch e){G.coupled e (dispatch rt f clock e rest) z a 0.0R d}) =
  let s = F.control e z in let N.Drive id offered cap = a in let db = snd (fst z) in
  Q.decide e.limits e.kernel (fst (fst z)).world (Q.replay e.limits s.base.log) a;
  let Some cmd = select rt f clock e.parse e.kernel.N.credentials e.index s a in
  assert (dispatch rt f clock e rest s a == cmd);
  let native = T.step e.limits e.kernel (fst (fst z)) a in
  let core = E.run cmd (C.step e) db in
  let evidence () : Lemma (exists (u:O.state e). native == D.Return (fst (fst u)) /\
    core == D.Return (E.Normal (F.control e u,snd (fst u))) /\ snd u == snd z) =
    let witness = reached keys bs f clock tail () rt e z id offered cap cmd in
    introduce exists (u:O.state e). native == D.Return (fst (fst u)) /\
      core == D.Return (E.Normal (F.control e u,snd (fst u))) /\ snd u == snd z with witness and () in
  evidence ();
  let next = singleton native in
  let E.Normal (_,after) = singleton core in
  let u:O.state e = ((next,after),snd z) in
  exact e (dispatch rt f clock e rest) z u a;
  let d:D.dist (O.branch e) = D.Return (Inl u) in d

private let observed_backed (j:nat) (s:F.state) (id offered cap:nat) (r:N.reply) (ev:NJ.event) (db:DB.state) :
  Lemma (requires Fin.backed s db) (ensures Fin.backed (Turn.observed_event j s id offered cap r ev) db) =
  let s' = Turn.observed_event j s id offered cap r ev in
  assert (s'.F.flights == s.F.flights /\ s'.F.base.C.offers == s.F.base.C.offers)

// A selected command runs normally from every state of the backed
// invariant: the client share's exponent is resident (OfferExponents.keyed).
#push-options "--z3rlimit 80"
let command_normal (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (s:F.state) (a:N.action)
  (db:DB.state{Back.inv e s db}) :
  Lemma (requires Some? (select rt f clock e.parse e.kernel.N.credentials e.index s a))
    (ensures Back.normal e (Some?.v (select rt f clock e.parse e.kernel.N.credentials e.index s a)) db) =
  let N.Drive id offered cap = a in
  let Some cmd = select rt f clock e.parse e.kernel.N.credentials e.index s a in
  let Some (name,st,x,own,peer) = miss f clock id s in
  let Some o = Reg.offer_at id s.base.offers in
  offer_mem id s.base.offers;
  assert (Fin.backed s db);
  assert (OX.keyed s.base.offers db);
  let Some ex = db.DB.exponents (DH.encode own) in
  let after = core_run rt f e e.kernel.N.credentials name id offered cap e.index s st x own peer ex db in
  Cmd.live e cmd db;
  assert (Grown.grown db after);
  Fin.backed_frame s db after;
  let t = hello_bytes x in
  let m = M.no_psk e.pr (MC.value e.dh db (DH.encode own) (DH.encode peer) ex) t t in
  let next = (match keyed_reply rt f e.kernel.N.credentials name id offered cap x m.M.server_handshake m.M.client_handshake st with
    | Some (out,status,ev) -> Turn.observed_event e.index s id offered cap (N.Output out status) ev
    | None -> s) in
  (match keyed_reply rt f e.kernel.N.credentials name id offered cap x m.M.server_handshake m.M.client_handshake st with
   | Some (out,status,ev) -> observed_backed e.index s id offered cap (N.Output out status) ev after
   | None -> ());
  assert (Fin.backed next after);
  assert (E.run cmd (C.step e) db == D.Return (E.Normal (next,after)));
  assert (CW.normal e cmd db);
  assert (D.supported (E.run cmd (C.step e) db) (SSProve.Hoare.outcome Fin.backed))
#pop-options

let normal (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (rest:CW.drive e) (norm:Back.normalized e rest) :
  Back.normalized e (dispatch rt f clock e rest) =
  fun s a db -> match select rt f clock e.parse e.kernel.N.credentials e.index s a with
    | Some _ -> command_normal rt f clock e s a db
    | None -> norm s a db

// The miss program reads only the handshake traffic secrets.
private let handshake_names (x y:nat) (t:TLS.Types.bytes) :
  Lemma (let r = NP.make_nodes x y t t in
    Test.allowed (Core.GetOutput (Plan.address r.NP.client_handshake)) == true /\
    Test.allowed (Core.GetOutput (Plan.address r.NP.server_handshake)) == true) =
  assert_norm (H.name_of (Plan.address (NP.make_nodes x y t t).NP.client_handshake) == TLS.Types.CHT);
  assert_norm (H.name_of (Plan.address (NP.make_nodes x y t t).NP.server_handshake) == TLS.Types.SHT)

private let program_unread (x y:nat) (t:TLS.Types.bytes) (k:Ad.answer -> Ad.answer -> PF.code F.state) :
  Lemma (requires forall c sv. Test.unread (k c sv))
    (ensures Test.unread (PF.program x y (NP.make_nodes x y t t) k)) =
  let r = NP.make_nodes x y t t in
  handshake_names x y t;
  let one (c:Ad.answer) : Lemma (Test.unread (PF.second r k c)) =
    Unread.call (Core.GetOutput (Plan.address r.NP.server_handshake)) (k c) in
  FStar.Classical.forall_intro one;
  Unread.call (Core.GetOutput (Plan.address r.NP.client_handshake)) (PF.second r k);
  let each (u:unit) : Lemma (Test.unread (PF.reads r k u)) = () in
  FStar.Classical.forall_intro each;
  Unread.plan (Ad.handshake_commands r);
  let mid (hd:H.handle) : Lemma (Test.unread (PF.derived r k hd)) =
    Unread.bind (Plan.program (Ad.handshake_commands r)) (PF.reads r k) in
  FStar.Classical.forall_intro mid;
  Unread.call (Core.Combine y x) (PF.derived r k)

let unread (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (go:CW.drive e) (u:CU.unread_drive e go) :
  CU.unread_drive e (dispatch rt f clock e go) =
  fun s a -> match select rt f clock e.parse e.kernel.N.credentials e.index s a with
    | Some _ ->
      let N.Drive id offered cap = a in
      let Some (name,st,x,own,peer) = miss f clock id s in
      let k = finish rt f e.kernel.N.credentials name id offered cap x e.index s st in
      let ret (c sv:Ad.answer) : Lemma (Test.unread (k c sv)) =
        match keyed_reply rt f e.kernel.N.credentials name id offered cap x (fst sv).TLS.Store.value (fst c).TLS.Store.value st with
        | Some _ | None -> () in
      FStar.Classical.forall_intro_2 ret;
      program_unread (DH.encode peer) (DH.encode own) (hello_bytes x) k
    | None -> u s a

// ... and issues ten Core queries.
private let program_budget (x y:nat) (t:TLS.Types.bytes) (k:Ad.answer -> Ad.answer -> PF.code F.state) :
  Lemma (requires forall c sv. QB.bounded (k c sv) 0)
    (ensures QB.bounded (PF.program x y (NP.make_nodes x y t t) k) 10) =
  let r = NP.make_nodes x y t t in
  let one (c:Ad.answer) : Lemma (QB.bounded (PF.second r k c) 1) =
    QB.call (Core.GetOutput (Plan.address r.NP.server_handshake)) (k c) 0 in
  FStar.Classical.forall_intro one;
  QB.call (Core.GetOutput (Plan.address r.NP.client_handshake)) (PF.second r k) 1;
  Plan.bounded (Ad.handshake_commands r);
  assert_norm (FStar.List.Tot.length (Ad.handshake_commands r) == 7);
  QB.bind (Plan.program (Ad.handshake_commands r)) (PF.reads r k) 7 2;
  QB.call (Core.Combine y x) (PF.derived r k) 9

let bounded (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (go:CW.drive e) (calls:nat{calls >= 10}) (u:Budget.bounded e go calls) :
  Budget.bounded e (dispatch rt f clock e go) calls =
  fun s a -> match select rt f clock e.parse e.kernel.N.credentials e.index s a with
    | Some cmd ->
      let N.Drive id offered cap = a in
      let Some (name,st,x,own,peer) = miss f clock id s in
      let k = finish rt f e.kernel.N.credentials name id offered cap x e.index s st in
      let ret (c sv:Ad.answer) : Lemma (QB.bounded (k c sv) 0) =
        match keyed_reply rt f e.kernel.N.credentials name id offered cap x (fst sv).TLS.Store.value (fst c).TLS.Store.value st with
        | Some _ | None -> () in
      FStar.Classical.forall_intro_2 ret;
      program_budget (DH.encode peer) (DH.encode own) (hello_bytes x) k;
      QB.monotone cmd 10 calls
    | None -> u s a

let served (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (rest:CW.drive e) (s:F.state) (a:N.action{CW.enabled e s a}) :
  Lemma (match select rt f clock e.parse e.kernel.N.credentials e.index s a with
    | Some cmd -> dispatch rt f clock e rest s a == cmd
    | None -> dispatch rt f clock e rest s a == rest s a) = ()
