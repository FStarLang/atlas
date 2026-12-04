module Atlas.KeySchedule.ActiveAppPeerFlight

module H = TLS.Handles
module DB = TLS.Components
module Core = TLS.Core
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module P = Atlas.KeySchedule.Plan
module N = Atlas.KeySchedule.NoPSKExecution
module A = Atlas.KeySchedule.Adaptive
module AE = Atlas.KeySchedule.AdaptiveExecution
module M = Atlas.KeySchedule.Derivations
module Enc = Atlas.KeySchedule.Encoding
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module Ex = Atlas.KeySchedule.DHExecution
module J = Atlas.KeySchedule.ActiveSharedRefresh
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module Root = Atlas.KeySchedule.ActiveSharedDH
module S = Atlas.KeySchedule.ActiveSharedSchedule
module Prior = Atlas.KeySchedule.ActiveSharedPreplay
module Combine = Atlas.KeySchedule.ActiveAppPeerCombine
module HS = Atlas.KeySchedule.ActiveAppPeerHandshake
module Ext = TLS.StateExtension
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Bind = Atlas.KeySchedule.ActiveAppPlanBind

type code (a:Type0) = O.code Core.request Core.response a

let second (#a:Type0) (r:N.nodes) (k:A.answer -> A.answer -> code a) (client:A.answer) : code a =
  O.Call (Core.GetOutput (P.address r.server_handshake)) (k client)

let reads (#a:Type0) (r:N.nodes) (k:A.answer -> A.answer -> code a) (_:unit) : code a =
  O.Call (Core.GetOutput (P.address r.client_handshake)) (second r k)

let derived (#a:Type0) (r:N.nodes) (k:A.answer -> A.answer -> code a) (_:H.handle) : code a =
  O.bind (P.program (A.handshake_commands r)) (reads r k)

let program (#a:Type0) (x y:nat) (r:N.nodes) (k:A.answer -> A.answer -> code a) : code a =
  O.Call (Core.Combine y x) (derived r k)

private let rec singleton_bind (#a #b:Type0) (prog:code a) (k:a -> code b)
  (step:E.handler Core.request Core.response DB.state) (s u:DB.state) (v:a) :
  Lemma (requires E.run prog step s == D.Return (E.Normal (v,u)))
    (ensures E.run (O.bind prog k) step s == E.run (k v) step u) (decreases prog) =
  match prog with
  | O.Ret _ -> ()
  | O.Fail | O.Flip _ _ | O.Choose _ _ _ -> false_elim ()
  | O.Call q f -> match step q s with
    | D.Return (E.Normal (reply,t)) ->
      E.call_normal q f step s t reply;
      E.call_normal q (fun x -> O.bind (f x) k) step s t reply;
      singleton_bind (f reply) k step t u v
    | D.Abort | D.Weighted _ _ _ | D.Choice _ _ | D.Return E.Win -> false_elim ()

let continues (step:E.handler Core.request Core.response DB.state) (s u:DB.state) (x y:nat)
  (r:N.nodes) (client server:TLS.Store.stored) =
  forall (a:Type0) (k:A.answer -> A.answer -> code a) test. D.expect (E.run (program x y r k) step s) test ==
    D.expect (E.run (k (AE.answer (P.address r.client_handshake) client)
      (AE.answer (P.address r.server_handshake) server)) step u) test

let executes (step:E.handler Core.request Core.response DB.state) (s u:DB.state) (x y:nat)
  (r:N.nodes) (client server:TLS.Store.stored) =
  forall (a:Type0) (k:A.answer -> A.answer -> code a). E.run (program x y r k) step s ==
    E.run (k (AE.answer (P.address r.client_handshake) client)
      (AE.answer (P.address r.server_handshake) server)) step u

let readback (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
    (s u:DB.state) (x y:nat) (key:C.x25519_shared_secret) (hello:B.bytes) =
    let honest = Some? (s.exponents x) in
    let step = P.checked_handler p parse (DH.completion f) in
    let r = N.make_nodes x y (Enc.from_bytes hello) (Enc.from_bytes hello) in
    let m = M.atlas key hello hello in
    let client = HS.stored m.client_handshake honest in let server = HS.stored m.server_handshake honest in
    S.valid p u /\ Ext.extends s u /\ u.exponents == s.exponents /\
      u.stores TLS.Types.DH == (Combine.installed s y x (Enc.encode key)).stores TLS.Types.DH /\
      S.key u (H.dh_handle x y) == Some (HS.stored (Enc.encode key) honest) /\
      S.key u (P.address r.master) == Some (HS.stored m.master honest) /\
      S.key u (P.address r.client_handshake) == Some client /\
      S.key u (P.address r.server_handshake) == Some server /\
      continues step s u x y r client server /\ executes step s u x y r client server

private let read_suffix (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (s mid u:DB.state) (x y:nat) (r:N.nodes) (client server:TLS.Store.stored) :
  Lemma (requires P.checked_handler p parse dh (Core.Combine y x) s == D.Return (E.Normal (H.dh_handle x y,mid)) /\
    HS.run p parse dh mid (A.handshake_commands r) == D.Return (E.Normal ((),u)) /\
    S.key u (P.address r.client_handshake) == Some client /\ S.key u (P.address r.server_handshake) == Some server)
    (ensures executes (P.checked_handler p parse dh) s u x y r client server /\
      continues (P.checked_handler p parse dh) s u x y r client server) =
  let step = P.checked_handler p parse dh in let h = H.dh_handle x y in
  let prefix = P.program (A.handshake_commands r) in
  introduce forall (a:Type0) (k:A.answer -> A.answer -> code a).
    E.run (program x y r k) step s ==
    E.run (k (AE.answer (P.address r.client_handshake) client)
      (AE.answer (P.address r.server_handshake) server)) step u with (
    E.call_normal (Core.Combine y x) (derived r k) step s mid h;
    assert (E.run (program x y r k) step s == E.run (O.bind prefix (reads r k)) step mid);
    singleton_bind prefix (reads r k) step mid u ();
    let c = P.address r.client_handshake in let t = P.address r.server_handshake in
    AE.get p parse dh u c client; AE.get p parse dh u t server;
    E.call_normal #Core.request #a #DB.state #Core.response (Core.GetOutput c) (second r k) step u u (AE.answer c client);
    E.call_normal #Core.request #a #DB.state #Core.response (Core.GetOutput t) (k (AE.answer c client)) step u u (AE.answer t server))

// For the checked marginal, use the actual resident value and honesty bit.
// Neither a cache hit nor rejection by native X25519 is a Core abort here.
let resident (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (own:C.x25519_private) (peer:C.x25519_public) (hello:TLS.Types.bytes{N.compatible parse (DH.encode peer)
    (DH.encode (f.public own)) hello hello})
  (s:DB.state{S.valid p s /\ Root.roots s /\ s.exponents (DH.encode (f.public own)) == Some (DH.encode own)}) :
  GTot (out:(DB.state & TLS.Store.stored & TLS.Store.stored){let u,client,server = out in
    let x = DH.encode peer in let y = DH.encode (f.public own) in let r = N.make_nodes x y hello hello in
    S.valid p u /\ Ext.extends s u /\ s.exponents == u.exponents /\
    Some? (S.key u (P.address r.master)) /\
    executes (P.checked_handler p parse (DH.completion f)) s u x y r client server}) =
  let x = DH.encode peer in let y = DH.encode (f.public own) in let r = N.make_nodes x y hello hello in
  let dh = DH.completion f in let h = H.dh_handle x y in
  Combine.completed p parse f own peer s; H.dh_symmetric x y;
  let mid = Combine.installed s y x (DH.shared f (DH.encode own) x) in
  Ext.lookup s mid (H.name_of H.ZeroSalt) H.ZeroSalt (HS.stored [false] false);
  let zero = HS.stored (TLS.Secrets.zeros 256) false in
  Ext.lookup s mid (H.name_of (H.NoPSK TLS.Types.SHA256)) (H.NoPSK TLS.Types.SHA256) zero;
  Ext.lookup s mid (H.name_of (H.ZeroIKM TLS.Types.SHA256)) (H.ZeroIKM TLS.Types.SHA256) zero;
  let Some row = S.key mid h in
  let u = HS.handshake p parse dh x y hello row.value row.honest r mid in
  let m = M.no_psk p row.value hello hello in
  let client = HS.stored m.client_handshake row.honest in let server = HS.stored m.server_handshake row.honest in
  Ext.transitive s mid u; read_suffix p parse dh s mid u x y r client server;
  u,client,server

let issued (limit:nat) (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript) (f:X.functions) (db:DB.state{S.valid p db /\ Root.roots db})
  (material:B.bytes_of_len 128{not (J.hit f db (Some material))}) (peer:C.x25519_public)
  (key:C.x25519_shared_secret{f.shared (Flight.exponent material) peer == Some key})
  (hello:B.bytes{B.length hello <= limit /\ N.compatible parse (DH.encode peer)
    (DH.encode (f.public (Flight.exponent material))) (Enc.from_bytes hello) (Enc.from_bytes hello)})
  : GTot (u:DB.state{let seed = Flight.exponent material in readback p parse f (Ex.written f seed db) u
    (DH.encode peer) (DH.encode (f.public seed)) key hello}) =
  let seed = Flight.exponent material in let x = DH.encode peer in let y = DH.encode (f.public seed) in
  let s = Ex.written f seed db in let dh = DH.completion f in let step = P.checked_handler p parse dh in
  let honest = Some? (s.exponents x) in let h = H.dh_handle x y in
  TLS.CoreProvenance.same_stores p 0 db s;
  Prior.fresh (E.Normal (y,s)) x; H.dh_symmetric x y;
  Combine.accepted p parse f seed peer key s;
  let mid = Combine.installed s y x (Enc.encode key) in
  Ext.lookup s mid (H.name_of H.ZeroSalt) H.ZeroSalt (HS.stored [false] false);
  let zero = HS.stored (TLS.Secrets.zeros 256) false in
  Ext.lookup s mid (H.name_of (H.NoPSK TLS.Types.SHA256)) (H.NoPSK TLS.Types.SHA256) zero;
  Ext.lookup s mid (H.name_of (H.ZeroIKM TLS.Types.SHA256)) (H.ZeroIKM TLS.Types.SHA256) zero;
  let hello' = Enc.from_bytes hello in let r = N.make_nodes x y hello' hello' in
  let u = HS.handshake p parse dh x y hello' (Enc.encode key) honest r mid in
  M.correspondence limit p key hello hello;
  let m = M.atlas key hello hello in let client = HS.stored m.client_handshake honest in
  let server = HS.stored m.server_handshake honest in
  Ext.transitive s mid u;
  Ext.lookup mid u (H.name_of h) h (HS.stored (Enc.encode key) honest);
  assert (S.key u (H.dh_handle x y) == Some (HS.stored (Enc.encode key) honest));
  assert (u.exponents == s.exponents);
  read_suffix p parse dh s mid u x y r client server;
  u

module Hello = Atlas.KeySchedule.ActivePairHello
module Mixed = Atlas.KeySchedule.ActiveMixedRefresh
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module SH = Atlas.KeySchedule.ActiveServerHelloWrite

#push-options "--z3rlimit 60"
let native_issuance (src:Auth.source) (fuel:pos) (ep:Mixed.endpoint src fuel) (av cap:nat)
  (limit:nat) (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p})
  (parse:TLS.Check.transcript) (f:X.functions{X.realizes f}) (db:DB.state{S.valid p db /\ Root.roots db})
  (peer:C.x25519_public{Hello.peer_selected ep.conn peer /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (d:J.draw) :
  Lemma (let build = Hello.builder (Hello.header_of ep.conn) in
    let ready = SH.ready ep.conn && Flight.probe f peer in
    let native = Flight.native src fuel ep av cap d in
    not (J.hit f db d) /\ not (Flight.probe_mismatch f peer d) ==>
    (match J.endpoint f db build ready (SH.send_room ep.conn) cap fuel d with
     | E.Win -> False | E.Normal (receipt,s) -> receipt == native /\
       (match receipt.issued with | None -> True | Some (y,raw) ->
         let x = DH.encode peer in let bytes = Enc.from_bytes raw in
         B.length raw <= limit /\ N.compatible parse x y bytes bytes ==>
         (exists (v:B.bytes_of_len 128) (key:C.x25519_shared_secret) (u:DB.state).
           d == Some v /\ f.shared (Flight.exponent v) peer == Some key /\ readback p parse f s u x y key raw)))) =
  let build = Hello.builder (Hello.header_of ep.conn) in
  Flight.peer_receipt src fuel ep av cap f peer build d;
  Flight.probe_reply src fuel ep av cap f peer build d;
  match d with | None -> () | Some v ->
    let seed = Flight.exponent v in let y = DH.encode (f.public seed) in let x = DH.encode peer in
    let ready = SH.ready ep.conn && Flight.probe f peer in let room = SH.send_room ep.conn in
    let receipt = Flight.finish build ready room cap fuel (FStar.Seq.slice v 0 32) y in
    if J.hit f db d || Flight.probe_mismatch f peer d then () else
    match receipt.issued with | None -> () | Some (pk,raw) ->
      let bytes = Enc.from_bytes raw in
      if B.length raw <= limit && Atlas.KeySchedule.ActivePairPrivateGenerate.matches parse x pk bytes then (
        let Some key = f.shared seed peer in
        let u = issued limit p parse f db v peer key raw in let s = Ex.written f seed db in
        introduce exists (w:B.bytes_of_len 128) (k:C.x25519_shared_secret) (t:DB.state).
          d == Some w /\ f.shared (Flight.exponent w) peer == Some k /\ readback p parse f s t x pk k raw
          with v key u and ())
#pop-options

module RNG = Atlas.KeySchedule.RandomTrace
module Route = Atlas.KeySchedule.ActivePairPrivateGenerate
module Focus = Atlas.KeySchedule.ActiveFocusedDH

type resume (a:Type0) = Flight.receipt -> A.answer -> A.answer -> code a

let route (#a:Type0) (parse:TLS.Check.transcript) (limit x:nat) (k:resume a) (other:Flight.receipt -> code a)
  (receipt:Flight.receipt) : code a =
  match receipt.issued with | None -> other receipt | Some (y,raw) ->
    let t = Enc.from_bytes raw in
    if B.length raw <= limit && Route.matches parse x y t then
      program x y (N.make_nodes x y t t) (k receipt)
    else other receipt

let turn (#a:Type0) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (db:DB.state) (policy:RNG.failure_policy) (hist:RNG.trace)
  (peer:C.x25519_public) (build:Flight.builder) (ready room:bool) (cap:nat) (fuel:pos)
  (limit:nat) (k:resume a) (other:Flight.receipt -> code a)
  (test:E.result (a & DB.state) -> Tot FStar.Real.real) :
  Lemma (let h = TLS13.Crypto.RandomTrace.public_history hist in let ok = ready && Flight.probe f peer in
    let step = Focus.step p f parse in let next = route parse limit (DH.encode peer) k other in
    let draw = RNG.ideal_source policy hist 128 in let w = policy h 128 in
    D.expect (E.run (O.bind (Flight.turn w build ok room cap fuel) next) step db) test ==
      D.expect #J.draw draw (fun v -> Bind.scored next step test (J.endpoint f db build ok room cap fuel v))) =
  [@@FStar.Attributes.inline_let_vc] let h = TLS13.Crypto.RandomTrace.public_history hist in
  [@@FStar.Attributes.inline_let_vc] let ok = ready && Flight.probe f peer in
  [@@FStar.Attributes.inline_let_vc] let step = Focus.step p f parse in
  [@@FStar.Attributes.inline_let_vc] let next = route parse limit (DH.encode peer) k other in
  [@@FStar.Attributes.inline_let_vc] let draw = RNG.ideal_source policy hist 128 in
  [@@FStar.Attributes.inline_let_vc] let ep = J.endpoint f db build ok room cap fuel in
  [@@FStar.Attributes.inline_let_vc] let score = Bind.scored next step test in
  [@@FStar.Attributes.inline_let_vc] let prefix = Flight.turn (policy h 128) build ok room cap fuel in
  Bind.bound_run prefix next step db test;
  J.marginal p parse f db (RNG.ideal_source policy) policy hist build ok room cap fuel;
  assert (D.expect #J.end_of_turn (D.map #J.draw #J.end_of_turn ep draw) score == D.expect #J.end_of_turn (E.run prefix step db) score);
  D.expect_map_as #J.draw #J.end_of_turn draw ep score (fun v -> Bind.scored next step test (J.endpoint f db build ok room cap fuel v))

module Q = SSProve.QueryBound
module Ref = Atlas.KeySchedule.ActiveFocusedRefresh

let route_budget (#a:Type0) (parse:TLS.Check.transcript) (limit x:nat) (k:resume a)
  (other:Flight.receipt -> code a) (n:nat) (out:Flight.receipt) :
  Lemma (requires (forall out c s. Q.bounded (k out c s) n) /\ (forall out. Q.bounded (other out) n))
    (ensures Q.bounded (route parse limit x k other out) (10+n)) =
    match out.issued with | None -> Q.monotone (other out) n (10+n) | Some (y,raw) ->
    let t = Enc.from_bytes raw in
    if B.length raw <= limit && Route.matches parse x y t then (
      let r = N.make_nodes x y t t in let cont = k out in
      let one (c:A.answer) : Lemma (Q.bounded (second r cont c) (1+n)) =
        Q.call (Core.GetOutput (P.address r.server_handshake)) (cont c) n in
      FStar.Classical.forall_intro one;
      Q.call (Core.GetOutput (P.address r.client_handshake)) (second r cont) (1+n);
      P.bounded (A.handshake_commands r);
      assert_norm (FStar.List.Tot.length (A.handshake_commands r) == 7);
      Q.bind (P.program (A.handshake_commands r)) (reads r cont) 7 (2+n);
      Q.call (Core.Combine y x) (derived r cont) (9+n))
    else Q.monotone (other out) n (10+n)

let budget (#a:Type0) (w:D.weight) (build:Flight.builder) (ok room:bool) (cap:nat) (fuel:pos)
  (parse:TLS.Check.transcript) (limit x:nat) (k:resume a) (other:Flight.receipt -> code a) (n:nat) :
  Lemma (requires (forall out c s. Q.bounded (k out c s) n) /\ (forall out. Q.bounded (other out) n))
    (ensures Q.bounded (O.bind (Flight.turn w build ok room cap fuel) (route parse limit x k other)) (11+n)) =
  FStar.Classical.forall_intro (route_budget parse limit x k other n);
  Ref.budget w (O.Ret Flight.failed) (Flight.sent build ok room cap fuel) 0;
  Q.bind (Flight.turn w build ok room cap fuel) (route parse limit x k other) 1 (10+n)
