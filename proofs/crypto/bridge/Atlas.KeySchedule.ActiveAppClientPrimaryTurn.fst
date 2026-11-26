module Atlas.KeySchedule.ActiveAppClientPrimaryTurn

module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module DH = Atlas.KeySchedule.ActiveAppClientOfferDH
module Primary = Atlas.KeySchedule.ActiveAppClientPrimaryDH
module Guard = Atlas.KeySchedule.X25519CurveGuard
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module X = Atlas.KeySchedule.X25519
module W = Atlas.KeySchedule.ActivePairOfferWait
module P = Atlas.KeySchedule.ActivePairOfferCoupling
module OW = Atlas.KeySchedule.ActiveAppOriginWalk
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Flight = Atlas.KeySchedule.ActiveClassicalFlight
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module SZ = FStar.SizeT

// The server's X25519 share at a registered client's ServerHello cursor.
let peer (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (id:N.sid) (s:C.control) =
  match Reg.registration clock id s with | None -> None | Some (c,img) ->
    match Turn.replay (profiles c.name) id c.start (Some img) s.log with | None -> None | Some v ->
      match Primary.coordinates v.cursor with | Some (_,pk) -> Some pk | None -> None

// The controller has no client exponent. Its public reply uses the fixed
// public probe that the server path also uses; it never reads Core.
let primary (profiles:TLS13.Types.hostname -> P.profile) (x:X.functions) (clock:SZ.t{SZ.v clock > 0})
  (id:N.sid) (s:C.control) : option bool =
  match peer profiles clock id s with | None -> None | Some pk -> Some (Guard.public_check x pk)

// The native rejection bit, which depends on the client's private exponent.
let decided (f:Flight.functions) (x:X.functions) (w:N.world Ep.local) (id:N.sid) : bool =
  match w.at id with | None -> false | Some c -> Derive.selected c.local && Some? (Derive.shared f x c.local)

private let take_length (bs:B.bytes) (n:nat{n <= B.length bs}) :
  Lemma (B.length (B.take n bs) == n) = ()

let primary_turn (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (name:TLS13.Types.hostname) (id:N.sid)
  (start:nat) (origin:option Turn.image) (z:OW.state e{Turn.tracks (f.profiles name) id start origin (fst (fst z)).world})
  (offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (img:Turn.image{Turn.replay (f.profiles name) id start origin (F.control e z).base.log == Some img /\
    Some? (Primary.coordinates img.cursor)}) :
  GTot (u:OW.state e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    snd (fst u) == snd (fst z) /\ snd u == snd z /\ F.control e u ==
      Turn.observed e.index (F.control e z) id offered cap
        (N.Output B.empty (if decided f.hello f.x (fst (fst z)).world id then N.Running else N.Failure))}) =
  let p = f.profiles name in let st = fst (fst z) in let w = st.world in
  assert (Turn.agrees p (Some img) (w.at id)); let Some c = w.at id in
  let x = img.cursor in let W.Received sh _ _ _ = x.progress in
  assert (DH.deriving x); DH.selected p x c.local;
  let av = min offered (B.length c.pending) in let input = B.take av c.pending in let work = min e.limits.per_drive w.work_left in
  take_length c.pending av;
  DH.native keys bs f clock tail () name x c.local w.rng input cap work;
  let q = Derive.issue f.hello f.x c.local av cap in
  let ok = decided f.hello f.x w id in
  (match Derive.shared f.hello f.x c.local with | None -> assert (q.outcome == N.Failure) | Some _ -> assert (q.outcome == N.Running));
  assert (N.Output q.emitted q.outcome == N.Output B.empty (if ok then N.Running else N.Failure));
  let act = N.Drive id offered cap in
  assert (e.kernel.drive c.side c.local w.rng input cap work == D.Return #(N.quantum Ep.local c.side av cap) q);
  T.driven_step e.limits e.kernel st id offered cap c;
  let post = T.driven e.kernel st id c av cap work act q in
  assert (T.step e.limits e.kernel st act == D.Return post);
  Atlas.KeySchedule.ActiveSessionChain.drive_table w id c av cap work q;
  let u = Turn.frame e z id offered cap c q in
  assert (fst (fst u) == post);
  u

let reached (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ X.realizes f.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (z:OW.state e{Reg.tracks e f.profiles clock z})
  (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (b:bool{primary f.profiles f.x clock id (F.control e z).base == Some b}) :
  GTot (u:OW.state e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    F.control e u == Turn.observed e.index (F.control e z) id offered cap
      (N.Output B.empty (if decided f.hello f.x (fst (fst z)).world id then N.Running else N.Failure)) /\
    snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u}) =
  let s = (F.control e z).base in let Some (c,img) = Reg.registration clock id s in
  let Some old = Turn.replay (f.profiles c.name) id c.start (Some img) s.log in
  let u = primary_turn keys bs f clock tail () e c.name id c.start (Some img) z offered cap old in
  let profile (name:TLS13.Types.hostname) : Lemma (P.dispatch (f.profiles name) e.kernel) =
    End.dispatch keys bs f clock tail () name in
  FStar.Classical.forall_intro profile;
  let ok = decided f.hello f.x (fst (fst z)).world id in
  Reg.frame e f.profiles clock z id offered cap u B.empty (if ok then N.Running else N.Failure); u

// A tracked client at its ServerHello cursor holds its sampled scalar
// (`ActivePairOfferSteps.aligned`), so the native bit is the spec's
// rejection bit for that scalar and the server share.
private let native_bit (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (_:unit{X.realizes f.x}) (e:C.setup) (clock:SZ.t{SZ.v clock > 0})
  (z:OW.state e{Reg.tracks e f.profiles clock z}) (id:N.sid) (pk:Cr.x25519_public) :
  Lemma (requires peer f.profiles clock id (F.control e z).base == Some pk)
    (ensures (match (fst (fst z)).world.at id with | None -> False | Some c ->
      (match c.local.conn.cs_model.model_handshake.hs_start with | None -> False | Some st ->
        (match st.start_client_key_share_private with | None -> False | Some own ->
          decided f.hello f.x (fst (fst z)).world id == Some? (Cr.x25519_shared own pk))))) =
  let s = (F.control e z).base in let Some (c,img) = Reg.registration clock id s in
  let p = f.profiles c.name in
  let Some v = Turn.replay p id c.start (Some img) s.log in
  let w = (fst (fst z)).world in
  assert (Turn.agrees p (Some v) (w.at id)); let Some cell = w.at id in
  assert (P.aligned p v.cursor cell.local);
  Primary.primary_state p v.cursor cell.local f.hello f.x

// The public probe gives the native bit for every share in the curve class.
// Outside this class, a disagreement is an explicit charged event, not an
// excluded run, unless `Guard.scalar_blind` holds (see `blind`).
let agrees (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (_:unit{X.realizes f.x}) (e:C.setup) (clock:SZ.t{SZ.v clock > 0})
  (z:OW.state e{Reg.tracks e f.profiles clock z}) (id:N.sid) (pk:Cr.x25519_public) :
  Lemma (requires peer f.profiles clock id (F.control e z).base == Some pk /\ Guard.classified pk)
    (ensures decided f.hello f.x (fst (fst z)).world id == Guard.public_check f.x pk) =
  native_bit f () e clock z id pk;
  let Some cell = (fst (fst z)).world.at id in
  let Some st = cell.local.conn.cs_model.model_handshake.hs_start in
  let Some own = st.start_client_key_share_private in
  Guard.check f.x own pk

let blind (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (_:unit{X.realizes f.x}) (e:C.setup) (clock:SZ.t{SZ.v clock > 0})
  (z:OW.state e{Reg.tracks e f.profiles clock z}) (id:N.sid) (pk:Cr.x25519_public) :
  Lemma (requires peer f.profiles clock id (F.control e z).base == Some pk /\ Guard.scalar_blind)
    (ensures decided f.hello f.x (fst (fst z)).world id == Guard.public_check f.x pk) =
  native_bit f () e clock z id pk;
  let Some cell = (fst (fst z)).world.at id in
  let Some st = cell.local.conn.cs_model.model_handshake.hs_start in
  let Some own = st.start_client_key_share_private in
  Guard.blind_check f.x own pk
