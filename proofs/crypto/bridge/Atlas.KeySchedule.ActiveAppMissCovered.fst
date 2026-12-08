module Atlas.KeySchedule.ActiveAppMissCovered

// On reachable states, Core's DH value for a registered client's X25519 miss
// read is the client's native shared secret. The client's startup scalar was
// issued by the native trace (ActiveAppSeedCells), so ActiveSeedTable keeps
// its encoding resident at the client's share, and every DH row on that share
// holds the realized X25519 value. The miss turn's charged event therefore
// reduces to the read simulator's coverage under the native handshake keys.
// Attacker-chosen peer shares are not excluded: the peer is whatever the
// client's ServerHello carries.

module MT = Atlas.KeySchedule.ActiveAppClientMissTurn
module Keyed = Atlas.KeySchedule.ActiveAppClientKeyed
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module KT = Atlas.KeySchedule.ActiveAppClientKeyTurn
module RT = Atlas.KeySchedule.ActiveAppClientReadTurn
module RS = Atlas.KeySchedule.ActiveAppReadSim
module Primary = Atlas.KeySchedule.ActiveAppClientPrimaryDH
module ODH = Atlas.KeySchedule.ActiveAppClientOfferDH
module W = Atlas.KeySchedule.ActivePairOfferWait
module P = Atlas.KeySchedule.ActivePairOfferCoupling
module Steps = Atlas.KeySchedule.ActivePairOfferSteps
module HS = Atlas.KeySchedule.ActiveClientHelloStable
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module CP = Atlas.KeySchedule.ActiveClientOfferProjection
module SC = Atlas.KeySchedule.ActiveAppSeedCells
module ST = Atlas.KeySchedule.ActiveSeedTable
module PH = Atlas.KeySchedule.ActiveAppPeerHistory
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module MC = Atlas.KeySchedule.ActiveAppMissCombine
module S = Atlas.KeySchedule.ActiveSharedSchedule
module C = Atlas.KeySchedule.ActiveAppController
module O = Atlas.KeySchedule.ActiveAppOriginWalk
module F = Atlas.KeySchedule.ActiveAppFlightCache
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module X = Atlas.KeySchedule.Encoding
module XF = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module Lem = TLS13.ConnectionState.Lemmas
module Corr = TLS13.Spec.StateMachine.Correspondence
module M = Atlas.KeySchedule.Derivations
module H = TLS.Handles
module K = TLS.Store
module DB = TLS.Components
module B = TLS13.Bytes
module SZ = FStar.SizeT
module L = FStar.List.Tot

// The client's stored startup holds a scalar whose public value is the
// cursor's own share, and its shared secret is X25519 of that scalar with the
// cursor's peer share.
let native_shared (p:P.profile) (x:W.local) (ep:Ep.local) (own peer:Cr.x25519_public) :
  Lemma (requires Keyed.anchored p x ep /\ Primary.coordinates x == Some (own,peer) /\
      Some? ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret /\
      TLS13.Spec.StateMachine.Reachability.connection_state_consistent ep.conn /\
      ep.conn.cs_model.model_config.config_role == CS.ClientEndpoint)
    (ensures (match SC.scalar ep, ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret with
      | Some sk, Some sh -> Cr.x25519_public_from_private sk == own /\
        (match Cr.x25519_shared sk peer with Some v -> (v <: B.bytes) == (sh <: B.bytes) | None -> False)
      | _, _ -> False)) =
  let W.Received sh raw _ off = x.W.progress in
  eliminate exists (c0:Ep.local). P.aligned p x c0 /\ Derive.selected c0 /\ HS.fixed c0.conn.cs_model ep.conn.cs_model
  with (
    ODH.selected p x c0;
    let h0 = c0.conn.cs_model.model_handshake in let h = ep.conn.cs_model.model_handshake in
    let Some s0 = h0.hs_start in
    assert (Atlas.KeySchedule.ActivePairStartupGame.erase s0 == off /\ h0.hs_server_hello == Some sh);
    assert (s0.CS.start_client_key_share_public == own);
    assert (h.hs_server_hello == Some sh /\ h.hs_start == h0.hs_start /\ Some? h0.hs_client_hello);
    Lem.lemma_consistent_shared_secret_stable_client_x25519_projection ep.conn)

// Core's DH value at an issued scalar's share, with any peer, is the realized
// X25519 value: either the existing row's or the fresh combination's.
let core_value (f:XF.functions{XF.realizes f}) (st:T.state Ep.local) (db:DB.state)
  (sk:Cr.x25519_private) (own peer:Cr.x25519_public) :
  Lemma (requires PH.offers f (Proj.trace Ep.project st.T.past) db /\ L.mem sk (SC.issued st) /\
      Cr.x25519_public_from_private sk == own)
    (ensures db.DB.exponents (DH.encode own) == Some (DH.encode sk) /\
      MC.value f db (DH.encode own) (DH.encode peer) (DH.encode sk) == DH.shared f (DH.encode sk) (DH.encode peer)) =
  assert (Slot.key f sk == DH.encode own);
  DH.roundtrip peer;
  ST.seed_value f (Proj.trace Ep.project st.T.past) db sk (DH.encode peer)

let shared_value (f:XF.functions{XF.realizes f}) (sk:Cr.x25519_private) (peer:Cr.x25519_public) (sh:B.bytes) :
  Lemma (requires (match Cr.x25519_shared sk peer with Some v -> (v <: B.bytes) == sh | None -> False))
    (ensures B.length sh = 32 /\ DH.shared f (DH.encode sk) (DH.encode peer) == X.encode sh) =
  DH.roundtrip sk; DH.roundtrip peer

// The read the miss turn replays, under the client's native handshake keys.
let reply_covered (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (e:C.setup) (z:O.state e) (a:N.action) : bool =
  let s = F.control e z in
  match a with
  | N.Drive id offered cap ->
    (match MT.miss f clock id s with | None -> true | Some (name,st,x,own,peer) ->
      match (fst (fst z)).T.world.N.at id with
      | Some cell ->
        (let ep : Ep.local = cell.N.local in
         match ep.conn.cs_model.model_handshake.hs_keys.ks_shared_secret with
         | Some sh ->
           let t = MT.hello_bytes x in let m = M.no_psk e.pr (X.encode (sh <: B.bytes)) t t in
           Some? (MT.keyed_reply rt f e.kernel.N.credentials name id offered cap x m.M.server_handshake m.M.client_handshake st)
         | None -> false)
      | None -> false)
  | _ -> true

// On registered states whose live clients hold issued scalars, the miss
// turn's charged event is exactly a gap in the read simulator.
#push-options "--z3rlimit 100"
let covered (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (rt:RS.tools) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0})
  (e:C.setup{e.dh == f.End.x /\ XF.realizes f.End.x})
  (z:O.state e{KT.tracks e f.End.profiles clock z /\ SC.held (fst (fst z))}) (a:N.action) :
  Lemma (MT.covered rt f clock e z a == reply_covered rt f clock e z a) =
  let s = F.control e z in let st = fst (fst z) in let w = st.T.world in let db = snd (fst z) in
  match a with
  | N.Drive id offered cap ->
    (match MT.miss f clock id s with | None -> () | Some (name,stg,x,own,peer) ->
      let Some (c,img) = Reg.registration clock id s.F.base in
      let p = f.End.profiles c.Reg.name in
      let Keyed.Reading _ raw rd q0 trail = stg in
      assert (Keyed.replay p id c.Reg.start (Some (Keyed.Offering img)) s.F.base.C.log == Some stg);
      assert (Keyed.tracks p id c.Reg.start (Some (Keyed.Offering img)) w);
      assert (Keyed.agrees p (Some stg) (w.N.at id));
      let Some cell = w.N.at id in
      assert (Keyed.anchored p x cell.N.local /\ Keyed.reading p.P.cfg raw cell.N.local /\ CP.domain N.Client cell.N.local);
      SC.reveal st;
      native_shared p x cell.N.local own peer;
      let Some sk = SC.scalar cell.N.local in
      let Some sh = cell.N.local.conn.cs_model.model_handshake.hs_keys.ks_shared_secret in
      assert (SC.cell_ok (SC.issued st) (w.N.at id));
      assert (L.mem sk (SC.issued st));
      assert (PH.offers e.dh (Proj.trace Ep.project st.T.past) db);
      core_value f.End.x st db sk own peer;
      shared_value f.End.x sk peer (sh <: B.bytes))
  | _ -> ()
#pop-options
