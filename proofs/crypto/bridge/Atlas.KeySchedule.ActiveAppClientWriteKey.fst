module Atlas.KeySchedule.ActiveAppClientWriteKey

// The client-side companion of ActiveAppClientReadKey: a resident
// flight-cache entry also caches the client handshake traffic secret, and a
// cache hit for a client's recorded ServerHello cursor gives exactly the
// secret under which that client sends its Finished. The controller uses it
// to predict the client Finished record without the client's scalar. As with
// the read key, this is a correctness fact about the cache, not a secrecy
// claim.

module F = Atlas.KeySchedule.ActiveAppFlightCache
module Enc = Atlas.KeySchedule.Encoding
module M = Atlas.KeySchedule.Derivations
module P = Atlas.KeySchedule.Plan
module Ans = Atlas.KeySchedule.AdaptiveExecution
module PH = Atlas.KeySchedule.ActiveAppPeerHandshake
module Cr = TLS13.Crypto.Spec
module K = TLS13.Keys
module B = TLS13.Bytes
module DB = TLS.Components
module N = Atlas.KeySchedule.ActiveHandshake
module C = Atlas.KeySchedule.ActiveAppController
module O = Atlas.KeySchedule.ActiveAppOriginWalk
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module Primary = Atlas.KeySchedule.ActiveAppClientPrimaryDH
module OC = Atlas.KeySchedule.ActivePairOfferCoupling
module W = Atlas.KeySchedule.ActivePairOfferWait
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module Combine = Atlas.KeySchedule.ActiveAppPeerCombine
module CS = TLS13.Spec.StateMachine
module L = FStar.List.Tot
module TCore = TLS.Core
module TOut = TLS.OutputFunctionality
module FOn = Atlas.KeySchedule.ActiveFinishedOnline

let secret (v:F.entry) (key:Cr.x25519_shared_secret) =
  K.client_handshake_traffic_secret (K.handshake_secret (K.early_secret B.empty) key) (Cr.sha256 v.transcript)

let cached (v:F.entry) (key:Cr.x25519_shared_secret) (bit:bool) (db:DB.state)
  : Lemma (requires F.resident v key bit db) (ensures Enc.decode v.client.TLS.Store.value == secret v key) =
  let r = F.nodes v in let m = M.atlas key v.transcript v.transcript in
  Ans.answer_value (P.address r.client_handshake) (PH.stored m.client_handshake bit);
  Enc.decode_encode (secret v key)

private let rec member (id:N.sid) (xs:Ledger.offers) (v:CS.handshake_start{Reg.offer_at id xs == Some v}) :
  Lemma (ensures L.mem (id,v) xs) (decreases xs) =
  match xs with | [] -> false_elim () | (i,_)::tl -> if Some? (Reg.offer_at id tl) then member id tl v

// A cache hit for a recorded cursor x gives the client handshake traffic
// secret derived from the client's DH value at the aligned state.
let anchored_match (e:C.setup{X.realizes e.dh}) (p:OC.profile)
  (flight:Atlas.KeySchedule.ActiveClassicalFlight.functions) (z:O.state e) (id:N.sid) (x:W.local)
  (c0:Atlas.KeySchedule.ActiveBufferedEndpoint.local{OC.aligned p x c0}) (server:N.sid) (slot:F.entry)
  (o:CS.handshake_start) :
  Lemma (requires (let pc = F.control e z in Reg.search x pc.F.flights == Some (server,slot) /\
      Reg.offer_at id pc.F.base.C.offers == Some o /\
      (match Primary.coordinates x with | Some (a,_) -> a == o.CS.start_client_key_share_public | None -> False)))
    (ensures Derive.selected c0 /\ (match Derive.shared flight e.dh c0 with
      | None -> None? (Some?.v c0.conn.cs_model.model_handshake.hs_start).start_client_key_share_private
      | Some key -> Enc.decode slot.F.client.TLS.Store.value == secret slot key)) =
  let pc = F.control e z in let st,db = fst z in
  member id pc.F.base.C.offers o;
  assert (F.lookup server (snd z) == Some slot /\ Reg.fits x slot);
  assert (Atlas.KeySchedule.ActiveAppWriterAgreement.origin_at st db (snd z) server);
  let Some writer = st.Atlas.KeySchedule.ActiveChronology.world.N.at server in
  Primary.matched p x c0 flight e.C.dh writer.N.local slot st.Atlas.KeySchedule.ActiveChronology.past id o e.C.pr e.C.parse db;
  match Derive.shared flight e.C.dh c0 with | None -> () | Some key ->
    let a = DH.encode slot.F.peer in
    cached slot key true (Combine.installed db a slot.F.own (Enc.encode key))
