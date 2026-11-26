module Atlas.KeySchedule.ActiveNamedOfferLaw

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Offer = Atlas.KeySchedule.ActiveClientOfferLaw
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module O = Atlas.KeySchedule.ActivePairOfferCursor
module P = Atlas.KeySchedule.ActivePairOfferSteps
module Ser = Atlas.KeySchedule.HelloSerializer
module Rd = Atlas.KeySchedule.ActiveClientRecord
module In = Atlas.KeySchedule.ActiveClientIngress
module Fr = Atlas.KeySchedule.ActiveFragment
module Fin = Atlas.KeySchedule.Finite
module Enc = Atlas.KeySchedule.Encoding
module Repr = TLS13.Impl.ConnectionState.Repr
module B = TLS13.Bytes
module SZ = FStar.SizeT
module D = SSProve.Distribution
module L = FStar.List.Tot

type family (pub:N.public_setup) (time:SZ.t) = name:B.bytes -> Tot (p:Sec.profile{
  p.cfg == Repr.configured_connection_config name pub.trust_anchors time})

let concrete (pub:N.public_setup) (time network:SZ.t) (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes) :
  GTot (family pub time) =
  let cfg name = Repr.configured_connection_config name pub.trust_anchors time in
  let empty : Ser.client_serializer = fun _ _ -> [] in
  let serializers = Fin.tabulate 255 (fun name -> Ser.client_for (cfg (Enc.to_bytes name))) empty in
  let clear = Rd.clear In.capacity in let parser = Fr.concrete 16640 in
  fun name ->
    Enc.bytes_inverse name;
    let ser = if B.length name <= 255 then serializers (Enc.from_bytes name) else empty in
    assert (ser == Ser.client_for (cfg name));
    {U.cfg=cfg name;ser;network;width;other;net;app;clear;parser}

let kernel (#pub:N.public_setup) (#time:SZ.t) (profiles:family pub time) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (d:N.law (N.quantum E.local role (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (d:N.law (N.quantum E.local r (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist input cap work
    | N.Client -> (Offer.prefix (profiles ep.conn.cs_model.model_config.config_server_name) tail).drive N.Client ep hist input cap work in
  {tail with N.drive=drive}

let dispatch (#pub:N.public_setup) (#time:SZ.t) (profiles:family pub time) (tail:N.kernel E.local) (name:B.bytes) :
  Lemma (U.dispatch (profiles name) (kernel profiles tail)) =
  let p = profiles name in let k = kernel profiles tail in Offer.dispatch p tail;
  introduce forall (phase:O.phase) (ticks:pos) (s:TLS13.Spec.StateMachine.handshake_start) (ep:E.local)
    (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos). U.aligned p (P.live phase ticks s ep) ep ==>
    (let q = P.native p.cfg p.ser p.network phase ticks s ep p.parser p.clear [] input cap p.width p.other p.net p.app in
      k.drive N.Client ep hist input cap work == D.Return q)
  with (if U.aligned p (P.live phase ticks s ep) ep then (
    assert (ep.conn.cs_model.model_config.config_server_name == name);
    eliminate forall (ph:O.phase) (t:pos) (s':TLS13.Spec.StateMachine.handshake_start) (x:E.local)
      (h:N.rng_history) (bytes:B.bytes) (c:nat) (w:pos). U.aligned p (P.live ph t s' x) x ==>
      (let q = P.native p.cfg p.ser p.network ph t s' x p.parser p.clear [] bytes c p.width p.other p.net p.app in
       (Offer.prefix p tail).drive N.Client x h bytes c w == D.Return #(N.quantum E.local N.Client (B.length bytes) c) q)
    with phase ticks s ep hist input cap work))
