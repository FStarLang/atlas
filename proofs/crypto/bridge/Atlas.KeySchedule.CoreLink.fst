module Atlas.KeySchedule.CoreLink

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module I = TLS.StoreInvariant
module B = TLS.Components
module P = TLS.Crypto
module V = TLS.Provenance
module L = FStar.List.Tot
module E = Atlas.KeySchedule.Encoding
module N = Atlas.KeySchedule.Constants
module D = Atlas.KeySchedule.Derivations
module S = TLS.Secrets

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let extracted (p:P.primitives) (s:B.state) (n:name) (e:Log.entry n)
  (left right:H.raw) (salt ikm:K.stored)
  : Lemma
      (requires V.invariant p s /\ L.mem e (s.stores n).log.entries /\
        e.source == H.Extract n left right /\ H.algorithm e.source == Some SHA256 /\
        (s.stores (H.name_of left)).keys left == Some salt /\
        (s.stores (H.name_of right)).keys right == Some ikm)
      (ensures e.value == D.extract p salt.value ikm.value) =
  V.entry p s n e

let expanded (p:P.primitives) (s:B.state) (n:N.derived_name) (e:Log.entry n)
  (parent:H.raw) (key:K.stored) (args:bytes)
  : Lemma
      (requires V.invariant p s /\ L.mem e (s.stores n).log.entries /\
        e.source == H.Expand n (E.from_bytes (N.label n)) parent args /\
        H.algorithm e.source == Some SHA256 /\
        (s.stores (H.name_of parent)).keys parent == Some key)
      (ensures e.value == D.derive p n key.value args) =
  N.labels n;
  V.entry p s n e

let present (s:B.state) (n:name) (e:Log.entry n) : prop =
  L.mem e (s.stores n).log.entries /\ e.source == e.target /\
  H.algorithm e.source == Some SHA256

let row_key (s:B.state) (n:name) (e:Log.entry n)
  : Lemma
      (requires I.consistent (s.stores n) /\ present s n e)
      (ensures (s.stores n).keys e.source == Some {K.value=e.value; K.honest=e.honest}) =
  ()

type rows = {
  early:Log.entry ES;
  early_salt:Log.entry ESALT;
  handshake:Log.entry HS;
  handshake_salt:Log.entry HSALT;
  master:Log.entry AS;
  client_handshake:Log.entry CHT;
  server_handshake:Log.entry SHT;
  client_application:Log.entry CAT;
  server_application:Log.entry SAT
}

let ready (s:B.state) (r:rows) : prop =
  present s ES r.early /\ present s ESALT r.early_salt /\
  present s HS r.handshake /\ present s HSALT r.handshake_salt /\
  present s AS r.master /\ present s CHT r.client_handshake /\
  present s SHT r.server_handshake /\ present s CAT r.client_application /\
  present s SAT r.server_application

let expansion (n:N.derived_name) (parent:H.raw) (args:bytes) : H.raw =
  H.Expand n (E.from_bytes (N.label n)) parent args

let layout (dh:H.raw) (hello finished:bytes) (r:rows) : prop =
  r.early.source == H.Extract ES H.ZeroSalt (H.NoPSK SHA256) /\
  r.early_salt.source == expansion ESALT r.early.source [] /\
  r.handshake.source == H.Extract HS r.early_salt.source dh /\
  r.handshake_salt.source == expansion HSALT r.handshake.source [] /\
  r.master.source == H.Extract AS r.handshake_salt.source (H.ZeroIKM SHA256) /\
  r.client_handshake.source == expansion CHT r.handshake.source hello /\
  r.server_handshake.source == expansion SHT r.handshake.source hello /\
  r.client_application.source == expansion CAT r.master.source finished /\
  r.server_application.source == expansion SAT r.master.source finished

let roots (s:B.state) (dh:H.raw) (shared:K.stored) : prop =
  (s.stores (H.name_of H.ZeroSalt)).keys H.ZeroSalt == Some {K.value=[false]; K.honest=false} /\
  (s.stores (H.name_of (H.NoPSK SHA256))).keys (H.NoPSK SHA256) ==
    Some {K.value=S.zeros 256; K.honest=false} /\
  (s.stores (H.name_of (H.ZeroIKM SHA256))).keys (H.ZeroIKM SHA256) ==
    Some {K.value=S.zeros 256; K.honest=false} /\
  (s.stores (H.name_of dh)).keys dh == Some shared

let values (r:rows) : list S.secret =
  [r.early.value; r.early_salt.value; r.handshake.value; r.handshake_salt.value;
   r.master.value; r.client_handshake.value; r.server_handshake.value;
   r.client_application.value; r.server_application.value]

let material_values (m:D.material) : list S.secret =
  [m.early; m.early_salt; m.handshake; m.handshake_salt; m.master;
   m.client_handshake; m.server_handshake; m.client_application; m.server_application]

let key (#n:name) (e:Log.entry n) : K.stored = {K.value=e.value; K.honest=e.honest}

// CoreProvenance.initialized supplies provenance for every successful real-Core
// run; direct logs and StoreInvariant supply the other row premises.
let completed (p:P.primitives) (s:B.state) (dh:H.raw)
  (shared:K.stored{L.length shared.value == 256}) (hello finished:bytes) (r:rows)
  : Lemma
      (requires V.invariant p s /\ (forall n. I.consistent (s.stores n)) /\
        ready s r /\ layout dh hello finished r /\ roots s dh shared)
      (ensures values r == material_values (D.no_psk p shared.value hello finished)) =
  let zero = {K.value=S.zeros 256; K.honest=false} in
  extracted p s ES r.early H.ZeroSalt (H.NoPSK SHA256) {K.value=[false]; K.honest=false} zero;
  row_key s ES r.early;
  expanded p s ESALT r.early_salt r.early.source (key r.early) [];
  row_key s ESALT r.early_salt;
  extracted p s HS r.handshake r.early_salt.source dh (key r.early_salt) shared;
  row_key s HS r.handshake;
  expanded p s HSALT r.handshake_salt r.handshake.source (key r.handshake) [];
  row_key s HSALT r.handshake_salt;
  extracted p s AS r.master r.handshake_salt.source (H.ZeroIKM SHA256) (key r.handshake_salt) zero;
  row_key s AS r.master;
  expanded p s CHT r.client_handshake r.handshake.source (key r.handshake) hello;
  expanded p s SHT r.server_handshake r.handshake.source (key r.handshake) hello;
  expanded p s CAT r.client_application r.master.source (key r.master) finished;
  expanded p s SAT r.server_application r.master.source (key r.master) finished

let concrete_completed (limit:nat)
  (p:P.primitives{Atlas.KeySchedule.Primitives.agrees limit p}) (s:B.state) (dh:H.raw)
  (shared:TLS13.Crypto.Spec.secret) (honest:bool)
  (hello:TLS13.Bytes.bytes{TLS13.Bytes.length hello <= limit})
  (finished:TLS13.Bytes.bytes{TLS13.Bytes.length finished <= limit}) (r:rows)
  : Lemma
      (requires V.invariant p s /\ (forall n. I.consistent (s.stores n)) /\
        ready s r /\ layout dh (E.from_bytes hello) (E.from_bytes finished) r /\
        roots s dh {K.value=E.encode shared; K.honest=honest})
      (ensures values r == material_values (D.atlas shared hello finished)) =
  completed p s dh {K.value=E.encode shared; K.honest=honest}
    (E.from_bytes hello) (E.from_bytes finished) r;
  D.correspondence limit p shared hello finished
