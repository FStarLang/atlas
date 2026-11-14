module Atlas.KeySchedule.NoPSKExecution

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module S = TLS.Secrets
module W = SSProve.Word
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module L = FStar.List.Tot
module Q = SSProve.QueryBound
module Plan = Atlas.KeySchedule.Plan
module Material = Atlas.KeySchedule.Derivations
module Link = Atlas.KeySchedule.CoreLink
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module DHExecution = Atlas.KeySchedule.DHExecution
module Crypto = TLS13.Crypto.Spec

type named (n:name) = op:Plan.legal_operation{H.name_of (Plan.address op) == n}

type nodes = {
  early:named ES;
  early_salt:named ESALT;
  handshake:named HS;
  handshake_salt:named HSALT;
  master:named AS;
  client_handshake:named CHT;
  server_handshake:named SHT;
  client_application:named CAT;
  server_application:named SAT
}

let layout (x y:nat) (hello finished:bytes) (r:nodes) : prop =
  r.early == Plan.ExtractNode ES H.ZeroSalt (H.NoPSK SHA256) /\
  r.early_salt == Plan.ExpandNode ESALT (Plan.address r.early) [] /\
  r.handshake == Plan.ExtractNode HS (Plan.address r.early_salt) (H.dh_handle x y) /\
  r.handshake_salt == Plan.ExpandNode HSALT (Plan.address r.handshake) [] /\
  r.master == Plan.ExtractNode AS (Plan.address r.handshake_salt) (H.ZeroIKM SHA256) /\
  r.client_handshake == Plan.ExpandNode CHT (Plan.address r.handshake) hello /\
  r.server_handshake == Plan.ExpandNode SHT (Plan.address r.handshake) hello /\
  r.client_application == Plan.ExpandNode CAT (Plan.address r.master) finished /\
  r.server_application == Plan.ExpandNode SAT (Plan.address r.master) finished

val make_nodes (x y:nat) (hello finished:bytes) : r:nodes{layout x y hello finished r}

let commands (r:nodes) : list Plan.legal_operation =
  [r.early; r.early_salt; r.handshake; r.handshake_salt; r.master;
   r.client_handshake; r.server_handshake; r.client_application; r.server_application]

let witnesses (r:nodes) (m:Material.material) : list Plan.entry =
  [{Plan.operation=r.early; Plan.key={K.value=m.early; K.honest=false}};
   {Plan.operation=r.early_salt; Plan.key={K.value=m.early_salt; K.honest=false}};
   {Plan.operation=r.handshake; Plan.key={K.value=m.handshake; K.honest=true}};
   {Plan.operation=r.handshake_salt; Plan.key={K.value=m.handshake_salt; K.honest=true}};
   {Plan.operation=r.master; Plan.key={K.value=m.master; K.honest=true}};
   {Plan.operation=r.client_handshake; Plan.key={K.value=m.client_handshake; K.honest=true}};
   {Plan.operation=r.server_handshake; Plan.key={K.value=m.server_handshake; K.honest=true}};
   {Plan.operation=r.client_application; Plan.key={K.value=m.client_application; K.honest=true}};
   {Plan.operation=r.server_application; Plan.key={K.value=m.server_application; K.honest=true}}]

let handshake_witnesses (r:nodes) (m:Material.material) : list Plan.entry =
  fst (L.splitAt 7 (witnesses r m))

let application_witnesses (r:nodes) (m:Material.material) : list Plan.entry =
  snd (L.splitAt 7 (witnesses r m))

let phases_ready (p:C.primitives) (s:B.state) (r:nodes) (m:Material.material) : prop =
  let first = handshake_witnesses r m in
  let second = application_witnesses r m in
  let middle = Plan.finish p s first in
  let final = Plan.finish p middle second in
  Plan.ready p s first /\ Plan.ready p middle second /\
  final == Plan.finish p s (witnesses r m) /\
  (middle.stores CHT).keys (Plan.address r.client_handshake) ==
    Some {K.value=m.client_handshake; K.honest=true} /\
  (middle.stores SHT).keys (Plan.address r.server_handshake) ==
    Some {K.value=m.server_handshake; K.honest=true} /\
  (final.stores CAT).keys (Plan.address r.client_application) ==
    Some {K.value=m.client_application; K.honest=true} /\
  (final.stores SAT).keys (Plan.address r.server_application) ==
    Some {K.value=m.server_application; K.honest=true}

let row (#n:name) (op:named n) (value:S.secret) (honest:bool) : Log.entry n =
  {Log.source=Plan.address op; Log.target=Plan.address op; Log.value=value; Log.honest=honest}

let rows (r:nodes) (m:Material.material) : Link.rows = {
  Link.early=row r.early m.early false;
  Link.early_salt=row r.early_salt m.early_salt false;
  Link.handshake=row r.handshake m.handshake true;
  Link.handshake_salt=row r.handshake_salt m.handshake_salt true;
  Link.master=row r.master m.master true;
  Link.client_handshake=row r.client_handshake m.client_handshake true;
  Link.server_handshake=row r.server_handshake m.server_handshake true;
  Link.client_application=row r.client_application m.client_application true;
  Link.server_application=row r.server_application m.server_application true
}

let schedule_name (n:name) : bool =
  n = ES || n = ESALT || n = HS || n = HSALT || n = AS ||
  n = CHT || n = SHT || n = CAT || n = SAT

let initial (s:B.state) (x y:nat) (shared:W.word 256) : prop =
  Link.roots s (H.dh_handle x y) {K.value=shared; K.honest=true} /\
  (forall n. schedule_name n ==> s.stores n == K.empty n)

let compatible (parse:Check.transcript) (x y:nat) (hello finished:bytes) : prop =
  parse.mode hello == Some (Check.WithoutPSK SHA256) /\
  parse.mode finished == Some (Check.WithoutPSK SHA256) /\
  parse.shares hello == Some (H.dh_handle x y) /\
  parse.shares finished == Some (H.dh_handle x y)

val commands_match (r:nodes) (m:Material.material)
  : Lemma (Plan.operations (witnesses r m) == commands r)

val bounded (r:nodes) : Lemma (Q.bounded (Plan.program (commands r)) 9)

val authorized (parse:Check.transcript) (x y:nat) (hello finished:bytes)
  (r:nodes{layout x y hello finished r})
  : Lemma
      (requires compatible parse x y hello finished)
      (ensures forall op. L.mem op (commands r) ==> Plan.authorized parse op)

val initialized (p:C.primitives) (f:X.functions{X.realizes f})
  (client server:Crypto.x25519_private)
  : Lemma
      (initial (DHExecution.combined f client server)
        (DH.encode (f.public client)) (DH.encode (f.public server))
        (DH.shared f (DH.encode client) (DH.encode (f.public server))))

val materialized (p:C.primitives) (s:B.state) (x y:nat) (shared:W.word 256)
  (hello finished:bytes) (r:nodes{layout x y hello finished r})
  : Lemma
      (requires initial s x y shared)
      (ensures
        (let m = Material.no_psk p shared hello finished in
         let es = witnesses r m in
         let next = Plan.finish p s es in
         Plan.ready p s es /\
         phases_ready p s r m /\
         Link.ready next (rows r m) /\
         Link.layout (H.dh_handle x y) hello finished (rows r m) /\
         Link.roots next (H.dh_handle x y) {K.value=shared; K.honest=true}))

val execution (p:C.primitives) (dh:Core.dh) (s:B.state) (x y:nat) (shared:W.word 256)
  (hello finished:bytes) (r:nodes{layout x y hello finished r})
  (test:E.result (unit & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires initial s x y shared)
      (ensures D.expect
        (E.run (O.link (Plan.program (commands r)) (Core.implementation dh false 0))
          (B.step p Core.real_policy) s) test ==
        test (E.Normal ((),Plan.finish p s (witnesses r (Material.no_psk p shared hello finished)))))

val checked_execution (p:C.primitives) (parse:Check.transcript) (dh:Core.dh)
  (s:B.state) (x y:nat) (shared:W.word 256) (hello finished:bytes)
  (r:nodes{layout x y hello finished r}) (test:E.result (unit & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires initial s x y shared /\ compatible parse x y hello finished)
      (ensures D.expect
        (E.run (O.link (Plan.program (commands r)) (Check.implementation parse dh false 0))
          (B.step p Core.real_policy) s) test ==
        test (E.Normal ((),Plan.finish p s (witnesses r (Material.no_psk p shared hello finished)))))
