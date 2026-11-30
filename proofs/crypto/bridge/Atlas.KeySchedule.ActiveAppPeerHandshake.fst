module Atlas.KeySchedule.ActiveAppPeerHandshake

open TLS.Types
module P = Atlas.KeySchedule.Plan
module S = Atlas.KeySchedule.ActiveSharedSchedule
module M = Atlas.KeySchedule.Derivations
module N = Atlas.KeySchedule.NoPSKExecution
module A = Atlas.KeySchedule.Adaptive
module K = TLS.Store
module H = TLS.Handles
module DB = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module E = SSProve.Stopped
module D = SSProve.Distribution
module Ext = TLS.StateExtension
module Prov = TLS.Provenance
module Root = Atlas.KeySchedule.ActiveSharedDH

let stored (v:TLS.Secrets.secret) (honest:bool) : K.stored = {value=v;honest=honest}

[@@"opaque_to_smt"]
private let step (pr:C.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (s:DB.state{S.valid pr s}) (op:P.legal_operation{P.authorized parse op})
  (key:K.stored{Prov.expected pr s (P.address op) == Some key}) :
  Tot (u:DB.state{S.valid pr u /\ Ext.extends s u /\ u.exponents == s.exponents /\ u.stores TLS.Types.DH == s.stores TLS.Types.DH /\ S.key u (P.address op) == Some key /\
    P.checked_handler pr parse dh (S.request op) s == D.Return (E.Normal (P.address op,u))}) =
  let e:P.entry = {operation=op;key=key} in
  S.reuse pr s e; S.one pr parse dh s e; S.installed pr s e;
  let q = S.request op in let after = S.advance pr s e in
  S.checked pr parse dh q s; S.suffix pr parse dh s (SSProve.Oracle.invoke q);
  E.run_invoke q (P.checked_handler pr parse dh) s;
  TLS.MappingEvaluation.frame pr s (P.handle e);
  assert (H.name_of (P.handle e) <> TLS.Types.DH);
  (match S.target s (P.handle e) with | Some _ | None -> ());
  after

private let keep (s u:DB.state{Ext.extends s u}) (h:H.handle) (k:K.stored{S.key s h == Some k}) :
  Lemma (S.key u h == Some k) = Ext.lookup s u (H.name_of h) h k

private let cons (pr:C.primitives) (parse:TLS.Check.transcript) (dh:Core.dh) (s u:DB.state)
  (op:P.legal_operation) (ops:list P.legal_operation) :
  Lemma (requires P.checked_handler pr parse dh (S.request op) s == D.Return (E.Normal (P.address op,u)))
    (ensures E.run (P.program (op::ops)) (P.checked_handler pr parse dh) s ==
      E.run (P.program ops) (P.checked_handler pr parse dh) u) =
  match op with | P.ExtractNode n l r -> E.call_normal (Core.Extract n l r) (fun _ -> P.program ops)
    (P.checked_handler pr parse dh) s u (P.address op)
  | P.ExpandNode n parent arg -> E.call_normal (Core.Expand n parent false arg) (fun _ -> P.program ops)
    (P.checked_handler pr parse dh) s u (P.address op)

private let extract (pr:C.primitives) (s:DB.state) (n:name{n == ES \/ n == HS \/ n == AS})
  (l h:H.handle) (op:N.named n{op == P.ExtractNode n l h}) (a b:K.stored) :
  Lemma (requires S.key s l == Some a /\ S.key s h == Some b)
    (ensures Prov.expected pr s (P.address op) == Some (stored (M.extract pr a.value b.value) (a.honest || b.honest))) =
  assert (P.address op == H.Extract n l h)

private let expand (pr:C.primitives) (s:DB.state) (n:Atlas.KeySchedule.Constants.derived_name)
  (h:H.handle) (args:bytes) (op:N.named n{op == P.ExpandNode n h args}) (a:K.stored) :
  Lemma (requires S.key s h == Some a)
    (ensures Prov.expected pr s (P.address op) == Some (stored (M.derive pr n a.value args) a.honest)) =
  assert (P.address op == H.Expand n (Atlas.KeySchedule.Encoding.from_bytes (Atlas.KeySchedule.Constants.label n)) h args)

private let rec allowed (parse:TLS.Check.transcript) (ops:list P.legal_operation) : prop =
  match ops with | [] -> True | op::tl -> P.authorized parse op /\ allowed parse tl

private let rec all_allowed (parse:TLS.Check.transcript) (ops:list P.legal_operation) :
  Lemma (requires forall op. FStar.List.Tot.mem op ops ==> P.authorized parse op)
    (ensures allowed parse ops) (decreases ops) =
  match ops with | [] -> () | _::tl -> all_allowed parse tl

#push-options "--fuel 10 --ifuel 0"
private let authorized (parse:TLS.Check.transcript) (x y:nat) (hello:bytes) (fin:bytes{N.compatible parse x y hello fin})
  (r:N.nodes{N.layout x y hello fin r}) :
  Lemma (P.authorized parse r.early /\ P.authorized parse r.early_salt /\ P.authorized parse r.handshake /\
    P.authorized parse r.handshake_salt /\ P.authorized parse r.master /\ P.authorized parse r.client_handshake /\
    P.authorized parse r.server_handshake /\ P.authorized parse r.client_application /\ P.authorized parse r.server_application) =
  N.authorized parse x y hello fin r; all_allowed parse (N.commands r);
  assert (allowed parse [r.early;r.early_salt;r.handshake;r.handshake_salt;r.master;r.client_handshake;r.server_handshake;
    r.client_application;r.server_application])
#pop-options

let run (pr:C.primitives) (parse:TLS.Check.transcript) (dh:Core.dh) (s:DB.state) (ops:list P.legal_operation) =
  E.run (P.program ops) (P.checked_handler pr parse dh) s

[@@"opaque_to_smt"]
private let advance (pr:C.primitives) (parse:TLS.Check.transcript) (dh:Core.dh) (op:P.legal_operation)
  (k:K.stored) (rest:list P.legal_operation)
  (s:DB.state{S.valid pr s /\ P.authorized parse op /\ Prov.expected pr s (P.address op) == Some k}) :
  Tot (u:DB.state{Ext.extends s u /\ u.exponents == s.exponents /\ u.stores TLS.Types.DH == s.stores TLS.Types.DH /\ S.valid pr u /\ S.key u (P.address op) == Some k /\
    run pr parse dh s (op::rest) == run pr parse dh u rest}) =
  let u = step pr parse dh s op k in cons pr parse dh s u op rest; u

[@@"opaque_to_smt"]
private let early (pr:C.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (x y:nat) (hello:bytes) (r:N.nodes{N.layout x y hello hello r})
  (s:DB.state{S.valid pr s /\ Root.roots s /\ P.authorized parse r.early /\ P.authorized parse r.early_salt})
  (rest:list P.legal_operation) :
  Tot (u:DB.state{S.valid pr u /\ Ext.extends s u /\ u.exponents == s.exponents /\ u.stores TLS.Types.DH == s.stores TLS.Types.DH /\
    run pr parse dh s (r.early::r.early_salt::rest) == run pr parse dh u rest /\
    S.key u (P.address r.early_salt) == Some (stored (M.derive pr ESALT (M.extract pr [false] (TLS.Secrets.zeros 256)) []) false)}) =
  let zero = stored (TLS.Secrets.zeros 256) false in
  let e = stored (M.extract pr [false] zero.value) false in
  extract pr s ES H.ZeroSalt (H.NoPSK SHA256) r.early (stored [false] false) zero;
  let a = advance pr parse dh r.early e (r.early_salt::rest) s in
  expand pr a ESALT (P.address r.early) [] r.early_salt e;
  let b = advance pr parse dh r.early_salt (stored (M.derive pr ESALT e.value []) false) rest a in
  Ext.transitive s a b; b

[@@"opaque_to_smt"]
private let middle (pr:C.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (x y:nat) (hello:bytes) (r:N.nodes{N.layout x y hello hello r})
  (salt:TLS.Secrets.secret) (shared:K.stored)
  (s:DB.state{S.valid pr s /\ P.authorized parse r.handshake /\ P.authorized parse r.handshake_salt /\
    S.key s (P.address r.early_salt) == Some (stored salt false) /\ S.key s (H.dh_handle x y) == Some shared})
  (rest:list P.legal_operation) :
  Tot (u:DB.state{S.valid pr u /\ Ext.extends s u /\ u.exponents == s.exponents /\ u.stores TLS.Types.DH == s.stores TLS.Types.DH /\
    run pr parse dh s (r.handshake::r.handshake_salt::rest) == run pr parse dh u rest /\
    S.key u (P.address r.handshake) == Some (stored (M.extract pr salt shared.value) shared.honest) /\
    S.key u (P.address r.handshake_salt) == Some (stored (M.derive pr HSALT (M.extract pr salt shared.value) []) shared.honest)}) =
  extract pr s HS (P.address r.early_salt) (H.dh_handle x y) r.handshake (stored salt false) shared;
  let k = stored (M.extract pr salt shared.value) shared.honest in
  let a = advance pr parse dh r.handshake k (r.handshake_salt::rest) s in
  expand pr a HSALT (P.address r.handshake) [] r.handshake_salt k;
  let b = advance pr parse dh r.handshake_salt (stored (M.derive pr HSALT k.value []) k.honest) rest a in
  keep a b (P.address r.handshake) k; Ext.transitive s a b; b

[@@"opaque_to_smt"]
private let traffic (pr:C.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (x y:nat) (hello:bytes) (r:N.nodes{N.layout x y hello hello r}) (k:K.stored)
  (s:DB.state{S.valid pr s /\ P.authorized parse r.client_handshake /\ P.authorized parse r.server_handshake /\
    S.key s (P.address r.handshake) == Some k}) :
  Tot (u:DB.state{S.valid pr u /\ Ext.extends s u /\ u.exponents == s.exponents /\ u.stores TLS.Types.DH == s.stores TLS.Types.DH /\
    run pr parse dh s [r.client_handshake;r.server_handshake] == D.Return (E.Normal ((),u)) /\
    S.key u (P.address r.client_handshake) == Some (stored (M.derive pr CHT k.value hello) k.honest) /\
    S.key u (P.address r.server_handshake) == Some (stored (M.derive pr SHT k.value hello) k.honest)}) =
  let c = stored (M.derive pr CHT k.value hello) k.honest in
  expand pr s CHT (P.address r.handshake) hello r.client_handshake k;
  let a = advance pr parse dh r.client_handshake c [r.server_handshake] s in
  keep s a (P.address r.handshake) k;
  expand pr a SHT (P.address r.handshake) hello r.server_handshake k;
  let b = advance pr parse dh r.server_handshake (stored (M.derive pr SHT k.value hello) k.honest) [] a in
  keep a b (P.address r.client_handshake) c; Ext.transitive s a b; b

let handshake (pr:C.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (x y:nat) (hello:bytes{N.compatible parse x y hello hello}) (v:TLS.Secrets.secret) (honest:bool)
  (r:N.nodes{N.layout x y hello hello r})
  (s:DB.state{S.valid pr s /\ Root.roots s /\ S.key s (H.dh_handle x y) == Some (stored v honest)}) :
  Tot (u:DB.state{let m = M.no_psk pr v hello hello in
    run pr parse dh s (A.handshake_commands r) == D.Return (E.Normal ((),u)) /\
    S.valid pr u /\ Ext.extends s u /\ u.exponents == s.exponents /\ u.stores TLS.Types.DH == s.stores TLS.Types.DH /\
    S.key u (P.address r.master) == Some (stored m.master honest) /\
    S.key u (P.address r.client_handshake) == Some (stored m.client_handshake honest) /\
    S.key u (P.address r.server_handshake) == Some (stored m.server_handshake honest)}) =
  let m = M.no_psk pr v hello hello in let zero = stored (TLS.Secrets.zeros 256) false in
  authorized parse x y hello hello r;
  let tail = [r.client_handshake;r.server_handshake] in
  let a = early pr parse dh x y hello r s (r.handshake::r.handshake_salt::r.master::tail) in
  keep s a (H.dh_handle x y) (stored v honest);
  let b = middle pr parse dh x y hello r m.early_salt (stored v honest) a (r.master::tail) in
  Ext.transitive s a b; keep s b (H.ZeroIKM SHA256) zero;
  extract pr b AS (P.address r.handshake_salt) (H.ZeroIKM SHA256) r.master (stored m.handshake_salt honest) zero;
  let c = advance pr parse dh r.master (stored m.master honest) tail b in
  keep b c (P.address r.handshake) (stored m.handshake honest);
  let u = traffic pr parse dh x y hello r (stored m.handshake honest) c in
  keep c u (P.address r.master) (stored m.master honest);
  Ext.transitive s b c; Ext.transitive s c u; u

// No exponent or hypothetical single-session prefix is needed at Finished.
// The master is framed across interleaving; either output row may already exist.
let application (pr:C.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (x y:nat) (hello:bytes) (fin:bytes{N.compatible parse x y hello fin}) (r:N.nodes{N.layout x y hello fin r})
  (master:K.stored) (s:DB.state{S.valid pr s /\ S.key s (P.address r.master) == Some master}) :
  Tot (u:DB.state{run pr parse dh s (A.application_commands r) == D.Return (E.Normal ((),u)) /\
    S.valid pr u /\ Ext.extends s u /\ u.exponents == s.exponents /\ u.stores TLS.Types.DH == s.stores TLS.Types.DH /\
    S.key u (P.address r.client_application) == Some (stored (M.derive pr CAT master.value fin) master.honest) /\
    S.key u (P.address r.server_application) == Some (stored (M.derive pr SAT master.value fin) master.honest)}) =
  authorized parse x y hello fin r;
  expand pr s CAT (P.address r.master) fin r.client_application master;
  let c = stored (M.derive pr CAT master.value fin) master.honest in
  let a = advance pr parse dh r.client_application c [r.server_application] s in
  keep s a (P.address r.master) master;
  expand pr a SAT (P.address r.master) fin r.server_application master;
  let u = advance pr parse dh r.server_application (stored (M.derive pr SAT master.value fin) master.honest) [] a in
  keep a u (P.address r.client_application) c; Ext.transitive s a u; u
