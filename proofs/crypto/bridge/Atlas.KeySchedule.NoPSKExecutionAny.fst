module Atlas.KeySchedule.NoPSKExecutionAny

(* [NoPSKExecution.materialized] for a DH input of any width: the 512-bit
   X25519MLKEM768 secret (K || X) installs the same no-PSK schedule.  The
   proof is that of [NoPSKExecution.materialized], which never uses the
   width of the DH value. *)

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module S = TLS.Secrets
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module L = FStar.List.Tot
module P = TLS.Provenance
module Plan = Atlas.KeySchedule.Plan
module Material = Atlas.KeySchedule.Derivations
module Link = Atlas.KeySchedule.CoreLink
module Execution = Atlas.KeySchedule.DerivationExecution
module NC = Atlas.KeySchedule.Constants
module Encoding = Atlas.KeySchedule.Encoding
module N = Atlas.KeySchedule.NoPSKExecution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let initial_any (s:B.state) (x y:nat) (shared:S.secret) : prop =
  Link.roots s (H.dh_handle x y) {K.value=shared; K.honest=true} /\
  (forall n. N.schedule_name n ==> s.stores n == K.empty n)

let extract_expected (p:C.primitives) (s:B.state) (n:name{n == ES \/ n == HS \/ n == AS})
  (left right:H.handle) (op:N.named n{op == Plan.ExtractNode n left right})
  (salt ikm:K.stored)
  : Lemma
      (requires (s.stores (H.name_of left)).keys left == Some salt /\
        (s.stores (H.name_of right)).keys right == Some ikm)
      (ensures P.expected p s (Plan.address op) ==
        Some {K.value=Material.extract p salt.value ikm.value; K.honest=salt.honest || ikm.honest}) =
  assert (Plan.address op == H.Extract n left right)

let expand_expected (p:C.primitives) (s:B.state) (n:NC.derived_name)
  (parent:H.handle) (args:bytes) (op:N.named n{op == Plan.ExpandNode n parent args})
  (key:K.stored)
  : Lemma
      (requires (s.stores (H.name_of parent)).keys parent == Some key)
      (ensures P.expected p s (Plan.address op) ==
        Some {K.value=Material.derive p n key.value args; K.honest=key.honest}) =
  assert (Plan.address op == H.Expand n (Encoding.from_bytes (NC.label n)) parent args)

let remember (p:C.primitives) (s:B.state) (e:Plan.entry)
  : Lemma
      (requires P.expected p s (Plan.handle e) == Some e.key /\
        s.stores (H.name_of (Plan.handle e)) == K.empty (H.name_of (Plan.handle e)))
      (ensures
        Plan.ready p s [e] /\
        ((Plan.advance p s e).stores (H.name_of (Plan.handle e))).keys (Plan.handle e) == Some e.key /\
        Link.present (Plan.advance p s e) (H.name_of (Plan.handle e))
          {Log.source=Plan.handle e; Log.target=Plan.handle e; Log.honest=e.key.honest; Log.value=e.key.value} /\
        (forall other. other <> H.name_of (Plan.handle e) ==>
          (Plan.advance p s e).stores other == s.stores other)) =
  Execution.installed_row p s (Plan.handle e) e.key;
  let frame (other:name) : Lemma
    (other <> H.name_of (Plan.handle e) ==> (Plan.advance p s e).stores other == s.stores other) =
    if other <> H.name_of (Plan.handle e) then
      Execution.installed_frame p s (Plan.handle e) e.key other in
  FStar.Classical.forall_intro frame;
  Log.lookup_member (Plan.handle e) ((Plan.advance p s e).stores (H.name_of (Plan.handle e))).log.entries

let prepend_ready (p:C.primitives) (s:B.state) (e:Plan.entry) (rest:list Plan.entry)
  : Lemma
      (requires Plan.ready p s [e] /\ Plan.ready p (Plan.advance p s e) rest)
      (ensures Plan.ready p s (e::rest)) = ()

let materialized_any (p:C.primitives) (s:B.state) (x y:nat) (shared:S.secret)
  (hello finished:bytes) (r:N.nodes{N.layout x y hello finished r})
  : Lemma
      (requires initial_any s x y shared)
      (ensures
        (let m = Material.no_psk p shared hello finished in
         let es = N.witnesses r m in
         let next = Plan.finish p s es in
         Plan.ready p s es /\
         N.phases_ready p s r m /\
         Link.ready next (N.rows r m) /\
         Link.layout (H.dh_handle x y) hello finished (N.rows r m) /\
         Link.roots next (H.dh_handle x y) {K.value=shared; K.honest=true})) =
  let m = Material.no_psk p shared hello finished in
  let zero = {K.value=TLS.Secrets.zeros 256; K.honest=false} in
  let dhkey = {K.value=shared; K.honest=true} in
  let e0:Plan.entry = {operation=r.early; key={value=m.early; honest=false}} in
  let e1:Plan.entry = {operation=r.early_salt; key={value=m.early_salt; honest=false}} in
  let e2:Plan.entry = {operation=r.handshake; key={value=m.handshake; honest=true}} in
  let e3:Plan.entry = {operation=r.handshake_salt; key={value=m.handshake_salt; honest=true}} in
  let e4:Plan.entry = {operation=r.master; key={value=m.master; honest=true}} in
  let e5:Plan.entry = {operation=r.client_handshake; key={value=m.client_handshake; honest=true}} in
  let e6:Plan.entry = {operation=r.server_handshake; key={value=m.server_handshake; honest=true}} in
  let e7:Plan.entry = {operation=r.client_application; key={value=m.client_application; honest=true}} in
  let e8:Plan.entry = {operation=r.server_application; key={value=m.server_application; honest=true}} in
  extract_expected p s ES H.ZeroSalt (H.NoPSK SHA256) r.early {value=[false]; honest=false} zero;
  remember p s e0;
  let s1 = Plan.advance p s e0 in
  expand_expected p s1 ESALT (Plan.address r.early) [] r.early_salt e0.key;
  remember p s1 e1;
  let s2 = Plan.advance p s1 e1 in
  extract_expected p s2 HS (Plan.address r.early_salt) (H.dh_handle x y) r.handshake e1.key dhkey;
  remember p s2 e2;
  let s3 = Plan.advance p s2 e2 in
  expand_expected p s3 HSALT (Plan.address r.handshake) [] r.handshake_salt e2.key;
  remember p s3 e3;
  let s4 = Plan.advance p s3 e3 in
  extract_expected p s4 AS (Plan.address r.handshake_salt) (H.ZeroIKM SHA256) r.master e3.key zero;
  remember p s4 e4;
  let s5 = Plan.advance p s4 e4 in
  assert (s5.stores CHT == K.empty CHT /\ s5.stores SHT == K.empty SHT /\
    s5.stores CAT == K.empty CAT /\ s5.stores SAT == K.empty SAT);
  expand_expected p s5 CHT (Plan.address r.handshake) hello r.client_handshake e2.key;
  remember p s5 e5;
  let s6 = Plan.advance p s5 e5 in
  expand_expected p s6 SHT (Plan.address r.handshake) hello r.server_handshake e2.key;
  remember p s6 e6;
  let s7 = Plan.advance p s6 e6 in
  assert ((s7.stores CHT).keys (Plan.address r.client_handshake) == Some e5.key /\
    (s7.stores SHT).keys (Plan.address r.server_handshake) == Some e6.key);
  expand_expected p s7 CAT (Plan.address r.master) finished r.client_application e4.key;
  remember p s7 e7;
  let s8 = Plan.advance p s7 e7 in
  assert ((s8.stores CAT).keys (Plan.address r.client_application) == Some e7.key);
  expand_expected p s8 SAT (Plan.address r.master) finished r.server_application e4.key;
  remember p s8 e8;
  let s9 = Plan.advance p s8 e8 in
  Execution.installed_frame p s8 (Plan.handle e8) e8.key CAT;
  assert ((s9.stores CAT).keys (Plan.address r.client_application) == Some e7.key /\
    (s9.stores SAT).keys (Plan.address r.server_application) == Some e8.key);
  prepend_ready p s7 e7 [e8];
  prepend_ready p s6 e6 [e7;e8];
  prepend_ready p s5 e5 [e6;e7;e8];
  prepend_ready p s4 e4 [e5;e6;e7;e8];
  prepend_ready p s3 e3 [e4;e5;e6;e7;e8];
  prepend_ready p s2 e2 [e3;e4;e5;e6;e7;e8];
  prepend_ready p s1 e1 [e2;e3;e4;e5;e6;e7;e8];
  prepend_ready p s e0 [e1;e2;e3;e4;e5;e6;e7;e8];
  assert (N.witnesses r m == [e0;e1;e2;e3;e4;e5;e6;e7;e8])
    by (FStar.Tactics.norm [delta_only [`%N.witnesses]; iota; zeta]; FStar.Tactics.smt ());
  assert (Plan.finish p s (N.witnesses r m) == s9)
    by (FStar.Tactics.norm [delta_only [`%N.witnesses; `%Plan.finish]; iota; zeta];
        FStar.Tactics.smt ());
  assert (N.witnesses r m == L.append (N.handshake_witnesses r m) (N.application_witnesses r m))
    by (FStar.Tactics.norm [delta_only [`%N.witnesses; `%N.handshake_witnesses;
          `%N.application_witnesses; `%L.splitAt; `%L.append; `%fst; `%snd]; iota; zeta; primops]);
  Plan.split p s (N.handshake_witnesses r m) (N.application_witnesses r m);
  assert (Plan.finish p s (N.handshake_witnesses r m) == s7)
    by (FStar.Tactics.norm [delta_only [`%N.handshake_witnesses; `%N.witnesses;
          `%L.splitAt; `%Plan.finish; `%fst]; iota; zeta; primops]; FStar.Tactics.smt ());
  assert (N.phases_ready p s r m);
  assert (Link.ready s9 (N.rows r m))
    by (FStar.Tactics.norm [delta_only [`%Link.ready; `%N.rows; `%N.row]; iota; zeta];
        FStar.Tactics.smt ());
  assert (Link.layout (H.dh_handle x y) hello finished (N.rows r m))
    by (FStar.Tactics.norm [delta_only [`%Link.layout; `%N.rows; `%N.row; `%Link.expansion];
          iota; zeta]; FStar.Tactics.smt ())


let execution_any (p:C.primitives) (dh:Core.dh) (s:B.state) (x y:nat) (shared:S.secret)
  (hello finished:bytes) (r:N.nodes{N.layout x y hello finished r})
  (test:E.result (unit & B.state) -> Tot FStar.Real.real)
  : Lemma
      (requires initial_any s x y shared)
      (ensures D.expect
        (E.run (O.link (Plan.program (N.commands r)) (Core.implementation dh false 0))
          (B.step p Core.real_policy) s) test ==
        test (E.Normal ((),Plan.finish p s (N.witnesses r (Material.no_psk p shared hello finished))))) =
  materialized_any p s x y shared hello finished r;
  let es = N.witnesses r (Material.no_psk p shared hello finished) in
  N.commands_match r (Material.no_psk p shared hello finished);
  Plan.linked p dh s es test

(* The word-width schedule is an instance. *)
let initial_word (s:B.state) (x y:nat) (shared:SSProve.Word.word 256)
  : Lemma (N.initial s x y shared <==> initial_any s x y shared) = ()
