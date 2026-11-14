module Atlas.KeySchedule.NoPSKExecution

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module P = TLS.Provenance
module E = SSProve.Stopped
module O = SSProve.Oracle
module L = FStar.List.Tot
module Plan = Atlas.KeySchedule.Plan
module Material = Atlas.KeySchedule.Derivations
module Link = Atlas.KeySchedule.CoreLink
module Execution = Atlas.KeySchedule.DerivationExecution
module N = Atlas.KeySchedule.Constants
module Encoding = Atlas.KeySchedule.Encoding
module DH = Atlas.KeySchedule.DH
module DHExecution = Atlas.KeySchedule.DHExecution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let make_nodes x y hello finished =
  let early:named ES = Plan.ExtractNode ES H.ZeroSalt (H.NoPSK SHA256) in
  let early_salt:named ESALT = Plan.ExpandNode ESALT (Plan.address early) [] in
  let handshake:named HS = Plan.ExtractNode HS (Plan.address early_salt) (H.dh_handle x y) in
  let handshake_salt:named HSALT = Plan.ExpandNode HSALT (Plan.address handshake) [] in
  let master:named AS = Plan.ExtractNode AS (Plan.address handshake_salt) (H.ZeroIKM SHA256) in
  let client_handshake:named CHT = Plan.ExpandNode CHT (Plan.address handshake) hello in
  let server_handshake:named SHT = Plan.ExpandNode SHT (Plan.address handshake) hello in
  let client_application:named CAT = Plan.ExpandNode CAT (Plan.address master) finished in
  let server_application:named SAT = Plan.ExpandNode SAT (Plan.address master) finished in
  {early; early_salt; handshake; handshake_salt; master;
   client_handshake; server_handshake; client_application; server_application}

let commands_match r m =
  assert (Plan.operations (witnesses r m) == commands r)
    by (FStar.Tactics.norm [delta_only [`%Plan.operations; `%witnesses; `%commands;
          `%FStar.List.Tot.Base.map]; iota; zeta]; FStar.Tactics.smt ())

let bounded r =
  Plan.bounded (commands r);
  assert (L.length (commands r) == 9)
    by (FStar.Tactics.norm [delta_only [`%commands; `%FStar.List.Tot.Base.length]; iota; zeta];
        FStar.Tactics.smt ())

#push-options "--fuel 10 --ifuel 0"
let command_member (r:nodes) (op:Plan.legal_operation)
  : Lemma
      (L.mem op (commands r) <==>
        op == r.early \/ op == r.early_salt \/ op == r.handshake \/ op == r.handshake_salt \/
        op == r.master \/ op == r.client_handshake \/ op == r.server_handshake \/
        op == r.client_application \/ op == r.server_application) = ()
#pop-options

let authorized parse x y hello finished r =
  let root = Check.no_psk_root SHA256 in
  let dh = H.dh_handle x y in
  assert (Plan.address r.early == root);
  assert (Check.early_secret (Plan.address r.early) == Some root);
  assert (Check.early_secret (Plan.address r.early_salt) == Some root);
  assert (Check.early_secret (Plan.address r.handshake) == Some root);
  assert (Check.dh_handle (Plan.address r.handshake) == Some dh);
  assert (Check.early_secret (Plan.address r.handshake_salt) == Some root /\
    Check.dh_handle (Plan.address r.handshake_salt) == Some dh);
  assert (Check.early_secret (Plan.address r.master) == Some root /\
    Check.dh_handle (Plan.address r.master) == Some dh);
  assert (Check.check parse CHT (Plan.address r.handshake) false hello == O.Ret () /\
    Check.check parse SHT (Plan.address r.handshake) false hello == O.Ret () /\
    Check.check parse CAT (Plan.address r.master) false finished == O.Ret () /\
    Check.check parse SAT (Plan.address r.master) false finished == O.Ret ());
  let each (op:Plan.legal_operation) : Lemma
    (L.mem op (commands r) ==> Plan.authorized parse op) =
    command_member r op in
  FStar.Classical.forall_intro each

let roots_from_keys (s:B.state) (x y:nat) (shared:SSProve.Word.word 256)
  : Lemma
      (requires
        (s.stores PSK).keys (H.NoPSK SHA256) == Some {K.value=TLS.Secrets.zeros 256; K.honest=false} /\
        (s.stores ZERO_SALT).keys H.ZeroSalt == Some {K.value=[false]; K.honest=false} /\
        (s.stores ZERO_IKM).keys (H.ZeroIKM SHA256) == Some {K.value=TLS.Secrets.zeros 256; K.honest=false} /\
        (s.stores TLS.Types.DH).keys (H.dh_handle x y) == Some {K.value=shared; K.honest=true})
      (ensures Link.roots s (H.dh_handle x y) {K.value=shared; K.honest=true}) =
  assert (H.name_of (H.dh_handle x y) == TLS.Types.DH)

let initialized p f client server =
  let next = DHExecution.combined f client server in
  DHExecution.combine_initialized p f client server;
  let frame (n:name) : Lemma
    (n <> TLS.Types.DH ==> next.stores n == B.initial.stores n) =
    assert (n <> TLS.Types.DH ==>
      (DHExecution.combined f client server).stores n == B.initial.stores n)
      by (FStar.Tactics.norm [delta_only [`%DHExecution.combined; `%DHExecution.written; `%B.replace];
            iota; zeta]; FStar.Tactics.smt ()) in
  FStar.Classical.forall_intro frame;
  let empty (n:name) : Lemma (schedule_name n ==> next.stores n == K.empty n) =
    if schedule_name n then (
      assert (B.initial.stores n == K.empty n)
        by (FStar.Tactics.norm [delta_only [`%B.initial; `%B.initial_store]; iota; zeta];
            FStar.Tactics.smt ())) in
  FStar.Classical.forall_intro empty;
  assert ((B.initial.stores PSK).keys (H.NoPSK SHA256) ==
    Some {K.value=TLS.Secrets.zeros 256; K.honest=false} /\
    (B.initial.stores ZERO_SALT).keys H.ZeroSalt == Some {K.value=[false]; K.honest=false} /\
    (B.initial.stores ZERO_IKM).keys (H.ZeroIKM SHA256) ==
    Some {K.value=TLS.Secrets.zeros 256; K.honest=false})
    by (FStar.Tactics.norm [delta_only [`%B.initial; `%B.initial_store; `%B.seed]; iota; zeta];
        FStar.Tactics.smt ());
  frame PSK;
  frame ZERO_SALT;
  frame ZERO_IKM;
  roots_from_keys next (DH.encode (f.public client)) (DH.encode (f.public server))
    (DH.shared f (DH.encode client) (DH.encode (f.public server)))

let extract_expected (p:C.primitives) (s:B.state) (n:name{n == ES \/ n == HS \/ n == AS})
  (left right:H.handle) (op:named n{op == Plan.ExtractNode n left right})
  (salt ikm:K.stored)
  : Lemma
      (requires (s.stores (H.name_of left)).keys left == Some salt /\
        (s.stores (H.name_of right)).keys right == Some ikm)
      (ensures P.expected p s (Plan.address op) ==
        Some {K.value=Material.extract p salt.value ikm.value; K.honest=salt.honest || ikm.honest}) =
  assert (Plan.address op == H.Extract n left right)

let expand_expected (p:C.primitives) (s:B.state) (n:N.derived_name)
  (parent:H.handle) (args:bytes) (op:named n{op == Plan.ExpandNode n parent args})
  (key:K.stored)
  : Lemma
      (requires (s.stores (H.name_of parent)).keys parent == Some key)
      (ensures P.expected p s (Plan.address op) ==
        Some {K.value=Material.derive p n key.value args; K.honest=key.honest}) =
  assert (Plan.address op == H.Expand n (Encoding.from_bytes (N.label n)) parent args)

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

let materialized p s x y shared hello finished r =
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
  assert (witnesses r m == [e0;e1;e2;e3;e4;e5;e6;e7;e8])
    by (FStar.Tactics.norm [delta_only [`%witnesses]; iota; zeta]; FStar.Tactics.smt ());
  assert (Plan.finish p s (witnesses r m) == s9)
    by (FStar.Tactics.norm [delta_only [`%witnesses; `%Plan.finish]; iota; zeta];
        FStar.Tactics.smt ());
  assert (witnesses r m == L.append (handshake_witnesses r m) (application_witnesses r m))
    by (FStar.Tactics.norm [delta_only [`%witnesses; `%handshake_witnesses;
          `%application_witnesses; `%L.splitAt; `%L.append; `%fst; `%snd]; iota; zeta; primops]);
  Plan.split p s (handshake_witnesses r m) (application_witnesses r m);
  assert (Plan.finish p s (handshake_witnesses r m) == s7)
    by (FStar.Tactics.norm [delta_only [`%handshake_witnesses; `%witnesses;
          `%L.splitAt; `%Plan.finish; `%fst]; iota; zeta; primops]; FStar.Tactics.smt ());
  assert (phases_ready p s r m);
  assert (Link.ready s9 (rows r m))
    by (FStar.Tactics.norm [delta_only [`%Link.ready; `%rows; `%row]; iota; zeta];
        FStar.Tactics.smt ());
  assert (Link.layout (H.dh_handle x y) hello finished (rows r m))
    by (FStar.Tactics.norm [delta_only [`%Link.layout; `%rows; `%row; `%Link.expansion];
          iota; zeta]; FStar.Tactics.smt ())

let execution p dh s x y shared hello finished r test =
  materialized p s x y shared hello finished r;
  let es = witnesses r (Material.no_psk p shared hello finished) in
  commands_match r (Material.no_psk p shared hello finished);
  Plan.linked p dh s es test

let checked_execution p parse dh s x y shared hello finished r test =
  materialized p s x y shared hello finished r;
  authorized parse x y hello finished r;
  let es = witnesses r (Material.no_psk p shared hello finished) in
  commands_match r (Material.no_psk p shared hello finished);
  let each (e:Plan.entry) : Lemma (L.mem e es ==> Plan.authorized parse e.operation) =
    if L.mem e es then Plan.operation_member e es in
  FStar.Classical.forall_intro each;
  Plan.linked_checked p parse dh s es test
