module Atlas.KeySchedule.ActivePairHybridHandshakeKeys

(* The hybrid twin of [ActivePairHandshakeKeys]: after the focused hybrid
   Generate/Generate/Combine ([ActiveFocusedHybridDH]), the no-PSK handshake
   schedule rooted at [dh_handle client response] is installed from the
   client's Core secret [DH.client_secret] (= the encoding of the client's
   64-byte hybrid secret K || X), and both endpoints' handshake traffic
   keys are the Core outputs.  On correct ML-KEM coins the server's secret
   is the same ([HDX.agreement]), so the server's real schedule is the same
   material; otherwise the endpoints disagree (the δ event). *)

open FStar.Real
module A = Atlas.KeySchedule.Adaptive
module Exec = Atlas.KeySchedule.AdaptiveExecution
module F = Atlas.KeySchedule.ActiveFocusedHybridDH
module HDX = Atlas.KeySchedule.HybridDHExecution
module Start = Atlas.KeySchedule.HybridStartShare
module DH = Atlas.KeySchedule.DH
module MDH = Atlas.KeySchedule.MultiDH
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module Enc = Atlas.KeySchedule.Encoding
module EA = Atlas.KeySchedule.EncodingAppend
module N = Atlas.KeySchedule.NoPSKExecution
module NA = Atlas.KeySchedule.NoPSKExecutionAny
module Mat = Atlas.KeySchedule.Derivations
module Plan = Atlas.KeySchedule.Plan
module Core = TLS.Core
module B = TLS.Components
module KS = TLS.Store
module C = TLS13.Crypto.Spec
module KX = TLS13.Crypto.Kex.Spec
module HS = TLS13.Crypto.Hybrid.Spec
module O = SSProve.Oracle
module S = SSProve.Stopped
module D = SSProve.Distribution
module L = FStar.List.Tot
module J = TLS.MappingCorrespondence
module TB = TLS13.Bytes
module H = TLS.Handles
module Link = Atlas.KeySchedule.CoreLink
module MA = Atlas.KeySchedule.DerivationsAny
module R = Atlas.KeySchedule.Primitives

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

type resume (r:Type0) = r -> A.answer -> A.answer -> A.code

let read (#r:Type0) (nodes:N.nodes) (out:r) (k:resume r) (_:unit) : A.code =
  A.outputs (Plan.address nodes.client_handshake) (Plan.address nodes.server_handshake) (k out)

let keys (#r:Type0) (client server:nat) (bytes:TLS.Types.bytes) (out:r) (k:resume r) : A.code =
  let nodes = N.make_nodes client server bytes [] in
  O.bind (Plan.program (A.handshake_commands nodes)) (read nodes out k)

(* The Core secret is the encoding of the client's 64-byte secret. *)
let client_value (f:X.functions{X.realizes f}) (csk:K.client_private) (server:K.server_share)
  : Lemma (match KX.kex_client_shared C.KexX25519MLKEM768 csk server with
           | Some w -> TB.length w == 64 /\ DH.client_secret f f.X.kem csk server == Enc.encode w
           | None -> True)
  = let client = f.X.kem.K.client_public csk in
    Start.client_combine f false csk client server;
    MDH.client_combine f f.X.kem false csk client server;
    match KX.kex_client_shared C.KexX25519MLKEM768 csk server with
    | None -> ()
    | Some w ->
      KX.lemma_kex_shared_len C.KexX25519MLKEM768 csk server;
      EA.encode_halves w 32

let roots_from_keys (s:B.state) (x y:nat) (shared:TLS.Secrets.secret)
  : Lemma
      (requires
        (s.B.stores TLS.Types.PSK).KS.keys (H.NoPSK TLS.Types.SHA256) == Some {KS.value=TLS.Secrets.zeros 256; KS.honest=false} /\
        (s.B.stores TLS.Types.ZERO_SALT).KS.keys H.ZeroSalt == Some {KS.value=[false]; KS.honest=false} /\
        (s.B.stores TLS.Types.ZERO_IKM).KS.keys (H.ZeroIKM TLS.Types.SHA256) == Some {KS.value=TLS.Secrets.zeros 256; KS.honest=false} /\
        (s.B.stores TLS.Types.DH).KS.keys (H.dh_handle x y) == Some {KS.value=shared; KS.honest=true})
      (ensures Link.roots s (H.dh_handle x y) {KS.value=shared; KS.honest=true}) =
  assert (H.name_of (H.dh_handle x y) == TLS.Types.DH)

(* The pair state roots a fresh no-PSK schedule at the Combine handle. *)
let initialized (p:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (pq:bool) (s0:B.state)
  (csk:K.client_private) (ssk:K.server_private) (server:K.server_share)
  : Lemma
      (requires HDX.clean s0 /\ KX.kex_server_share C.KexX25519MLKEM768 ssk (f.X.kem.K.client_public csk) == Some server)
      (ensures NA.initial_any (HDX.pair_combined_at s0 f csk ssk server)
        (HDX.client_pub f csk) (HDX.response f csk server) (DH.client_secret f f.X.kem csk server))
  = let next = HDX.pair_combined_at s0 f csk ssk server in
    HDX.combine_initialized_at s0 p f pq csk ssk server;
    let frame (n:TLS.Types.name) : Lemma
      (n <> TLS.Types.DH ==> next.B.stores n == B.initial.B.stores n) =
      assert (n <> TLS.Types.DH ==>
        (HDX.pair_combined_at s0 f csk ssk server).B.stores n == B.initial.B.stores n)
        by (FStar.Tactics.norm [delta_only [`%HDX.pair_combined_at; `%HDX.pair_written_at;
              `%HDX.written_initiator; `%J.write_exponent; `%B.replace];
              iota; zeta]; FStar.Tactics.smt ()) in
    FStar.Classical.forall_intro frame;
    let empty (n:TLS.Types.name) : Lemma (N.schedule_name n ==> next.B.stores n == KS.empty n) =
      if N.schedule_name n then (
        assert (B.initial.B.stores n == KS.empty n)
          by (FStar.Tactics.norm [delta_only [`%B.initial; `%B.initial_store]; iota; zeta];
              FStar.Tactics.smt ())) in
    FStar.Classical.forall_intro empty;
    assert ((B.initial.B.stores TLS.Types.PSK).KS.keys (TLS.Handles.NoPSK TLS.Types.SHA256) ==
      Some {KS.value=TLS.Secrets.zeros 256; KS.honest=false} /\
      (B.initial.B.stores TLS.Types.ZERO_SALT).KS.keys TLS.Handles.ZeroSalt == Some {KS.value=[false]; KS.honest=false} /\
      (B.initial.B.stores TLS.Types.ZERO_IKM).KS.keys (TLS.Handles.ZeroIKM TLS.Types.SHA256) ==
      Some {KS.value=TLS.Secrets.zeros 256; KS.honest=false})
      by (FStar.Tactics.norm [delta_only [`%B.initial; `%B.initial_store; `%B.seed]; iota; zeta];
          FStar.Tactics.smt ());
    frame TLS.Types.PSK;
    frame TLS.Types.ZERO_SALT;
    frame TLS.Types.ZERO_IKM;
    roots_from_keys next (HDX.client_pub f csk) (HDX.response f csk server)
      (DH.client_secret f f.X.kem csk server)

(* Running the handshake schedule and reading both handshake traffic keys. *)
let installed (#r:Type0) (p:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (pq:bool)
  (parse:TLS.Check.transcript) (s0:B.state) (csk:K.client_private) (ssk:K.server_private) (server:K.server_share)
  (t:TLS.Types.bytes) (out:r) (k:resume r) (test:S.result (bool & B.state) -> Tot real) :
  Lemma (requires HDX.clean s0 /\ KX.kex_server_share C.KexX25519MLKEM768 ssk (f.X.kem.K.client_public csk) == Some server /\
      N.compatible parse (HDX.client_pub f csk) (HDX.response f csk server) t t)
    (ensures (let u = HDX.client_pub f csk in let v = HDX.response f csk server in
      let s = HDX.pair_combined_at s0 f csk ssk server in
      let m = Mat.no_psk p (DH.client_secret f f.X.kem csk server) t t in
      let rn = N.make_nodes u v t t in let middle = Plan.finish p s (N.handshake_witnesses rn m) in
      D.expect (S.run (keys u v t out k) (F.step p f pq parse) s) test ==
      D.expect (S.run (k out (Exec.answer (Plan.address rn.client_handshake) {KS.value=m.client_handshake;honest=true})
        (Exec.answer (Plan.address rn.server_handshake) {KS.value=m.server_handshake;honest=true}))
        (F.step p f pq parse) middle) test)) =
  let u = HDX.client_pub f csk in let v = HDX.response f csk server in
  let s = HDX.pair_combined_at s0 f csk ssk server in
  let ss = DH.client_secret f f.X.kem csk server in let m = Mat.no_psk p ss t t in
  let rn = N.make_nodes u v t t in let old = N.make_nodes u v t [] in let es = N.handshake_witnesses rn m in
  let dh = Start.record f pq in
  initialized p f pq s0 csk ssk server; NA.materialized_any p s u v ss t t rn; N.authorized parse u v t t rn;
  N.commands_match rn m;
  Exec.shapes u v t t old rn m;
  FStar.List.Tot.Properties.append_mem_forall es (N.application_witnesses rn m);
  let each (e:Plan.entry) : Lemma (L.mem e es ==> Plan.authorized parse e.Plan.operation) =
    if L.mem e es then Plan.operation_member e (N.witnesses rn m) in
  FStar.Classical.forall_intro each;
  Exec.outputs p parse dh (Plan.finish p s es) (Plan.address old.N.client_handshake) (Plan.address old.N.server_handshake)
    {KS.value=m.Mat.client_handshake;honest=true} {KS.value=m.Mat.server_handshake;honest=true} (k out);
  assert (F.step p f pq parse == Plan.checked_handler p parse dh);
  Exec.plan_then p parse dh s es (A.handshake_commands old) (read old out k) test

(* Combine then the schedule, from the written pair state. *)
let combined (#r:Type0) (client server:nat) (t:TLS.Types.bytes) (out:r) (k:resume r) (_:TLS.Handles.handle) : A.code =
  keys client server t out k

let route (#r:Type0) (client server:nat) (t:TLS.Types.bytes) (out:r) (k:resume r) : A.code =
  O.Call (Core.Combine client server) (combined client server t out k)

let route_real (#r:Type0) (p:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (pq:bool)
  (parse:TLS.Check.transcript) (s0:B.state) (csk:K.client_private) (ssk:K.server_private) (server:K.server_share)
  (t:TLS.Types.bytes) (out:r) (k:resume r) (test:S.result (bool & B.state) -> Tot real) :
  Lemma (requires HDX.clean s0 /\ KX.kex_server_share C.KexX25519MLKEM768 ssk (f.X.kem.K.client_public csk) == Some server /\
      N.compatible parse (HDX.client_pub f csk) (HDX.response f csk server) t t)
    (ensures (let u = HDX.client_pub f csk in let v = HDX.response f csk server in
      let pre = HDX.pair_written_at s0 f csk ssk server in
      let m = Mat.no_psk p (DH.client_secret f f.X.kem csk server) t t in
      let rn = N.make_nodes u v t t in
      D.expect (S.run (route u v t out k) (F.step p f pq parse) pre) test ==
      D.expect (S.run (k out (Exec.answer (Plan.address rn.client_handshake) {KS.value=m.client_handshake;honest=true})
        (Exec.answer (Plan.address rn.server_handshake) {KS.value=m.server_handshake;honest=true}))
        (F.step p f pq parse) (Plan.finish p (HDX.pair_combined_at s0 f csk ssk server) (N.handshake_witnesses rn m))) test)) =
  let u = HDX.client_pub f csk in let v = HDX.response f csk server in
  let pre = HDX.pair_written_at s0 f csk ssk server in let op = Core.Combine u v in
  HDX.combine_initialized_at s0 p f pq csk ssk server;
  S.run_invoke op (Plan.handler p (Start.record f pq)) pre;
  S.call_normal #Core.request #bool #B.state #Core.response op (combined u v t out k)
    (F.step p f pq parse) pre (HDX.pair_combined_at s0 f csk ssk server) (TLS.Handles.dh_handle u v);
  installed p f pq parse s0 csk ssk server t out k test

(* The material matches the client's real key schedule on its 64-byte
   secret, and, on correct coins,
   the server's real shared secret is the same. *)
let client_material (limit:nat) (p:TLS.Crypto.primitives{R.agrees limit p})
  (f:X.functions{X.realizes f}) (csk:K.client_private) (server:K.server_share)
  (hello:TB.bytes{TB.length hello <= limit}) (finished:TB.bytes{TB.length finished <= limit})
  : Lemma (match KX.kex_client_shared C.KexX25519MLKEM768 csk server with
      | Some w -> Mat.no_psk p (DH.client_secret f f.X.kem csk server) (Enc.from_bytes hello) (Enc.from_bytes finished) ==
          MA.atlas_any w hello finished
      | None -> True)
  = client_value f csk server;
    match KX.kex_client_shared C.KexX25519MLKEM768 csk server with
    | None -> ()
    | Some w -> MA.correspondence_any limit p w hello finished

let server_agrees (f:X.functions{X.realizes f}) (csk:K.client_private) (ssk:K.server_private)
  : Lemma
      (requires HS.mlkem768_correct_coins (HS.client_d csk) (HS.client_z csk) (HS.server_m ssk))
      (ensures (let client = f.X.kem.K.client_public csk in
        match f.X.kem.K.respond ssk client with
        | None -> False
        | Some server ->
          f.X.kem.K.client_shared csk server == f.X.kem.K.server_shared ssk client))
  = K.agrees f.X.kem csk ssk

(* The δ coupling on the server side: off the bad event
   ([HybridPairDelta.pair_bad]), the Core material (rooted at the client's
   secret) is the server's real key schedule on its own 64-byte secret. *)
let server_value (f:X.functions{X.realizes f}) (ssk:K.server_private) (client:K.client_share)
  : Lemma (match KX.kex_server_shared C.KexX25519MLKEM768 ssk client with
           | Some w -> TB.length w == 64 /\ DH.server_secret f f.X.kem ssk client == Enc.encode w
           | None -> True)
  = MDH.server_halves f f.X.kem ssk client;
    match f.X.kem.K.server_shared ssk client with
    | None -> ()
    | Some w -> EA.encode_halves w 32

let server_material (limit:nat) (p:TLS.Crypto.primitives{R.agrees limit p})
  (f:X.functions{X.realizes f}) (csk:K.client_private) (ssk:K.server_private)
  (hello:TB.bytes{TB.length hello <= limit}) (finished:TB.bytes{TB.length finished <= limit})
  : Lemma (requires not (Atlas.KeySchedule.HybridPairDelta.pair_bad f csk ssk))
      (ensures (let client = f.X.kem.K.client_public csk in
        match f.X.kem.K.respond ssk client, KX.kex_server_shared C.KexX25519MLKEM768 ssk client with
        | Some server, Some w ->
          Mat.no_psk p (DH.client_secret f f.X.kem csk server) (Enc.from_bytes hello) (Enc.from_bytes finished) ==
            MA.atlas_any w hello finished
        | _ -> True))
  = let client = f.X.kem.K.client_public csk in
    server_value f ssk client;
    match f.X.kem.K.respond ssk client, KX.kex_server_shared C.KexX25519MLKEM768 ssk client with
    | Some server, Some w -> MA.correspondence_any limit p w hello finished
    | _ -> ()
