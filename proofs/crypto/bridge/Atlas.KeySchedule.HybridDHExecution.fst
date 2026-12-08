module Atlas.KeySchedule.HybridDHExecution

(* Execution of Core Generate(30 + client) on the components handler: the
   responder twin of [DHExecution.generate].  For any client share that is
   an honest Core initiator address, running [Core.generate] at the
   responder group of [DH.record f f.kem pq] samples a uniform 64-byte
   hybrid server key [sk], publishes the wire response
   [response_encode client server] (where [server] is the key_exchange the
   driver sends, [KX.kex_server_share]) and records exponent [encode sk];
   an invalid encapsulation key (respond = None) aborts. *)

open FStar.Real
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module KX = TLS13.Crypto.Kex.Spec
module P = TLS.Crypto
module Core = TLS.Core
module BC = TLS.Components
module D = SSProve.Distribution
module E = SSProve.Stopped
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module DH = Atlas.KeySchedule.DH
module Entropy = Atlas.KeySchedule.Entropy
module Start = Atlas.KeySchedule.HybridStartShare
module Share = Atlas.KeySchedule.HybridServerShare
module M = TLS.MappingSimulation
module J = TLS.MappingCorrespondence

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

(* The observed outcome for one sampled server key. *)
let responded (f:X.functions) (client:K.client_share) (s:BC.state)
  (test:E.result (nat & BC.state) -> Tot real) (sk:K.server_private) : real =
  match KX.kex_server_share C.KexX25519MLKEM768 sk client with
  | Some server ->
    let share = DH.response_encode client server in
    test (E.Normal (share,J.write_exponent s share (DH.encode_bytes sk)))
  | None -> 0.0R

let one (f:X.functions{X.realizes f}) (pq:bool) (client:K.client_share) (s:BC.state)
  (test:E.result (nat & BC.state) -> Tot real) (sk:K.server_private)
  : Lemma
      (requires DH.initiator_ok f (DH.encode_bytes client))
      (ensures D.expect (M.generate_result (Start.record f pq) (Share.responder client)
          (DH.encode_bytes sk) s) test == responded f client s test sk)
  = Share.core_generate f pq sk client

let generate_responder (p:P.primitives) (policy:BC.policy)
  (f:X.functions{X.realizes f}) (pq:bool) (client:K.client_share)
  (s:BC.state) (test:E.result (nat & BC.state) -> Tot real)
  : Lemma
      (requires DH.initiator_ok f (DH.encode_bytes client))
      (ensures
        D.expect (E.run (Core.generate (Start.record f pq) (Share.responder client))
          (BC.step p policy) s) test ==
        D.expect (Entropy.sample 64) (responded f client s test))
  = let dh = Start.record f pq in
    let g = Share.responder client in
    M.generate_expect p policy dh 0 g s test;
    Share.core_sampler f pq client;
    D.expect_bind (dh.Core.sample_exponent g)
      (fun e -> M.generate_result dh g e s) test;
    D.expect_map (Entropy.sample 64) (fun (b:B.bytes_of_len 64) -> DH.encode_bytes b)
      (fun e -> D.expect (M.generate_result dh g e s) test);
    FStar.Classical.forall_intro (FStar.Classical.move_requires (one f pq client s test));
    D.expect_ext (Entropy.sample 64)
      (fun sk -> D.expect (M.generate_result dh g (DH.encode_bytes sk) s) test)
      (responded f client s test)

(* ---------------------------------------------------------------------- *)
(* The responder's Combine(server share, client share).                       *)

module H = TLS.Handles
module KS = TLS.Store
module O = SSProve.Oracle
module MDH = Atlas.KeySchedule.MultiDH

let combine_last (d:Core.dh) (y x e:nat) (other:option nat)
  : O.code BC.request BC.response H.handle =
  O.invoke (BC.Set TLS.Types.DH None (H.dh_handle y x) (Some? other && d.Core.trusted y x)
    {KS.algorithm=None; KS.value=d.Core.shared e x})

let combine_read (d:Core.dh) (y x:nat) (exponent:option nat)
  : O.code BC.request BC.response H.handle =
  match exponent with
  | None -> O.Fail
  | Some e -> O.Call (BC.ReadExponent x) (combine_last d y x e)

(* With the responder exponent [encode sk] recorded at the response and the
   honest client's exponent recorded at its share, Core's Combine on the
   server side sets the trusted DH key [server_secret] at handle
   [dh_handle response client]. *)
let combine_responder (p:P.primitives) (policy:BC.policy)
  (f:X.functions{X.realizes f}) (pq:bool) (sk:K.server_private)
  (client:K.client_share) (server:K.server_share) (s:BC.state)
  : Lemma
      (requires
        DH.initiator_ok f (DH.encode_bytes client) /\
        KX.kex_server_share C.KexX25519MLKEM768 sk client == Some server /\
        s.BC.exponents (DH.response_encode client server) == Some (DH.encode_bytes sk) /\
        Some? (s.BC.exponents (DH.encode_bytes client)))
      (ensures (
        let y = DH.response_encode client server in
        let x = DH.encode_bytes client in
        E.run (Core.combine (Start.record f pq) y x) (BC.step p policy) s ==
        BC.step p policy
          (BC.Set TLS.Types.DH None (H.dh_handle y x) true
            {KS.algorithm=None; KS.value=DH.server_secret f f.X.kem sk client}) s))
  = let d = Start.record f pq in
    let y = DH.response_encode client server in
    let x = DH.encode_bytes client in
    Share.core_generate f pq sk client;
    Share.honest_server_normalized f sk client;
    MDH.pair_trusted f f.X.kem pq sk client server;
    Share.core_shared f pq sk client;
    assert (d.Core.group x == Share.responder client);
    assert (d.Core.group y == d.Core.group x);
    assert (d.Core.trusted y x == true);
    let q = BC.Set TLS.Types.DH None (H.dh_handle y x) true
      {KS.algorithm=None; KS.value=DH.server_secret f f.X.kem sk client} in
    let handler = BC.step p policy in
    let e = DH.encode_bytes sk in
    let ex = s.BC.exponents x in
    let inner = combine_read d y x in
    assert (Core.combine d y x ==
      (if d.Core.group y <> d.Core.group x then O.Fail
       else O.Call (BC.ReadExponent y) (combine_read d y x))) by (FStar.Tactics.trefl ());
    assert (handler (BC.ReadExponent y) s == D.Return (E.Normal (Some e,s)));
    E.call_normal (BC.ReadExponent y) inner handler s s (Some e);
    let last = combine_last d y x e in
    assert (combine_read d y x (Some e) == O.Call (BC.ReadExponent x) (combine_last d y x e)) by (FStar.Tactics.trefl ());
    assert (handler (BC.ReadExponent x) s == D.Return (E.Normal (ex,s)));
    E.call_normal (BC.ReadExponent x) last handler s s ex;
    assert (last ex == O.invoke q);
    E.run_invoke q handler s

(* ---------------------------------------------------------------------- *)
(* The initiator: Generate(28) and the client's Combine(client, response).    *)

let client_pub (f:X.functions) (csk:K.client_private) : nat =
  DH.encode_bytes (f.X.kem.K.client_public csk)

let written_initiator (f:X.functions) (csk:K.client_private) (s:BC.state) : BC.state =
  J.write_exponent s (client_pub f csk) (DH.encode_bytes csk)

let one_initiator (f:X.functions{X.realizes f}) (pq:bool) (s:BC.state)
  (test:E.result (nat & BC.state) -> Tot real) (csk:K.client_private)
  : Lemma (D.expect (M.generate_result (Start.record f pq) DH.hybrid_client_group
          (DH.encode_bytes csk) s) test ==
        test (E.Normal (client_pub f csk,written_initiator f csk s)))
  = MDH.client_generate f f.X.kem pq csk

let generate_initiator (p:P.primitives) (policy:BC.policy)
  (f:X.functions{X.realizes f}) (pq:bool) (s:BC.state)
  (test:E.result (nat & BC.state) -> Tot real)
  : Lemma
      (D.expect (E.run (Core.generate (Start.record f pq) DH.hybrid_client_group)
          (BC.step p policy) s) test ==
       D.expect (Entropy.sample 96) (fun csk ->
         test (E.Normal (client_pub f csk,written_initiator f csk s))))
  = let dh = Start.record f pq in
    let g = DH.hybrid_client_group in
    M.generate_expect p policy dh 0 g s test;
    assert (dh.Core.sample_exponent g ==
      D.map (fun (b:B.bytes_of_len 96) -> DH.encode_bytes b) (Entropy.sample 96));
    D.expect_bind (dh.Core.sample_exponent g) (fun e -> M.generate_result dh g e s) test;
    D.expect_map (Entropy.sample 96) (fun (b:B.bytes_of_len 96) -> DH.encode_bytes b)
      (fun e -> D.expect (M.generate_result dh g e s) test);
    FStar.Classical.forall_intro (one_initiator f pq s test);
    D.expect_ext (Entropy.sample 96)
      (fun csk -> D.expect (M.generate_result dh g (DH.encode_bytes csk) s) test)
      (fun csk -> test (E.Normal (client_pub f csk,written_initiator f csk s)))

(* The client's Combine(client, response) with its group-28 exponent sets
   the trusted DH key [client_secret] (the K || X halves the client derives). *)
let combine_initiator (p:P.primitives) (policy:BC.policy)
  (f:X.functions{X.realizes f}) (pq:bool) (csk:K.client_private) (ssk:K.server_private)
  (server:K.server_share) (s:BC.state)
  : Lemma
      (requires (
        let client = f.X.kem.K.client_public csk in
        KX.kex_server_share C.KexX25519MLKEM768 ssk client == Some server /\
        s.BC.exponents (client_pub f csk) == Some (DH.encode_bytes csk) /\
        Some? (s.BC.exponents (DH.response_encode client server))))
      (ensures (
        let client = f.X.kem.K.client_public csk in
        let x = client_pub f csk in
        let y = DH.response_encode client server in
        E.run (Core.combine (Start.record f pq) x y) (BC.step p policy) s ==
        BC.step p policy
          (BC.Set TLS.Types.DH None (H.dh_handle x y) true
            {KS.algorithm=None; KS.value=DH.client_secret f f.X.kem csk server}) s))
  = let d = Start.record f pq in
    let client = f.X.kem.K.client_public csk in
    let x = client_pub f csk in
    let y = DH.response_encode client server in
    Share.honest_initiator f csk;
    Share.core_generate f pq ssk client;
    Share.honest_server_normalized f ssk client;
    MDH.pair_trusted f f.X.kem pq ssk client server;
    MDH.client_combine f f.X.kem pq csk client server;
    assert (d.Core.group y == Share.responder client);
    assert (d.Core.group x == d.Core.group y);
    assert (d.Core.trusted x y == true);
    let q = BC.Set TLS.Types.DH None (H.dh_handle x y) true
      {KS.algorithm=None; KS.value=DH.client_secret f f.X.kem csk server} in
    let handler = BC.step p policy in
    let e = DH.encode_bytes csk in
    let ey = s.BC.exponents y in
    assert (Core.combine d x y ==
      (if d.Core.group x <> d.Core.group y then O.Fail
       else O.Call (BC.ReadExponent x) (combine_read d x y))) by (FStar.Tactics.trefl ());
    assert (handler (BC.ReadExponent x) s == D.Return (E.Normal (Some e,s)));
    E.call_normal (BC.ReadExponent x) (combine_read d x y) handler s s (Some e);
    assert (combine_read d x y (Some e) == O.Call (BC.ReadExponent y) (combine_last d x y e))
      by (FStar.Tactics.trefl ());
    assert (handler (BC.ReadExponent y) s == D.Return (E.Normal (ey,s)));
    E.call_normal (BC.ReadExponent y) (combine_last d x y e) handler s s ey;
    assert (combine_last d x y e ey == O.invoke q);
    E.run_invoke q handler s

(* On correct coins the two endpoints' Core secrets agree. *)
let agreement (f:X.functions{X.realizes f}) (pq:bool) (csk:K.client_private) (ssk:K.server_private)
  : Lemma
      (requires TLS13.Crypto.Hybrid.Spec.mlkem768_correct_coins
        (TLS13.Crypto.Hybrid.Spec.client_d csk) (TLS13.Crypto.Hybrid.Spec.client_z csk)
        (TLS13.Crypto.Hybrid.Spec.server_m ssk))
      (ensures (
        let client = f.X.kem.K.client_public csk in
        match f.X.kem.K.respond ssk client with
        | None -> False
        | Some server -> DH.client_secret f f.X.kem csk server == DH.server_secret f f.X.kem ssk client))
  = let client = f.X.kem.K.client_public csk in
    MDH.honest_agreement f f.X.kem pq csk ssk;
    match f.X.kem.K.respond ssk client with
    | None -> ()
    | Some server ->
      MDH.client_combine f f.X.kem pq csk client server;
      MDH.server_combine f f.X.kem pq ssk client

(* ---------------------------------------------------------------------- *)
(* The focused pair from the initial state.                                   *)

module Log = TLS.Log
module Direct = TLS.DirectLogs
module TMDH = TLS.MappingDH

let response (f:X.functions) (csk:K.client_private) (server:K.server_share) : nat =
  DH.response_encode (f.X.kem.K.client_public csk) server

(* A base state is clean when its stores are the initial ones: only
   exponents may have been written (e.g. the client's X25519 exponent by
   the shipped client's Generate 29 before its Generate 28). *)
let clean (s:BC.state) : prop = forall n. s.BC.stores n == BC.initial.BC.stores n

let initial_clean () : Lemma (clean BC.initial) = ()

let write_clean (s:BC.state) (share exponent:nat)
  : Lemma (requires clean s) (ensures clean (J.write_exponent s share exponent)) = ()

(* Both exponents written over a clean base: the client's at its share, the server's at the response. *)
let pair_written_at (s0:BC.state) (f:X.functions) (csk:K.client_private) (ssk:K.server_private)
  (server:K.server_share) : BC.state =
  J.write_exponent (written_initiator f csk s0) (response f csk server) (DH.encode_bytes ssk)

let pair_combined_at (s0:BC.state) (f:X.functions) (csk:K.client_private) (ssk:K.server_private)
  (server:K.server_share) : BC.state =
  let x = client_pub f csk in
  let y = response f csk server in
  let h = H.dh_handle x y in
  let value = DH.client_secret f f.X.kem csk server in
  let next = pair_written_at s0 f csk ssk server in
  BC.replace next TLS.Types.DH
    (KS.install (next.BC.stores TLS.Types.DH) h h true value
      (Log.put {Log.source=h; Log.target=h; Log.honest=true; Log.value=value}
        (next.BC.stores TLS.Types.DH).log))

let combine_initialized_at (s0:BC.state) (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool)
  (csk:K.client_private) (ssk:K.server_private) (server:K.server_share)
  : Lemma
      (requires clean s0 /\ KX.kex_server_share C.KexX25519MLKEM768 ssk (f.X.kem.K.client_public csk) == Some server)
      (ensures (
        let x = client_pub f csk in
        let y = response f csk server in
        let h = H.dh_handle x y in
        let value = DH.client_secret f f.X.kem csk server in
        E.run (Core.combine (Start.record f pq) x y) (BC.step p Core.real_policy)
          (pair_written_at s0 f csk ssk server) ==
          D.Return (E.Normal (h,pair_combined_at s0 f csk ssk server)) /\
        ((pair_combined_at s0 f csk ssk server).BC.stores TLS.Types.DH).KS.keys h ==
          Some {KS.value=value; KS.honest=true} /\
        Log.lookup h ((pair_combined_at s0 f csk ssk server).BC.stores TLS.Types.DH).KS.log.Log.entries ==
          Some {Log.source=h; Log.target=h; Log.honest=true; Log.value=value}))
  = let x = client_pub f csk in
    let y = response f csk server in
    let h = H.dh_handle x y in
    let value = DH.client_secret f f.X.kem csk server in
    let next = pair_written_at s0 f csk ssk server in
    let store = next.BC.stores TLS.Types.DH in
    let entry = {Log.source=h; Log.target=h; Log.honest=true; Log.value=value} in
    Share.honest_initiator f csk;
    Share.core_generate f pq ssk (f.X.kem.K.client_public csk);
    assert (x <> y);
    assert (next.BC.exponents x == Some (DH.encode_bytes csk));
    assert (next.BC.exponents y == Some (DH.encode_bytes ssk));
    combine_initiator p Core.real_policy f pq csk ssk server next;
    J.initial_lookup h;
    TMDH.dh_root h;
    assert (store == BC.initial.BC.stores TLS.Types.DH);
    assert (Log.query h store.KS.log == None);
    Direct.no_mapping (H.level h) true value (FStar.List.Tot.mem value store.KS.log.Log.mapped) store.KS.log.Log.entries;
    TMDH.z_allows (H.level h) true value store.KS.log.Log.entries;
    assert (Log.unq Log.Z Log.NoMap h true value store.KS.log ==
      Log.Logged h (Log.put entry store.KS.log));
    assert (KS.set false Log.Z Log.NoMap None h true {KS.algorithm=None; KS.value=value} store ==
      D.Return (E.Normal (h,KS.install store h h true value (Log.put entry store.KS.log))));
    BC.set_step p Core.real_policy TLS.Types.DH None h true {KS.algorithm=None; KS.value=value} next;
    KS.install_same store h true value (Log.put entry store.KS.log);
    Log.lookup_put entry store.KS.log

let pair_written (f:X.functions) (csk:K.client_private) (ssk:K.server_private)
  (server:K.server_share) : BC.state = pair_written_at BC.initial f csk ssk server

let pair_combined (f:X.functions) (csk:K.client_private) (ssk:K.server_private)
  (server:K.server_share) : BC.state = pair_combined_at BC.initial f csk ssk server

let combine_initialized (p:P.primitives) (f:X.functions{X.realizes f}) (pq:bool)
  (csk:K.client_private) (ssk:K.server_private) (server:K.server_share)
  : Lemma
      (requires KX.kex_server_share C.KexX25519MLKEM768 ssk (f.X.kem.K.client_public csk) == Some server)
      (ensures (
        let x = client_pub f csk in
        let y = response f csk server in
        let h = H.dh_handle x y in
        let value = DH.client_secret f f.X.kem csk server in
        E.run (Core.combine (Start.record f pq) x y) (BC.step p Core.real_policy)
          (pair_written f csk ssk server) ==
          D.Return (E.Normal (h,pair_combined f csk ssk server)) /\
        ((pair_combined f csk ssk server).BC.stores TLS.Types.DH).KS.keys h ==
          Some {KS.value=value; KS.honest=true} /\
        Log.lookup h ((pair_combined f csk ssk server).BC.stores TLS.Types.DH).KS.log.Log.entries ==
          Some {Log.source=h; Log.target=h; Log.honest=true; Log.value=value}))
  = combine_initialized_at BC.initial p f pq csk ssk server
