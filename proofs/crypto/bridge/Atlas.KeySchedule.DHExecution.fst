module Atlas.KeySchedule.DHExecution

#set-options "--z3rlimit_factor 4"

module C = TLS13.Crypto.Spec
module P = TLS.Crypto
module Core = TLS.Core
module B = TLS.Components
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module Direct = TLS.DirectLogs
module MDH = TLS.MappingDH
module L = FStar.List.Tot
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module Entropy = Atlas.KeySchedule.Entropy
module M = TLS.MappingSimulation
module J = TLS.MappingCorrespondence

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let generate p policy f s test =
  let dh = DH.completion f in
  M.generate_expect p policy dh 0 DH.group_id s test;
  D.expect_bind (dh.sample_exponent DH.group_id)
    (fun seed -> M.generate_result dh DH.group_id seed s) test;
  D.expect_map (Entropy.sample 32) DH.encode
    (fun seed -> D.expect (M.generate_result dh DH.group_id seed s) test);
  let one (seed:C.x25519_private) : Lemma
    (D.expect (M.generate_result dh DH.group_id (DH.encode seed) s) test ==
      test (E.Normal (DH.encode (f.public seed),written f seed s))) =
    DH.public_realizes f seed;
    assert (J.write_exponent s (DH.encode (f.public seed)) (DH.encode seed) ==
      written f seed s) by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun seed -> D.expect (M.generate_result dh DH.group_id (DH.encode seed) s) test)
    (fun seed -> test (E.Normal (DH.encode (f.public seed),written f seed s)))

#push-options "--fuel 0 --ifuel 0"

let generate_then (#a:Type0) (p:P.primitives) (policy:B.policy) (f:X.functions) (s:B.state)
  (k:nat -> O.code B.request B.response a)
  (test:E.result (a & B.state) -> Tot FStar.Real.real)
  : Lemma
      (D.expect (E.run (O.bind (Core.generate (DH.completion f) DH.group_id) k)
          (B.step p policy) s) test ==
       D.expect (Entropy.sample 32) (fun seed ->
         D.expect (E.run (k (DH.encode (f.public seed)))
           (B.step p policy) (written f seed s)) test)) =
  let g = Core.generate (DH.completion f) DH.group_id in
  let step = B.step p policy in
  let next = fun (xs:nat & B.state) -> E.run (k (fst xs)) step (snd xs) in
  E.run_bind g k step s test;
  E.expect_bind (E.run g step s)
    (fun xs -> E.run (k (fst xs)) step (snd xs)) test;
  let outer = fun result -> match result with
    | E.Win -> test E.Win
    | E.Normal xs -> D.expect (next xs) test in
  D.expect_ext (E.run g step s)
    (fun result -> match result with
     | E.Win -> test E.Win
     | E.Normal xs -> D.expect (E.run (k (fst xs)) step (snd xs)) test)
    outer;
  assert (D.expect (E.run (O.bind g k) step s) test ==
    D.expect (E.run g step s) outer);
  generate p policy f s outer;
  assert (D.expect (E.run g step s) outer ==
    D.expect (Entropy.sample 32)
      (fun seed -> outer (E.Normal (DH.encode (f.public seed),written f seed s))));
  D.expect_ext (Entropy.sample 32)
    (fun seed -> outer (E.Normal (DH.encode (f.public seed),written f seed s)))
    (fun seed -> D.expect (E.run (k (DH.encode (f.public seed)))
      (B.step p policy) (written f seed s)) test)

#push-options "--fuel 1 --ifuel 1"
let generate_pair p policy f s test =
  let step = B.step p policy in
  assert (pair f == O.bind (Core.generate (DH.completion f) DH.group_id) (pair_after f))
    by (FStar.Tactics.trefl ());
  generate_then p policy f s (pair_after f) test;
  let observe = fun (client:C.x25519_private) (server:C.x25519_private) ->
    test (E.Normal ((DH.encode (f.public client),DH.encode (f.public server)),
      written f server (written f client s))) in
  let one (client:C.x25519_private) : Lemma
    (D.expect (E.run (pair_after f (DH.encode (f.public client))) (B.step p policy) (written f client s)) test ==
     D.expect (Entropy.sample 32) (observe client)) =
    let x = DH.encode (f.public client) in
    let st = written f client s in
    assert (pair_after f x == O.bind (Core.generate (DH.completion f) DH.group_id)
      (fun server -> O.Ret (x,server))) by (FStar.Tactics.trefl ());
    generate_then p policy f st (fun server -> O.Ret (x,server)) test;
    let per_server (server:C.x25519_private) : Lemma
      (D.expect (E.run (O.Ret (x,DH.encode (f.public server))) (B.step p policy) (written f server st)) test ==
        observe client server) =
      assert (E.run (O.Ret (x,DH.encode (f.public server))) step (written f server st) ==
        D.Return (E.Normal ((x,DH.encode (f.public server)),written f server st)))
        by (FStar.Tactics.trefl ());
      assert (D.expect (D.Return (E.Normal ((x,DH.encode (f.public server)),written f server st))) test ==
        test (E.Normal ((x,DH.encode (f.public server)),written f server st)))
        by (FStar.Tactics.trefl ()) in
    FStar.Classical.forall_intro per_server;
    D.expect_ext (Entropy.sample 32)
      (fun server -> D.expect (E.run (O.Ret (x,DH.encode (f.public server))) (B.step p policy) (written f server st)) test)
      (observe client) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.sample 32)
    (fun client -> D.expect (E.run (pair_after f (DH.encode (f.public client))) (B.step p policy) (written f client s)) test)
    (fun client -> D.expect (Entropy.sample 32) (observe client));
  assert (D.expect (E.run (pair f) (B.step p policy) s) test ==
    D.expect (Entropy.sample 32) (fun client -> D.expect (Entropy.sample 32) (observe client)));
  Entropy.independent_joint_expectation 32 32 observe;
  D.expect_ext (Entropy.independent 32 32) (fun (client,server) -> observe client server)
    (fun (client,server) ->
      test (E.Normal ((DH.encode (f.public client),DH.encode (f.public server)),
        written f server (written f client s))))

#pop-options
#pop-options

let combine_pair p policy f client server s =
  let x = DH.encode (f.public client) in
  let y = DH.encode (f.public server) in
  let next = written f server (written f client s) in
  DH.public_realizes f client;
  DH.public_realizes f server;
  let seed = if x = y then DH.encode server else DH.encode client in
  assert (next.exponents x == Some seed /\ next.exponents y == Some (DH.encode server));
  if x = y then (
    DH.public_collision_consistent f client server server;
    DH.roundtrip client;
    DH.roundtrip server;
    DH.roundtrip (f.public server)
  );
  assert (DH.shared f seed y == DH.shared f (DH.encode client) y);
  DH.x25519_entry f (f.public client) (f.public server);
  DH.x25519_entry f client (f.public server);
  DH.x25519_entry f server (f.public server);
  assert ((DH.completion f).trusted x y == true);
  assert ((DH.completion f).shared seed y == DH.shared f seed y);
  let q = B.Set TLS.Types.DH None (H.dh_handle x y) true
    {K.algorithm=None; K.value=DH.shared f (DH.encode client) y} in
  E.run_invoke q (B.step p policy) next

let combine_initialized p f client server =
  let x = DH.encode (f.public client) in
  let y = DH.encode (f.public server) in
  let next = written f server (written f client B.initial) in
  let h = H.dh_handle x y in
  let value = DH.shared f (DH.encode client) y in
  let store = next.stores TLS.Types.DH in
  let entry = {Log.source=h; Log.target=h; Log.honest=true; Log.value=value} in
  combine_pair p Core.real_policy f client server B.initial;
  J.initial_lookup h;
  MDH.dh_root h;
  assert (store == B.initial.stores TLS.Types.DH);
  assert (Log.query h store.log == None);
  Direct.no_mapping (H.level h) true value (L.mem value store.log.mapped) store.log.entries;
  MDH.z_allows (H.level h) true value store.log.entries;
  assert (Log.unq Log.Z Log.NoMap h true value store.log ==
    Log.Logged h (Log.put entry store.log));
  assert (K.set false Log.Z Log.NoMap None h true {K.algorithm=None; K.value=value} store ==
    D.Return (E.Normal (h,K.install store h h true value (Log.put entry store.log))));
  B.set_step p Core.real_policy TLS.Types.DH None h true {K.algorithm=None; K.value=value} next;
  K.install_same store h true value (Log.put entry store.log);
  Log.lookup_put entry store.log

#push-options "--fuel 1 --ifuel 1"
let exchange_realized p f test =
  let observed = fun result -> match result with
    | E.Win -> test E.Win
    | E.Normal (shares,state) ->
      D.expect (E.run (combine_shares f shares) (B.step p Core.real_policy) state) test in
  assert (exchange f == O.bind (pair f) (combine_shares f))
    by (FStar.Tactics.trefl ());
  E.run_bind (pair f) (combine_shares f) (B.step p Core.real_policy) B.initial test;
  E.expect_bind (E.run (pair f) (B.step p Core.real_policy) B.initial)
    (fun xs -> E.run (combine_shares f (fst xs)) (B.step p Core.real_policy) (snd xs)) test;
  D.expect_ext (E.run (pair f) (B.step p Core.real_policy) B.initial)
    (fun result -> match result with
     | E.Win -> test E.Win
     | E.Normal xs -> D.expect (E.run (combine_shares f (fst xs))
         (B.step p Core.real_policy) (snd xs)) test)
    observed;
  generate_pair p Core.real_policy f B.initial observed;
  let one (seeds:C.x25519_private & C.x25519_private) : Lemma
    (let (client,server) = seeds in
     observed (E.Normal
       ((DH.encode (f.public client),DH.encode (f.public server)),
        written f server (written f client B.initial))) ==
     test (E.Normal
       (H.dh_handle (DH.encode (f.public client)) (DH.encode (f.public server)),
        combined f client server))) =
    let (client,server) = seeds in
    combine_initialized p f client server;
    assert (combine_shares f (DH.encode (f.public client),DH.encode (f.public server)) ==
      Core.combine (DH.completion f) (DH.encode (f.public client)) (DH.encode (f.public server)))
      by (FStar.Tactics.trefl ());
    assert (D.expect (D.Return (E.Normal
      (H.dh_handle (DH.encode (f.public client)) (DH.encode (f.public server)),
       combined f client server))) test ==
      test (E.Normal
        (H.dh_handle (DH.encode (f.public client)) (DH.encode (f.public server)),
         combined f client server))) by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro one;
  D.expect_ext (Entropy.independent 32 32)
    (fun (client,server) -> observed (E.Normal
      ((DH.encode (f.public client),DH.encode (f.public server)),
       written f server (written f client B.initial))))
    (fun (client,server) -> test (E.Normal
      (H.dh_handle (DH.encode (f.public client)) (DH.encode (f.public server)),
       combined f client server)))
#pop-options
