module Atlas.KeySchedule.SimulatorCongruence

(* The output simulator ([TLS.OutputSimulator.simulate]) consults the Core
   [dh] record only when it serves Generate and Combine: every other Core
   request is served by [Core.implementation] without looking at [dh].
   This module proves the consequence at the level of expectations: for
   any two [dh] records, an adversary program that issues no Generate or
   Combine request has the same reduce-run distribution (for every test)
   under both simulators.  It lets the classical post-Combine lemmas
   (handshake reads, Finished replay, flights) be reused verbatim when the
   Core record is the hybrid [DH.record f k pq] rather than
   [DH.completion f]. *)

open FStar.Real
module Core = TLS.Core
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module Map = TLS.Mapping
module Check = TLS.Check
module B = TLS.Components
module H = TLS.Handles
module MN = TLS.MappingNormal
module Access = SSProve.Access
module CT = SSProve.Context
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution

#set-options "--fuel 1 --ifuel 1 --z3rlimit 10"

(* Requests whose Core service does not depend on the dh record. *)
let plain (q:Core.request) : bool = not (Core.Generate? q || Core.Combine? q)

(* ---- generic congruence ---- *)

let same_run (#q #a #s:Type0) (#r:q -> Type0) (step:E.handler q r s) (p1 p2:O.code q r a) (st:s) : prop =
  forall (test:E.result (a & s) -> Tot real).
    D.expect (E.run p1 step st) test == D.expect (E.run p2 step st) test

let bind_congruence (#q #a #b #s:Type0) (#r:q -> Type0) (step:E.handler q r s)
  (p1 p2:O.code q r a) (k1 k2:a -> O.code q r b) (st:s) (test:E.result (b & s) -> Tot real)
  : Lemma (requires same_run step p1 p2 st /\ (forall (v:a) (st':s). same_run step (k1 v) (k2 v) st'))
    (ensures D.expect (E.run (O.bind p1 k1) step st) test == D.expect (E.run (O.bind p2 k2) step st) test)
  = E.run_bind p1 k1 step st test;
    E.run_bind p2 k2 step st test;
    let g1 (xs:E.result (a & s)) : real = match xs with
      | E.Win -> test E.Win | E.Normal v -> D.expect (E.run (k1 (fst v)) step (snd v)) test in
    let g2 (xs:E.result (a & s)) : real = match xs with
      | E.Win -> test E.Win | E.Normal v -> D.expect (E.run (k2 (fst v)) step (snd v)) test in
    E.expect_bind (E.run p1 step st) (fun xs -> E.run (k1 (fst xs)) step (snd xs)) test;
    E.expect_bind (E.run p2 step st) (fun xs -> E.run (k2 (fst xs)) step (snd xs)) test;
    let pt (xs:E.result (a & s)) : Lemma (g1 xs == g2 xs) =
      match xs with | E.Win -> () | E.Normal v ->
        assert (same_run step (k1 (fst v)) (k2 (fst v)) (snd v)) in
    FStar.Classical.forall_intro pt;
    D.expect_ext (E.run p2 step st) g1 g2;
    assert (D.expect (E.run p1 step st) g1 == D.expect (E.run p2 step st) g1)

let kont (#q #q' #a #local:Type0) (#r:q -> Type0) (#r':q' -> Type0) (#x:q)
  (cont:r x -> O.code q r a) (i:(x:q -> local -> O.code q' r' (E.result (r x & local))))
  (resp:E.result (r x & local)) : O.code q' r' (E.result (a & local)) =
  match resp with | E.Win -> O.Ret E.Win | E.Normal (v,next) -> CT.reduce (cont v) i next

let reduce_call (#q #q' #a #local:Type0) (#r:q -> Type0) (#r':q' -> Type0) (x:q)
  (cont:r x -> O.code q r a) (i:(x:q -> local -> O.code q' r' (E.result (r x & local)))) (l:local)
  : Lemma (CT.reduce (O.Call x cont) i l == O.bind (i x l) (kont cont i))
  = assert (CT.reduce (O.Call x cont) i l == O.bind (i x l) (kont cont i))
      by (FStar.Tactics.norm [delta_only [`%CT.reduce; `%kont]; zeta; iota]; FStar.Tactics.trefl ())

let rec reduce_congruence (#q #q' #a #local #s:Type0) (#r:q -> Type0) (#r':q' -> Type0)
  (p:O.code q r a) (allowed:q -> bool)
  (i1 i2:(x:q -> local -> O.code q' r' (E.result (r x & local))))
  (step:E.handler q' r' s)
  (law:(x:q{allowed x} -> l:local -> st:s -> Lemma (same_run step (i1 x l) (i2 x l) st)))
  (l:local) (st:s)
  : Lemma (requires Access.uses p allowed)
    (ensures same_run step (CT.reduce p i1 l) (CT.reduce p i2 l) st)
    (decreases p)
  = match p with
    | O.Ret _ | O.Fail -> ()
    | O.Flip pl pr ->
      reduce_congruence pl allowed i1 i2 step law l st;
      reduce_congruence pr allowed i1 i2 step law l st
    | O.Choose _ pl pr ->
      reduce_congruence pl allowed i1 i2 step law l st;
      reduce_congruence pr allowed i1 i2 step law l st
    | O.Call x cont ->
      let k1 = kont cont i1 in let k2 = kont cont i2 in
      law x l st;
      let each (resp:E.result (r x & local)) (st':s) : Lemma (same_run step (k1 resp) (k2 resp) st') =
        match resp with
        | E.Win -> ()
        | E.Normal (v,next) -> reduce_congruence (cont v) allowed i1 i2 step law next st' in
      FStar.Classical.forall_intro_2 each;
      let goal (test:E.result (E.result (a & local) & s) -> Tot real) :
        Lemma (D.expect (E.run (CT.reduce p i1 l) step st) test == D.expect (E.run (CT.reduce p i2 l) step st) test) =
        reduce_call x cont i1 l; reduce_call x cont i2 l;
        bind_congruence step (i1 x l) (i2 x l) k1 k2 st test in
      FStar.Classical.forall_intro goal

let same_term (#q #a #s:Type0) (#r:q -> Type0) (step:E.handler q r s) (p1 p2:O.code q r a) (st:s)
  : Lemma (requires p1 == p2) (ensures same_run step p1 p2 st) = ()

(* ---- layer 1: the canonical backend ---- *)

let canonical_plain (pr:TLS.Crypto.primitives) (dh1 dh2:Core.dh) (limit:nat) (o c:Core.request) (loc:B.state)
  : Lemma (requires plain c)
    (ensures Sim.canonical pr dh1 limit o c loc == Sim.canonical pr dh2 limit o c loc)
  = match c with
    | Core.Register a b c' d ->
      assert (Sim.canonical pr dh1 limit o (Core.Register a b c' d) loc == Sim.canonical pr dh2 limit o (Core.Register a b c' d) loc)
        by (FStar.Tactics.norm [delta_only [`%Sim.canonical; `%Core.implementation]; iota; zeta];
            FStar.Tactics.trefl ())
    | Core.Extract a b c' ->
      assert (Sim.canonical pr dh1 limit o (Core.Extract a b c') loc == Sim.canonical pr dh2 limit o (Core.Extract a b c') loc)
        by (FStar.Tactics.norm [delta_only [`%Sim.canonical; `%Core.implementation]; iota; zeta];
            FStar.Tactics.trefl ())
    | Core.Expand a b c' d ->
      assert (Sim.canonical pr dh1 limit o (Core.Expand a b c' d) loc == Sim.canonical pr dh2 limit o (Core.Expand a b c' d) loc)
        by (FStar.Tactics.norm [delta_only [`%Sim.canonical; `%Core.implementation]; iota; zeta];
            FStar.Tactics.trefl ())
    | Core.GetOutput a ->
      assert (Sim.canonical pr dh1 limit o (Core.GetOutput a) loc == Sim.canonical pr dh2 limit o (Core.GetOutput a) loc)
        by (FStar.Tactics.norm [delta_only [`%Sim.canonical; `%Core.implementation]; iota; zeta];
            FStar.Tactics.trefl ())

(* ---- layer 2: the handle mapping ---- *)

let remember_plain (m:Map.table) (o c:H.handle)
  : Lemma (Access.uses (Map.remember m o c) plain) [SMTPat (Map.remember m o c)] = ()

let map_plain (ol:nat) (q:Core.request) (m:Map.table)
  : Lemma (requires plain q /\ not (Core.GetOutput? q)) (ensures Access.uses (Map.implementation ol q m) plain)
  = match q with
    | Core.Register id a honest key -> MN.register ol m id a honest key
    | Core.Extract n left right ->
      let h = H.Extract n left right in
      if H.valid h && H.level h <= ol then
        (match m left,m right with
         | Some lc,Some rc -> MN.extract ol m n left right lc rc
         | _ -> assert (Map.implementation ol q m == O.Fail)
                  by (FStar.Tactics.norm [delta_only [`%Map.implementation]; iota; zeta]; FStar.Tactics.smt ()))
      else assert (Map.implementation ol q m == O.Fail)
                  by (FStar.Tactics.norm [delta_only [`%Map.implementation]; iota; zeta]; FStar.Tactics.smt ())
    | Core.Expand n parent resuming args ->
      (match Core.label n resuming with
       | None -> assert (Map.implementation ol q m == O.Fail)
                  by (FStar.Tactics.norm [delta_only [`%Map.implementation]; iota; zeta]; FStar.Tactics.smt ())
       | Some label ->
         let h = H.Expand n label parent args in
         if H.valid h && H.level h <= ol then
           (match m parent with
            | Some canon -> MN.expand ol m n parent resuming args label canon
            | None -> assert (Map.implementation ol q m == O.Fail)
                  by (FStar.Tactics.norm [delta_only [`%Map.implementation]; iota; zeta]; FStar.Tactics.smt ()))
         else assert (Map.implementation ol q m == O.Fail)
                  by (FStar.Tactics.norm [delta_only [`%Map.implementation]; iota; zeta]; FStar.Tactics.smt ()))

let merged (#a:Type0) (result:E.result (E.result (a & Map.table) & B.state))
  : O.code F.simulator_request F.simulator_response (E.result (a & Sim.state)) =
  O.Ret (CT.merge result)

let mapped_tac () : FStar.Tactics.Tac unit =
  FStar.Tactics.norm [delta_only [`%Sim.mapped; `%merged]; iota; zeta]; FStar.Tactics.trefl ()

let mapped_unfold (pr:TLS.Crypto.primitives) (dh:Core.dh) (ol limit:nat) (q:Core.request) (m:Map.table) (loc:B.state)
  : Lemma (requires plain q /\ not (Core.GetOutput? q))
    (ensures Sim.mapped pr dh ol limit q (m,loc) ==
      O.bind (CT.reduce (Map.implementation ol q m) (Sim.canonical pr dh limit q) loc) merged)
  = match q with
    | Core.Register a b c d ->
      assert (Sim.mapped pr dh ol limit (Core.Register a b c d) (m,loc) ==
        O.bind (CT.reduce (Map.implementation ol (Core.Register a b c d) m)
          (Sim.canonical pr dh limit (Core.Register a b c d)) loc) merged) by (mapped_tac ())
    | Core.Extract a b c ->
      assert (Sim.mapped pr dh ol limit (Core.Extract a b c) (m,loc) ==
        O.bind (CT.reduce (Map.implementation ol (Core.Extract a b c) m)
          (Sim.canonical pr dh limit (Core.Extract a b c)) loc) merged) by (mapped_tac ())
    | Core.Expand a b c d ->
      assert (Sim.mapped pr dh ol limit (Core.Expand a b c d) (m,loc) ==
        O.bind (CT.reduce (Map.implementation ol (Core.Expand a b c d) m)
          (Sim.canonical pr dh limit (Core.Expand a b c d)) loc) merged) by (mapped_tac ())

let mapped_output (pr:TLS.Crypto.primitives) (dh1 dh2:Core.dh) (ol limit:nat) (h:H.output_handle) (st:Sim.state)
  : Lemma (Sim.mapped pr dh1 ol limit (Core.GetOutput h) st == Sim.mapped pr dh2 ol limit (Core.GetOutput h) st)
  = assert (Sim.mapped pr dh1 ol limit (Core.GetOutput h) st == Sim.mapped pr dh2 ol limit (Core.GetOutput h) st)
      by (FStar.Tactics.norm [delta_only [`%Sim.mapped]; iota; zeta]; FStar.Tactics.trefl ())

let mapped_congruence (#s:Type0) (pr:TLS.Crypto.primitives) (dh1 dh2:Core.dh) (ol limit:nat)
  (step:E.handler F.simulator_request F.simulator_response s) (q:Core.request{plain q}) (cur:Sim.state) (st:s)
  : Lemma (same_run step (Sim.mapped pr dh1 ol limit q cur) (Sim.mapped pr dh2 ol limit q cur) st)
  = match q with
    | Core.GetOutput h -> mapped_output pr dh1 dh2 ol limit h cur
    | _ ->
      let (m,loc) = cur in
      mapped_unfold pr dh1 ol limit q m loc;
      mapped_unfold pr dh2 ol limit q m loc;
      map_plain ol q m;
      let law (c:Core.request{plain c}) (l:B.state) (st':s)
        : Lemma (same_run step (Sim.canonical pr dh1 limit q c l) (Sim.canonical pr dh2 limit q c l) st') =
        canonical_plain pr dh1 dh2 limit q c l in
      reduce_congruence (Map.implementation ol q m) plain
        (Sim.canonical pr dh1 limit q) (Sim.canonical pr dh2 limit q) step law loc st;
      let goal (test:E.result (E.result (Core.response q & Sim.state) & s) -> Tot real) :
        Lemma (D.expect (E.run (Sim.mapped pr dh1 ol limit q cur) step st) test ==
               D.expect (E.run (Sim.mapped pr dh2 ol limit q cur) step st) test) =
        bind_congruence step
          (CT.reduce (Map.implementation ol q m) (Sim.canonical pr dh1 limit q) loc)
          (CT.reduce (Map.implementation ol q m) (Sim.canonical pr dh2 limit q) loc)
          merged merged st test in
      FStar.Classical.forall_intro goal

(* ---- layer 3: the transcript check ---- *)

let check_binder_plain (parse:Check.transcript) (parent:H.handle) (args:TLS.Types.bytes)
  : Lemma (Access.uses (Check.check_binder parse parent args) plain)
  = assert (Access.uses (Check.check_binder parse parent args) plain)
      by (FStar.Tactics.norm [delta_only [`%Check.check_binder; `%Access.uses]; iota; zeta; primops];
          FStar.Tactics.smt ())

let authenticate_plain (parse:Check.transcript) (parent:H.handle) (args:TLS.Types.bytes)
  : Lemma (Access.uses (Check.authenticate parse parent args) plain)
  = check_binder_plain parse parent args

let check_plain (parse:Check.transcript) (n:TLS.Types.name) (parent:H.handle) (resuming:bool) (args:TLS.Types.bytes)
  : Lemma (Access.uses (Check.check parse n parent resuming args) plain)
  = authenticate_plain parse parent args

let expand_k (n:TLS.Types.name) (parent:H.handle) (resuming:bool) (args:TLS.Types.bytes) (_:unit)
  : O.code Core.request Core.response H.handle = O.invoke (Core.Expand n parent resuming args)

let front_tac () : FStar.Tactics.Tac unit =
  FStar.Tactics.norm [delta_only [`%Check.front; `%expand_k]; iota; zeta]; FStar.Tactics.trefl ()

let front_plain (parse:Check.transcript) (q:Core.request)
  : Lemma (requires plain q) (ensures Access.uses (Check.front parse q) plain)
  = match q with
    | Core.Expand n parent resuming args ->
      check_plain parse n parent resuming args;
      Access.invoke #Core.request #Core.response (Core.Expand n parent resuming args) plain;
      assert (Check.front parse (Core.Expand n parent resuming args) ==
        O.bind (Check.check parse n parent resuming args) (expand_k n parent resuming args)) by (front_tac ());
      Access.bind (Check.check parse n parent resuming args) (expand_k n parent resuming args) plain
    | Core.Register a b c d ->
      assert (Check.front parse (Core.Register a b c d) == O.invoke (Core.Register a b c d)) by (front_tac ());
      Access.invoke #Core.request #Core.response (Core.Register a b c d) plain
    | Core.Extract a b c ->
      assert (Check.front parse (Core.Extract a b c) == O.invoke (Core.Extract a b c)) by (front_tac ());
      Access.invoke #Core.request #Core.response (Core.Extract a b c) plain
    | Core.GetOutput a ->
      assert (Check.front parse (Core.GetOutput a) == O.invoke (Core.GetOutput a)) by (front_tac ());
      Access.invoke #Core.request #Core.response (Core.GetOutput a) plain

(* ---- layer 4: the simulator and the output functionality ---- *)

let simulate_congruence (#s:Type0) (pr:TLS.Crypto.primitives) (dh1 dh2:Core.dh) (ol limit:nat)
  (parse:Check.transcript) (step:E.handler F.simulator_request F.simulator_response s)
  (q:Core.request{plain q /\ not (Core.GetOutput? q)}) (cur:Sim.state) (st:s)
  : Lemma (same_run step (Sim.simulate pr dh1 ol limit parse q cur) (Sim.simulate pr dh2 ol limit parse q cur) st)
  = front_plain parse q;
    let law (x:Core.request{plain x}) (l:Sim.state) (st':s)
      : Lemma (same_run step (Sim.mapped pr dh1 ol limit x l) (Sim.mapped pr dh2 ol limit x l) st') =
      mapped_congruence pr dh1 dh2 ol limit step x l st' in
    reduce_congruence (Check.front parse q) plain
      (Sim.mapped pr dh1 ol limit) (Sim.mapped pr dh2 ol limit) step law cur st

let impl (pr:TLS.Crypto.primitives) (dh:Core.dh) (ol limit:nat) (parse:Check.transcript) =
  F.implementation (Sim.simulate pr dh ol limit parse)

let impl_congruence (pr:TLS.Crypto.primitives) (dh1 dh2:Core.dh) (ol limit:nat) (parse:Check.transcript)
  (q:Core.request{plain q}) (cur:Sim.state) (st:F.state)
  : Lemma (same_run F.step (impl pr dh1 ol limit parse q cur) (impl pr dh2 ol limit parse q cur) st)
  = match q with
    | Core.GetOutput _ -> ()
    | _ ->
      let h (x:F.simulator_request) (st':F.state) = E.run (F.simulator_interface x) F.step st' in
      simulate_congruence pr dh1 dh2 ol limit parse h q cur st;
      let goal (test:E.result (E.result (Core.response q & Sim.state) & F.state) -> Tot real) :
        Lemma (D.expect (E.run (impl pr dh1 ol limit parse q cur) F.step st) test ==
               D.expect (E.run (impl pr dh2 ol limit parse q cur) F.step st) test) =
        E.run_link (Sim.simulate pr dh1 ol limit parse q cur) F.simulator_interface F.step st test;
        E.run_link (Sim.simulate pr dh2 ol limit parse q cur) F.simulator_interface F.step st test in
      FStar.Classical.forall_intro goal

(* The main statement: a Core adversary program issuing no Generate or
   Combine runs identically, followed by any continuation, under the
   simulators of any two dh records. *)
let run_congruence (#a #b:Type0) (pr:TLS.Crypto.primitives) (dh1 dh2:Core.dh) (ol limit:nat)
  (parse:Check.transcript) (p:O.code Core.request Core.response a) (cur:Sim.state)
  (k:E.result (a & Sim.state) -> O.code F.request F.response b) (store:F.state)
  (test:E.result (b & F.state) -> Tot real)
  : Lemma (requires Access.uses p plain)
    (ensures D.expect (E.run (O.bind (CT.reduce p (impl pr dh1 ol limit parse) cur) k) F.step store) test ==
             D.expect (E.run (O.bind (CT.reduce p (impl pr dh2 ol limit parse) cur) k) F.step store) test)
  = let law (x:Core.request{plain x}) (l:Sim.state) (st:F.state)
      : Lemma (same_run F.step (impl pr dh1 ol limit parse x l) (impl pr dh2 ol limit parse x l) st) =
      impl_congruence pr dh1 dh2 ol limit parse x l st in
    reduce_congruence p plain (impl pr dh1 ol limit parse) (impl pr dh2 ol limit parse) F.step law cur store;
    bind_congruence F.step (CT.reduce p (impl pr dh1 ol limit parse) cur)
      (CT.reduce p (impl pr dh2 ol limit parse) cur) k k store test
