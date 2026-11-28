module Atlas.KeySchedule.ActiveAppSealedCore

// Lifts the sealed joint-secrecy theorem to the Core challenge. The prefix
// may be any Core program that never asks for the output of a sealed
// application address; the nominee is whatever pair the prefix returns.
// No address, vacancy, ordering or installation certificate is needed: an
// absent, dishonest or malformed key scores zero in both worlds.

open FStar.Real
open TLS.Types
module N = Atlas.KeySchedule.ActiveHandshake
module Test = Atlas.KeySchedule.ActiveAppCoreTest
module SS = Atlas.KeySchedule.ActiveAppSealedSecrecy
module Cp = Atlas.KeySchedule.ActiveAppSealedCoupling
module KS = Atlas.KeySchedule.ActiveAppKeyStream
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module Pair = Atlas.KeySchedule.ActiveAppFreshPair
module QC = Atlas.KeySchedule.ActiveAppQueryCost
module OS = Atlas.KeySchedule.ActiveOutputSlots
module Bind = Atlas.KeySchedule.ActiveAppPlanBind
module Cut = Atlas.KeySchedule.ActivePairSimulatorCut
module Filter = Atlas.KeySchedule.TerminalFilter
module X = Atlas.KeySchedule.Encoding
module A = Atlas.KeySchedule.Adaptive
module Out = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module Core = TLS.Core
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module CT = SSProve.Context
module Ho = SSProve.Hoare
module G = SSProve.Game
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 20"

// Core programs that never read a sealed application output.
let allowed (q:Core.request) : bool = match q with | Core.GetOutput h -> not (KS.sealed h) | _ -> true
let rec unread (#a:Type0) (code:O.code Core.request Core.response a) : Tot prop (decreases code) =
  match code with | O.Ret _ | O.Fail -> True
  | O.Flip l r | O.Choose _ l r -> unread l /\ unread r
  | O.Call q k -> allowed q /\ (forall v. unread (k v))

private let call (#a:Type0) (q:Out.request) (k:Out.response q -> KS.program a) :
  Lemma (Cp.unread (O.Call q k) == (Cp.allowed q /\ (forall v. Cp.unread (k v)))) =
  assert (Cp.unread (O.Call q k) == (Cp.allowed q /\ (forall v. Cp.unread (k v)))) by (FStar.Tactics.trefl ())

private let bind_call (#a #b:Type0) (q:Out.request) (f:Out.response q -> KS.program a) (k:a -> KS.program b) :
  Lemma (Cp.unread (O.bind (O.Call q f) k) == (Cp.allowed q /\ (forall v. Cp.unread (O.bind (f v) k)))) =
  assert (Cp.unread (O.bind (O.Call q f) k) == (Cp.allowed q /\ (forall v. Cp.unread (O.bind (f v) k)))) by (FStar.Tactics.trefl ())

let rec bind (#a #b:Type0) (code:KS.program a{Cp.unread code}) (k:(a -> KS.program b){forall v. Cp.unread (k v)}) :
  Lemma (Cp.unread (O.bind code k)) (decreases code) =
  match code with | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> bind l k; bind r k
  | O.Call q f ->
    call q f; FStar.Classical.forall_intro (fun v -> bind (f v) k);
    bind_call q f k

private let link_law (a:Type0) (q:Out.simulator_request) =
  k:(Out.simulator_response q -> O.code Out.simulator_request Out.simulator_response a) ->
  Lemma (requires forall v. Cp.unread (O.link (k v) Out.simulator_interface))
    (ensures Cp.unread (O.link (O.Call q k) Out.simulator_interface))

// The simulator reads only binders, which are never sealed.
private let linked_call (#a:Type0) (q:Out.simulator_request) : link_law a q =
  match q as q' returns link_law a q' with
  | Out.Sample h -> fun k -> assert (Cp.unread (O.link (O.Call (Out.Sample h) k) Out.simulator_interface) ==
    (b2t true /\ (forall v. Cp.unread (O.link (k v) Out.simulator_interface)))) by (FStar.Tactics.trefl ())
  | Out.Supply h key -> fun k -> assert (Cp.unread (O.link (O.Call (Out.Supply h key) k) Out.simulator_interface) ==
    (b2t true /\ (forall v. Cp.unread (O.link (k v) Out.simulator_interface)))) by (FStar.Tactics.trefl ())
  | Out.Binder h -> fun k ->
    assert (Cp.unread (O.link (O.Call (Out.Binder h) k) Out.simulator_interface) ==
      (not (KS.sealed h) /\ (forall v. Cp.unread (O.link (k v) Out.simulator_interface)))) by (FStar.Tactics.trefl ())

let rec simulator (#a:Type0) (code:O.code Out.simulator_request Out.simulator_response a) :
  Lemma (Cp.unread (O.link code Out.simulator_interface)) (decreases code) =
  match code with | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> simulator l; simulator r
  | O.Call q k ->
    FStar.Classical.forall_intro (fun v -> simulator (k v));
    linked_call q k

let request (#s:Type0) (sim:Out.simulator s) (q:Core.request{allowed q}) (st:s) :
  Lemma (Cp.unread (Out.implementation sim q st)) =
  match q with
  | Core.GetOutput h ->
    assert (Cp.unread (Out.implementation sim (Core.GetOutput h) st) ==
      (not (KS.sealed h) /\ (forall (_:K.tagged & bool). True))) by (FStar.Tactics.trefl ())
  | _ -> simulator (sim q st)

private let core_call (#a:Type0) (q:Core.request) (k:Core.response q -> O.code Core.request Core.response a) :
  Lemma (unread (O.Call q k) == (allowed q /\ (forall v. unread (k v)))) =
  assert (unread (O.Call q k) == (allowed q /\ (forall v. unread (k v)))) by (FStar.Tactics.trefl ())

private let after (#a #s:Type0) (sim:Out.simulator s) (q:Core.request) (k:Core.response q -> O.code Core.request Core.response a)
  (v:E.result (Core.response q & s)) : KS.program (E.result (a & s)) =
  match v with | E.Win -> O.Ret E.Win | E.Normal (x,t) -> CT.reduce (k x) (Out.implementation sim) t

private let reduced_call (#a #s:Type0) (sim:Out.simulator s) (q:Core.request) (k:Core.response q -> O.code Core.request Core.response a) (st:s) :
  Lemma (Cp.unread (CT.reduce (O.Call q k) (Out.implementation sim) st) ==
    Cp.unread (O.bind (Out.implementation sim q st) (after sim q k))) =
  assert (Cp.unread (CT.reduce (O.Call q k) (Out.implementation sim) st) ==
    Cp.unread (O.bind (Out.implementation sim q st) (after sim q k))) by (FStar.Tactics.trefl ())

let rec reduce (#a #s:Type0) (sim:Out.simulator s) (code:O.code Core.request Core.response a{unread code}) (st:s) :
  Lemma (Cp.unread (CT.reduce code (Out.implementation sim) st)) (decreases code) =
  match code with | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> reduce sim l st; reduce sim r st
  | O.Call q k ->
    core_call q k;
    let each (v:E.result (Core.response q & s)) : Lemma (Cp.unread (after sim q k v)) =
      match v with | E.Win -> () | E.Normal (x,t) -> reduce sim (k x) t in
    FStar.Classical.forall_intro each;
    request sim q st; bind (Out.implementation sim q st) (after sim q k);
    reduced_call sim q k st

// Reading an output through the Core interface of the ideal functionality.
private let got (sim:Out.simulator Sim.state) (local:Sim.state) (db:Out.state) (h:H.output_handle) :
  Lemma (CT.interpret (Out.implementation sim) Out.step (Core.GetOutput h) (local,db) ==
    D.map CT.merge (E.bind (Out.step (Out.Read h) db) (fun vs -> D.Return (E.Normal (E.Normal (fst vs,local),snd vs))))) =
  assert (Out.implementation sim (Core.GetOutput h) local == CT.forward (Out.Read h) local);
  assert (E.run (CT.forward (Out.Read h) local) Out.step db ==
    E.bind (Out.step (Out.Read h) db) (fun vs -> D.Return (E.Normal (E.Normal (fst vs,local),snd vs)))) by (FStar.Tactics.trefl ())

private let run_call (#t:Type0) (step:E.handler Core.request Core.response t) (st:t) (h:H.output_handle)
  (k:A.answer -> A.code) :
  Lemma (E.run (O.Call (Core.GetOutput h) k) step st ==
    E.bind (step (Core.GetOutput h) st) (fun vs -> E.run (k (fst vs)) step (snd vs))) =
  assert (E.run (O.Call (Core.GetOutput h) k) step st ==
    E.bind (step (Core.GetOutput h) st) (fun vs -> E.run (k (fst vs)) step (snd vs))) by (FStar.Tactics.trefl ())

let answer (k:K.stored) (h:H.output_handle) : A.answer = {K.algorithm=H.algorithm h; value=k.K.value},k.K.honest

// Either the address holds a key, read without changing the state, or the
// read aborts.
private let outcome_of (sim:Out.simulator Sim.state) (local:Sim.state) (db:Out.state) (h:H.output_handle) :
  Lemma (let step = CT.interpret (Out.implementation sim) Out.step in
    match (db (H.name_of h)).K.keys h with
    | None -> step (Core.GetOutput h) (local,db) == D.Abort
    | Some k -> step (Core.GetOutput h) (local,db) == D.Return (E.Normal (answer k h,(local,db)))) =
  got sim local db h

private let aborted (#t:Type0) (step:E.handler Core.request Core.response t) (st:t) (h:H.output_handle)
  (k:A.answer -> A.code) :
  Lemma (requires step (Core.GetOutput h) st == D.Abort)
    (ensures D.probability (E.run (O.Call (Core.GetOutput h) k) step st) (E.resolve false) == 0.0R) =
  run_call step st h k

private let returned (#t:Type0) (step:E.handler Core.request Core.response t) (st:t) (h:H.output_handle)
  (v:A.answer) (k:A.answer -> A.code) :
  Lemma (requires step (Core.GetOutput h) st == D.Return (E.Normal (v,st)))
    (ensures E.run (O.Call (Core.GetOutput h) k) step st == E.run (k v) step st) =
  run_call step st h k

// What the challenge tail scores from a coherent ideal store.
let tail_value (sim:Out.simulator Sim.state) (local:Sim.state) (db:Out.state{OS.coherent db})
  (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (c:Pair.client) (s:Pair.server) :
  Lemma (D.probability (E.run (Test.challenge_tail a random (Some (h,i,c,s))) (CT.interpret (Out.implementation sim) Out.step) (local,db))
      (E.resolve false) == SS.sobs random (Pair.observe a h i) (Pair.read c db) (Pair.read s db)) =
  let step = CT.interpret (Out.implementation sim) Out.step in let st = (local,db) in
  outcome_of sim local db c; outcome_of sim local db s;
  let second = Test.challenge_second a random h i s in
  assert (Test.challenge_tail a random (Some (h,i,c,s)) == O.Call (Core.GetOutput c) second);
  match (db (H.name_of c)).K.keys c,(db (H.name_of s)).K.keys s with
  | None,_ -> aborted step st c second
  | Some kc,None ->
    returned step st c (answer kc c) second;
    aborted step st s (Test.challenge_last a random h i (answer kc c))
  | Some kc,Some ks ->
    let x = answer kc c in let y = answer ks s in
    returned step st c x second;
    returned step st s y (Test.challenge_last a random h i x);
    let out = Test.challenge_response a random h i x y in
    E.run_sample out step st (D.indicator (E.resolve false));
    D.expect_ext out (fun b -> D.indicator (E.resolve false) (E.Normal (b,st))) (D.indicator Filter.accepts);
    assert (D.probability (E.run (Test.challenge_tail a random (Some (h,i,c,s))) step st) (E.resolve false) ==
      Filter.win out);
    assert (Log.query c (db (H.name_of c)).K.log == Some c /\ Log.query s (db (H.name_of s)).K.log == Some s);
    if kc.K.honest && ks.K.honest && L.length kc.K.value = 256 && L.length ks.K.value = 256 then (
      if random then Pair.random_test a h i)

// The nominee is read off the prefix result.
type outcome = Bind.result (option Test.target)
let pick (a:N.adversary) : SS.pick outcome =
  fun x -> match x with | E.Normal (Some (h,i,c,s),_) -> Some (c,s,Pair.observe a h i) | _ -> None

let tail_score (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (a:N.adversary) (random:bool) =
  Bind.scored (Test.challenge_tail a random) (Cut.step pr dh 0 limit parse) (D.indicator (E.resolve false))

let coherent_after (#r:Type0) (_:r) (db:Out.state) : prop = OS.coherent db

private let law (q:Out.request) (db:Out.state{OS.coherent db}) :
  Lemma (D.supported (Out.step q db) (Ho.outcome #(Out.response q) (fun _ next -> OS.coherent next))) =
  OS.step_coherent q db

let coherent_run (#r:Type0) (code:KS.program r) :
  Lemma (D.supported (E.run code Out.step Out.initial) (Ho.outcome #r coherent_after)) =
  OS.coherent_initial ();
  Ho.invariant code Out.step OS.coherent law Out.initial;
  Ho.sound code Out.step (fun _ next -> OS.coherent next) Out.initial;
  D.supported_mono (E.run code Out.step Out.initial) (Ho.outcome #r (fun _ next -> OS.coherent next))
    (Ho.outcome #r coherent_after)

private let leaf (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (a:N.adversary)
  (random:bool) (z:E.result (outcome & Out.state)) :
  Lemma (requires Ho.outcome #outcome (coherent_after #outcome) z)
    (ensures tail_score pr dh limit parse a random (CT.merge z) == SS.score (pick a) random z) =
  match z with
  | E.Win | E.Normal (E.Win,_) | E.Normal (E.Normal (None,_),_) -> ()
  | E.Normal (E.Normal (Some (h,i,c,s),u),db) ->
    let step = Cut.step pr dh 0 limit parse in
    assert (CT.merge z == E.Normal (Some (h,i,c,s),(u,db)));
    assert (tail_score pr dh limit parse a random (E.Normal (Some (h,i,c,s),(u,db))) ==
      D.probability (E.run (Test.challenge_tail a random (Some (h,i,c,s))) (Cut.step pr dh 0 limit parse) (u,db)) (E.resolve false)) by (FStar.Tactics.trefl ());
    assert (Cut.step pr dh 0 limit parse == CT.interpret (Out.implementation (Sim.simulate pr dh 0 limit parse)) Out.step) by (FStar.Tactics.trefl ());
    tail_value (Sim.simulate pr dh 0 limit parse) u db a random h i c s

let ideal (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:Test.prefix)
  (a:N.adversary) (random:bool) =
  Filter.win (Sim.observe pr dh 0 limit parse (Test.challenge_program p a random) false)

private let sound_at (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:Test.prefix)
  (sc:E.result (option Test.target & (Sim.state & Out.state)) -> Tot real) :
  Lemma (D.expect (E.run (Test.reduced pr dh limit parse p) Out.step Out.initial) (fun z -> sc (CT.merge z)) ==
    D.expect (Test.ideal_prefix pr dh limit parse p) sc) =
  CT.sound p (Test.backend pr dh limit parse) Out.step Sim.initial Out.initial sc;
  assert (Test.ideal_prefix pr dh limit parse p == E.run p (CT.interpret (Test.backend pr dh limit parse) Out.step)
    (Sim.initial,Out.initial)) by (FStar.Tactics.trefl ())

private let observed_at (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:Test.prefix)
  (a:N.adversary) (random:bool) :
  Lemma (ideal pr dh limit parse p a random == D.expect (Test.ideal_prefix pr dh limit parse p) (tail_score pr dh limit parse a random)) =
  let step = Cut.step pr dh 0 limit parse in let init = Sim.initial,Out.initial in
  let prog = Test.challenge_program p a random in let k = Test.challenge_tail a random in
  Cut.observe pr dh 0 limit parse prog false (D.indicator Filter.accepts);
  D.expect_ext (E.run prog step init) (fun z -> D.indicator Filter.accepts (E.resolve false z)) (D.indicator (E.resolve false));
  assert (ideal pr dh limit parse p a random == D.expect (Sim.observe pr dh 0 limit parse prog false) (D.indicator Filter.accepts));
  assert (ideal pr dh limit parse p a random == D.expect (E.run prog step init) (D.indicator (E.resolve false)));
  Bind.bound_run p k step init (D.indicator (E.resolve false));
  assert (ideal pr dh limit parse p a random == D.expect (E.run p step init) (Bind.scored k step (D.indicator (E.resolve false))));
  assert (D.expect (Test.ideal_prefix pr dh limit parse p) (tail_score pr dh limit parse a random) ==
    D.expect (E.run p (Cut.step pr dh 0 limit parse) (Sim.initial,Out.initial))
      (Bind.scored (Test.challenge_tail a random) (Cut.step pr dh 0 limit parse) (D.indicator (E.resolve false)))) by (FStar.Tactics.trefl ())

let reduced_score (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:Test.prefix)
  (a:N.adversary) (random:bool) :
  Lemma (ideal pr dh limit parse p a random ==
    D.expect (E.run (Test.reduced pr dh limit parse p) Out.step Out.initial) (SS.score (pick a) random)) =
  let sc = tail_score pr dh limit parse a random in
  observed_at pr dh limit parse p a random; sound_at pr dh limit parse p sc;
  let d = E.run (Test.reduced pr dh limit parse p) Out.step Out.initial in
  coherent_run #outcome (Test.reduced pr dh limit parse p);
  FStar.Classical.forall_intro (FStar.Classical.move_requires (leaf pr dh limit parse a random));
  D.supported_mono d (Ho.outcome #outcome (coherent_after #outcome)) (fun z -> sc (CT.merge z) == SS.score (pick a) random z);
  D.expect_supported_ext d (fun z -> sc (CT.merge z)) (SS.score (pick a) random)

let empty_lonely () : Lemma (Cp.lonely Out.initial /\ Ref.size Out.initial == 0) = ()

let middle (n:nat) : real = SS.sealed_budget (QC.output_budget n) 0

// Joint secrecy in the ideal Core world, for every unread prefix and any
// nomination it makes.
let ideal_secrecy (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript)
  (p:Test.prefix{unread p}) (n:nat{Q.bounded p n}) (a:N.adversary) :
  Lemma (G.gap_le (ideal pr dh limit parse p a false) (ideal pr dh limit parse p a true) (middle n)) =
  let code = Test.reduced pr dh limit parse p in
  assert (Test.reduced pr dh limit parse p == CT.reduce p (Out.implementation (Sim.simulate pr dh 0 limit parse)) Sim.initial) by (FStar.Tactics.trefl ());
  reduce (Sim.simulate pr dh 0 limit parse) p Sim.initial;
  QC.reduce pr dh 0 limit parse p n Sim.initial;
  empty_lonely ();
  reduced_score pr dh limit parse p a false; reduced_score pr dh limit parse p a true;
  SS.secrecy code (QC.output_budget n) Out.initial (pick a)

let hop (limit:nat) (pre:DR.stage -> Tot real) (entry sodh xtr xpd hash endpoint_hash early outputs:real) : real =
  (DR.cost pre +. RH.chain_cost limit entry sodh xtr xpd hash) +. (endpoint_hash +. (early +. outputs))

let real_game (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (p:Test.prefix) (a:N.adversary) (random:bool) =
  Filter.win (TLS.Check.observe pr parse dh Core.real_policy false 0 (Test.challenge_program p a random) false)

// The real Core challenge: two computational hops around the sealed bound.
let security (p:Test.prefix{unread p}) (a:N.adversary) (n:nat{Q.bounded p n}) (limit:nat{2*(n+2) <= limit})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (pre:DR.stage -> Tot real) (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires forall random. let prog = Test.challenge_program p a random in
    DR.assumptions pr parse dh 0 limit prog false pre /\
    (forall bit. RH.assumptions (RH.context pr parse dh 0 limit prog false bit) entry sodh xtr xpd hash) /\
    (forall bit. ER.assumptions (RH.context pr parse dh 0 limit prog false bit) endpoint_hash early outputs))
    (ensures (let e = hop limit pre entry sodh xtr xpd hash endpoint_hash early outputs in
      G.gap_le (real_game pr dh parse p a false) (real_game pr dh parse p a true) (e +. middle n +. e))) =
  ideal_secrecy pr dh limit parse p n a;
  let same (d:D.dist bool) : Lemma (Filter.win d == D.probability d (fun b -> b)) =
    D.expect_ext d (D.indicator Filter.accepts) (D.indicator (fun b -> b)) in
  same (Sim.observe pr dh 0 limit parse (Test.challenge_program p a false) false);
  same (Sim.observe pr dh 0 limit parse (Test.challenge_program p a true) false);
  same (TLS.Check.observe pr parse dh Core.real_policy false 0 (Test.challenge_program p a false) false);
  same (TLS.Check.observe pr parse dh Core.real_policy false 0 (Test.challenge_program p a true) false);
  Test.computational p a n limit pr parse dh pre entry sodh xtr xpd hash endpoint_hash early outputs (middle n)
