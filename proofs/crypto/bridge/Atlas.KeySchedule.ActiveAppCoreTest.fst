module Atlas.KeySchedule.ActiveAppCoreTest

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module Ag = Atlas.KeySchedule.ActiveAgreement
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module Nom = Atlas.KeySchedule.ActiveAppNomination
module T = Atlas.KeySchedule.ActiveChronology
module A = Atlas.KeySchedule.Adaptive
module Exec = Atlas.KeySchedule.AdaptiveExecution
module Mat = Atlas.KeySchedule.Derivations
module Plan = Atlas.KeySchedule.Plan
module Sch = Atlas.KeySchedule.NoPSKExecution
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.Encoding
module H = TLS.Handles
module K = TLS.Store
module Core = TLS.Core
module B = TLS.Components
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module Filter = Atlas.KeySchedule.TerminalFilter
module Fin = TLS13.Wire.Generated.Finished
module Bytes = TLS13.Bytes
module L = FStar.List.Tot


let bit (v:E.result (bool & B.state)) = E.resolve false v

private let sampled (d:D.dist bool) (handler:E.handler Core.request Core.response B.state) (s:B.state) :
  Lemma (D.probability (E.run (O.sample d) handler s) bit == Filter.win d) =
  E.run_sample d handler s (D.indicator bit);
  D.expect_ext d (fun b -> D.indicator bit (E.Normal (b,s))) (D.indicator Filter.accepts)

module Tr = Atlas.KeySchedule.Transcript
module CP = Atlas.KeySchedule.Checkpoints
module Seq = FStar.Seq
module Msg = TLS13.Messages
module Wire = TLS13.Wire.Spec
module Ex = Atlas.KeySchedule.X25519
module Gen = Atlas.KeySchedule.DHExecution

let compatible (limit:nat) (parse:TLS.Check.transcript{Tr.agrees limit parse}) (m:Ag.flight{Ag.local_hellos m}) (tag:Fin.finished) :
  Lemma (requires Bytes.length (Ag.hellos m) <= limit /\ Bytes.length (Ag.finished m tag) <= limit)
    (ensures Sch.compatible parse (DH.encode m.client_public) (DH.encode m.server_public)
      (X.from_bytes (Ag.hellos m)) (X.from_bytes (Ag.finished m tag))) =
  let h = Ag.hellos m in let sf = Wire.serialize_handshake (Msg.Finished tag) in
  CP.hello_prefix m.ch m.sh Seq.empty; Seq.append_empty_r h;
  Seq.append_assoc h m.through_cert_suffix m.cv_wire;
  Seq.append_assoc h (Bytes.append m.through_cert_suffix m.cv_wire) sf;
  CP.hello_prefix m.ch m.sh (Bytes.append (Bytes.append m.through_cert_suffix m.cv_wire) sf);
  X.bytes_inverse h; X.bytes_inverse (Ag.finished m tag)

module Pair = Atlas.KeySchedule.ActiveAppFreshPair
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module Sim = TLS.OutputSimulator
module Game = SSProve.Game

module RT = Atlas.KeySchedule.ActiveAppRevealTail
module C = TLS13.Crypto.Spec

// The prefix samples the schedule and nomination inside Core, not as advice
// conditioned on the selected private DH keys. None is the filtered-out mass.
// A target names the nominee, its pair of application addresses, and the
// tickets of the sessions whose keys the native game reveals.
type target = RT.target
type prefix = O.code Core.request Core.response (option target)

let challenge_tail (a:N.adversary) (cap:nat) (random:bool) (v:option target) : A.code = RT.tail a cap random v

let challenge_program (p:prefix) (a:N.adversary) (cap:nat) (random:bool) = O.bind p (challenge_tail a cap random)

private let challenge_budget (p:prefix) (a:N.adversary) (cap:nat) (random:bool) (n:nat{Q.bounded p n}) :
  Lemma (Q.bounded (challenge_program p a cap random) (n+(2+2*cap))) =
  FStar.Classical.forall_intro (RT.tail_bounded a cap random);
  Q.bind p (challenge_tail a cap random) n (2+2*cap)

let budget (n cap:nat) : nat = n+(2+2*cap)

#push-options "--z3rlimit 40"
let computational (p:prefix) (a:N.adversary) (cap:nat) (n:nat{Q.bounded p n}) (limit:nat{2*(n+(2+2*cap)) <= limit})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (pre:DR.stage -> Tot FStar.Real.real) (entry sodh xtr xpd hash endpoint_hash early outputs middle:FStar.Real.real) :
  Lemma (requires (forall random. let prog = challenge_program p a cap random in
    DR.assumptions pr parse dh 0 limit prog false pre /\
    (forall bit. RH.assumptions (RH.context pr parse dh 0 limit prog false bit) entry sodh xtr xpd hash) /\
    (forall bit. ER.assumptions (RH.context pr parse dh 0 limit prog false bit) endpoint_hash early outputs)) /\
    (let ideal random = Sim.observe pr dh 0 limit parse (challenge_program p a cap random) false in
      Game.indistinguishable (ideal false) (ideal true) (fun b -> b) middle))
    (ensures (let real_game random = TLS.Check.observe pr parse dh Core.real_policy false 0 (challenge_program p a cap random) false in
      let hop = (DR.cost pre +. RH.chain_cost limit entry sodh xtr xpd hash) +. (endpoint_hash +. (early +. outputs)) in
      Game.indistinguishable (real_game false) (real_game true) (fun b -> b) (hop +. middle +. hop))) =
  let side random : Lemma (let prog = challenge_program p a cap random in
    Game.indistinguishable (TLS.Check.observe pr parse dh Core.real_policy false 0 prog false)
      (Sim.observe pr dh 0 limit parse prog false) (fun b -> b)
      ((DR.cost pre +. RH.chain_cost limit entry sodh xtr xpd hash) +. (endpoint_hash +. (early +. outputs)))) =
    challenge_budget p a cap random n;
    let m = budget n cap in
    TLS.Security.bound pr parse dh 0 limit m (challenge_program p a cap random) false pre entry sodh xtr xpd hash endpoint_hash early outputs in
  side false; side true
#pop-options

module Out = TLS.OutputFunctionality
module Install = Atlas.KeySchedule.ActiveAppInstall
module CT = SSProve.Context
module W = SSProve.Word

private let honest (k:W.word 256) : A.answer =
  {K.algorithm=Some TLS.Types.SHA256; value=k},true

private let forwarded (sim:Out.simulator Sim.state) (local:Sim.state) (db:Out.state)
  (h:Install.output0) (k:W.word 256{Install.stored h k db}) :
  Lemma (CT.interpret (Out.implementation sim) Out.step (Core.GetOutput h) (local,db) ==
    D.Return (E.Normal (honest k,(local,db)))) =
  Install.read h k db;
  assert (Out.implementation sim (Core.GetOutput h) local == CT.forward (Out.Read h) local);
  assert (E.run (CT.forward (Out.Read h) local) Out.step db ==
    E.bind (Out.step (Out.Read h) db) (fun vs -> D.Return (E.Normal (E.Normal (fst vs,local),snd vs)))) by (FStar.Tactics.trefl ())

private let read_call (#t:Type0) (step:E.handler Core.request Core.response t) (st:t)
  (h:H.output_handle) (v:A.answer{step (Core.GetOutput h) st == D.Return (E.Normal (v,st))}) (k:A.answer -> A.code) :
  Lemma (E.run (O.Call (Core.GetOutput h) k) step st == E.run (k v) step st) =
  assert (E.run (O.Call (Core.GetOutput h) k) step st ==
    E.bind (step (Core.GetOutput h) st) (fun vs -> E.run (k (fst vs)) step (snd vs))) by (FStar.Tactics.trefl ())

module Cut = Atlas.KeySchedule.ActivePairSimulatorCut

let ideal_prefix (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix) =
  E.run p (Cut.step pr dh 0 limit parse) (Sim.initial,Out.initial)

module Bind = Atlas.KeySchedule.ActiveAppPlanBind

module Ref = Atlas.KeySchedule.ActiveAppCollisionReference

let backend (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) : Bind.impl =
  Out.implementation (Sim.simulate pr dh 0 limit parse)

let reduced (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix) =
  CT.reduce p (backend pr dh limit parse) Sim.initial

module Budget = Atlas.KeySchedule.ActiveAppReportBudget
module Ho = SSProve.Hoare
module Support = Atlas.KeySchedule.StoppedSupport

module SR = Atlas.KeySchedule.ActiveAppSealedReveal
module SS = Atlas.KeySchedule.ActiveAppSealedSecrecy
module Cp = Atlas.KeySchedule.ActiveAppSealedCoupling
module KS = Atlas.KeySchedule.ActiveAppKeyStream
module QC = Atlas.KeySchedule.ActiveAppQueryCost
module OS = Atlas.KeySchedule.ActiveOutputSlots
module Log = TLS.Log

// Sealed route. The prefix may be any Core program that never asks for the
// output of a sealed application address; the nominee is whatever pair the
// prefix returns. No address, vacancy, ordering or installation
// certificate is needed: an absent, dishonest or malformed key scores zero
// in both worlds. This is the route `security` uses.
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

private let sealed_after (#a #s:Type0) (sim:Out.simulator s) (q:Core.request) (k:Core.response q -> O.code Core.request Core.response a)
  (v:E.result (Core.response q & s)) : KS.program (E.result (a & s)) =
  match v with | E.Win -> O.Ret E.Win | E.Normal (x,t) -> CT.reduce (k x) (Out.implementation sim) t

private let reduced_call (#a #s:Type0) (sim:Out.simulator s) (q:Core.request) (k:Core.response q -> O.code Core.request Core.response a) (st:s) :
  Lemma (Cp.unread (CT.reduce (O.Call q k) (Out.implementation sim) st) ==
    Cp.unread (O.bind (Out.implementation sim q st) (sealed_after sim q k))) =
  assert (Cp.unread (CT.reduce (O.Call q k) (Out.implementation sim) st) ==
    Cp.unread (O.bind (Out.implementation sim q st) (sealed_after sim q k))) by (FStar.Tactics.trefl ())

let rec reduce (#a #s:Type0) (sim:Out.simulator s) (code:O.code Core.request Core.response a{unread code}) (st:s) :
  Lemma (Cp.unread (CT.reduce code (Out.implementation sim) st)) (decreases code) =
  match code with | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> reduce sim l st; reduce sim r st
  | O.Call q k ->
    core_call q k;
    let each (v:E.result (Core.response q & s)) : Lemma (Cp.unread (sealed_after sim q k v)) =
      match v with | E.Win -> () | E.Normal (x,t) -> reduce sim (k x) t in
    FStar.Classical.forall_intro each;
    request sim q st; bind (Out.implementation sim q st) (sealed_after sim q k);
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

// What the challenge tail scores from a coherent ideal store: the
// sealed-reveal score of the stored values.
private let ideal_read (db:Out.state) (h:H.output_handle) : option A.answer =
  match (db (H.name_of h)).K.keys h with None -> None | Some k -> Some (answer k h)

private let ideal_spec (sim:Out.simulator Sim.state) (local:Sim.state) (db:Out.state) (h:H.output_handle) :
  Lemma (RT.read_spec (CT.interpret (Out.implementation sim) Out.step) (local,db) h (ideal_read db h)) =
  outcome_of sim local db h

private let ideal_value (db:Out.state{OS.coherent db}) (o:Install.app_handle) :
  Lemma (RT.vread (ideal_read db) o == SR.reader db o) =
  match (db (H.name_of o)).K.keys o with
  | None -> ()
  | Some k -> assert (Log.query o (db (H.name_of o)).K.log == Some o)

let tail_value (sim:Out.simulator Sim.state) (local:Sim.state) (db:Out.state{OS.coherent db})
  (a:N.adversary) (cap:nat) (random:bool) (h:N.history) (i:N.sid) (c:Pair.client) (s:Pair.server) (rs:list RT.ticket) :
  Lemma (D.probability (E.run (challenge_tail a cap random (Some (h,i,c,s,rs))) (CT.interpret (Out.implementation sim) Out.step) (local,db))
      (E.resolve false) ==
    (if RT.wf cap c s rs then RT.rcore a random h i rs (L.map (SR.reader db) (RT.flat rs)) (Pair.read c db) (Pair.read s db) else 0.0R)) =
  let step = CT.interpret (Out.implementation sim) Out.step in
  let v = Some (h,i,c,s,rs) in
  assert (D.probability (E.run (challenge_tail a cap random v) step (local,db)) (E.resolve false) ==
    RT.prob (RT.tail a cap random v) step (local,db)) by (FStar.Tactics.trefl ());
  FStar.Classical.forall_intro (ideal_spec sim local db);
  RT.scored step (local,db) (ideal_read db) a cap random h i c s rs;
  ideal_value db c; ideal_value db s;
  FStar.Classical.forall_intro (ideal_value db);
  SR.map_ext (RT.vread (ideal_read db)) (SR.reader db) (RT.flat rs);
  assert (L.map (RT.vread (ideal_read db)) (RT.flat rs) == L.map (SR.reader db) (RT.flat rs));
  assert (RT.opt_value (ideal_read db c) == Pair.read c db /\ RT.opt_value (ideal_read db s) == Pair.read s db)

// The nominee and its reveal tickets are read off the prefix result.
type nominee = Bind.result (option target)
let pick (a:N.adversary) (cap:nat) : SR.pick nominee =
  fun x -> match x with
    | E.Normal (Some (h,i,c,s,rs),_) -> if RT.wf cap c s rs then Some (c,s,RT.flat rs,RT.rtest a h i rs) else None
    | _ -> None

let tail_score (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (a:N.adversary) (cap:nat) (random:bool) =
  Bind.scored (challenge_tail a cap random) (Cut.step pr dh 0 limit parse) (D.indicator (E.resolve false))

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
  (cap:nat) (random:bool) (z:E.result (nominee & Out.state)) :
  Lemma (requires Ho.outcome #nominee (coherent_after #nominee) z)
    (ensures tail_score pr dh limit parse a cap random (CT.merge z) == SR.score (pick a cap) random z) =
  match z with
  | E.Win | E.Normal (E.Win,_) | E.Normal (E.Normal (None,_),_) -> ()
  | E.Normal (E.Normal (Some (h,i,c,s,rs),u),db) ->
    let step = Cut.step pr dh 0 limit parse in
    assert (CT.merge z == E.Normal (Some (h,i,c,s,rs),(u,db)));
    assert (tail_score pr dh limit parse a cap random (E.Normal (Some (h,i,c,s,rs),(u,db))) ==
      D.probability (E.run (challenge_tail a cap random (Some (h,i,c,s,rs))) (Cut.step pr dh 0 limit parse) (u,db)) (E.resolve false)) by (FStar.Tactics.trefl ());
    assert (Cut.step pr dh 0 limit parse == CT.interpret (Out.implementation (Sim.simulate pr dh 0 limit parse)) Out.step) by (FStar.Tactics.trefl ());
    tail_value (Sim.simulate pr dh 0 limit parse) u db a cap random h i c s rs;
    if RT.wf cap c s rs then RT.strip_apart c s (RT.flat rs)

let ideal (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix)
  (a:N.adversary) (cap:nat) (random:bool) =
  Filter.win (Sim.observe pr dh 0 limit parse (challenge_program p a cap random) false)

private let sound_at (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix)
  (sc:E.result (option target & (Sim.state & Out.state)) -> Tot FStar.Real.real) :
  Lemma (D.expect (E.run (reduced pr dh limit parse p) Out.step Out.initial) (fun z -> sc (CT.merge z)) ==
    D.expect (ideal_prefix pr dh limit parse p) sc) =
  CT.sound p (backend pr dh limit parse) Out.step Sim.initial Out.initial sc;
  assert (ideal_prefix pr dh limit parse p == E.run p (CT.interpret (backend pr dh limit parse) Out.step)
    (Sim.initial,Out.initial)) by (FStar.Tactics.trefl ())

private let observed_at (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix)
  (a:N.adversary) (cap:nat) (random:bool) :
  Lemma (ideal pr dh limit parse p a cap random == D.expect (ideal_prefix pr dh limit parse p) (tail_score pr dh limit parse a cap random)) =
  let step = Cut.step pr dh 0 limit parse in let init = Sim.initial,Out.initial in
  let prog = challenge_program p a cap random in let k = challenge_tail a cap random in
  Cut.observe pr dh 0 limit parse prog false (D.indicator Filter.accepts);
  D.expect_ext (E.run prog step init) (fun z -> D.indicator Filter.accepts (E.resolve false z)) (D.indicator (E.resolve false));
  assert (ideal pr dh limit parse p a cap random == D.expect (Sim.observe pr dh 0 limit parse prog false) (D.indicator Filter.accepts));
  assert (ideal pr dh limit parse p a cap random == D.expect (E.run prog step init) (D.indicator (E.resolve false)));
  Bind.bound_run p k step init (D.indicator (E.resolve false));
  assert (ideal pr dh limit parse p a cap random == D.expect (E.run p step init) (Bind.scored k step (D.indicator (E.resolve false))));
  assert (D.expect (ideal_prefix pr dh limit parse p) (tail_score pr dh limit parse a cap random) ==
    D.expect (E.run p (Cut.step pr dh 0 limit parse) (Sim.initial,Out.initial))
      (Bind.scored (challenge_tail a cap random) (Cut.step pr dh 0 limit parse) (D.indicator (E.resolve false)))) by (FStar.Tactics.trefl ())

let reduced_score (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix)
  (a:N.adversary) (cap:nat) (random:bool) :
  Lemma (ideal pr dh limit parse p a cap random ==
    D.expect (E.run (reduced pr dh limit parse p) Out.step Out.initial) (SR.score (pick a cap) random)) =
  let sc = tail_score pr dh limit parse a cap random in
  observed_at pr dh limit parse p a cap random; sound_at pr dh limit parse p sc;
  let d = E.run (reduced pr dh limit parse p) Out.step Out.initial in
  coherent_run #nominee (reduced pr dh limit parse p);
  FStar.Classical.forall_intro (FStar.Classical.move_requires (leaf pr dh limit parse a cap random));
  D.supported_mono d (Ho.outcome #nominee (coherent_after #nominee)) (fun z -> sc (CT.merge z) == SR.score (pick a cap) random z);
  D.expect_supported_ext d (fun z -> sc (CT.merge z)) (SR.score (pick a cap) random)

let empty_lonely () : Lemma (Cp.lonely Out.initial /\ Ref.size Out.initial == 0) = ()

let middle (n:nat) : FStar.Real.real = SS.sealed_budget (QC.output_budget n) 0

// Joint secrecy in the ideal Core world, for every unread prefix and any
// nomination it makes.
let ideal_secrecy (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript)
  (p:prefix{unread p}) (n:nat{Q.bounded p n}) (a:N.adversary) (cap:nat) :
  Lemma (Game.gap_le (ideal pr dh limit parse p a cap false) (ideal pr dh limit parse p a cap true) (middle n)) =
  let code = reduced pr dh limit parse p in
  assert (reduced pr dh limit parse p == CT.reduce p (Out.implementation (Sim.simulate pr dh 0 limit parse)) Sim.initial) by (FStar.Tactics.trefl ());
  reduce (Sim.simulate pr dh 0 limit parse) p Sim.initial;
  QC.reduce pr dh 0 limit parse p n Sim.initial;
  empty_lonely ();
  reduced_score pr dh limit parse p a cap false; reduced_score pr dh limit parse p a cap true;
  SR.secrecy code (QC.output_budget n) Out.initial (pick a cap)

noeq type reduction (t:Type0) = {
  pr:TLS.Crypto.primitives; dh:Core.dh; limit:nat; parse:TLS.Check.transcript;
  before:O.code Core.request Core.response t; after:t -> prefix;
  reveals:nat;
  queries:n:nat{Q.bounded (O.bind before after) n /\ 2*(n+(2+2*reveals)) <= limit};
  pair:t -> Pair.client & Pair.server; fuel:t -> nat;
  adversary:N.adversary; preprocess:DR.stage -> Tot FStar.Real.real;
  entry:FStar.Real.real; sodh:FStar.Real.real; xtr:FStar.Real.real; xpd:FStar.Real.real;
  hash:FStar.Real.real; endpoint_hash:FStar.Real.real; early:FStar.Real.real; outputs:FStar.Real.real
}

let program_at (#t:Type0) (r:reduction t) (random:bool) =
  challenge_program (O.bind r.before r.after) r.adversary r.reveals random

let real_at (#t:Type0) (r:reduction t) (random:bool) =
  Filter.win (TLS.Check.observe r.pr r.parse r.dh Core.real_policy false 0 (program_at r random) false)

// The only scheduler obligation is syntactic: the composed prefix never
// requests a sealed application output. The pair/fuel fields serve the
// older cut route (`adaptive_middle`), which `security` no longer uses.
let certified (#t:Type0) (r:reduction t) =
  unread (O.bind r.before r.after) /\
  (forall random. let prog = program_at r random in
    DR.assumptions r.pr r.parse r.dh 0 r.limit prog false r.preprocess /\
    (forall bit. RH.assumptions (RH.context r.pr r.parse r.dh 0 r.limit prog false bit) r.entry r.sodh r.xtr r.xpd r.hash) /\
    (forall bit. ER.assumptions (RH.context r.pr r.parse r.dh 0 r.limit prog false bit) r.endpoint_hash r.early r.outputs))

let middle_cost (#t:Type0) (r:reduction t) = middle r.queries
let cost (#t:Type0) (r:reduction t) =
  let hop = (DR.cost r.preprocess +. RH.chain_cost r.limit r.entry r.sodh r.xtr r.xpd r.hash) +.
    (r.endpoint_hash +. (r.early +. r.outputs)) in
  hop +. middle_cost r +. hop

let security (#t:Type0) (r:reduction t{certified r}) :
  Lemma (Game.gap_le (real_at r false) (real_at r true) (cost r)) =
  let p = O.bind r.before r.after in
  ideal_secrecy r.pr r.dh r.limit r.parse p r.queries r.adversary r.reveals;
  let same random : Lemma (let d = Sim.observe r.pr r.dh 0 r.limit r.parse (program_at r random) false in
    Filter.win d == D.probability d (fun b -> b)) =
    D.expect_ext (Sim.observe r.pr r.dh 0 r.limit r.parse (program_at r random) false)
      (D.indicator Filter.accepts) (D.indicator (fun b -> b)) in
  same false; same true;
  computational p r.adversary r.reveals r.queries r.limit r.pr r.parse r.dh r.preprocess r.entry r.sodh r.xtr r.xpd
    r.hash r.endpoint_hash r.early r.outputs (middle_cost r);
  let eq random : Lemma (real_at r random == D.probability
    (TLS.Check.observe r.pr r.parse r.dh Core.real_policy false 0 (program_at r random) false) (fun b -> b)) =
    D.expect_ext (TLS.Check.observe r.pr r.parse r.dh Core.real_policy false 0 (program_at r random) false)
      (D.indicator Filter.accepts) (D.indicator (fun b -> b)) in
  eq false; eq true

module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Store = Atlas.KeySchedule.ActiveAppReportStore

type real_end = E.result (option target & B.state)
let head (#s:Type0) (j:nat) (st:T.state s) (i:N.sid) : option (N.history & N.sid & Pair.client & Pair.server) =
  match Pick.nominated st i with
  | Some v -> if Index.index st i = Some j then let c,s = Pick.addresses v in Some (st.world.public_log,i,c,s) else None
  | None -> None

let real_rows (v:N.agreement) (db:B.state) =
  let c,s = Pick.addresses v in
  (db.stores TLS.Types.CAT).keys c == Some {K.value=X.encode v.app.client_app;honest=true} /\
  (db.stores TLS.Types.SAT).keys s == Some {K.value=X.encode v.app.server_app;honest=true}

// This runs the actual commands; their witnesses describe the post-state
// only and are not supplied to the Core program.
let installed_schedule (point:N.point) (client:Ag.local{Ag.client client})
  (server:Ag.local{Ag.server server /\ Ag.same_hellos client.messages server.messages}) (tag:Fin.finished)
  (limit:nat{Bytes.length (Ag.hellos server.messages) <= limit /\ Bytes.length (Ag.finished server.messages tag) <= limit})
  (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit pr}) (parse:TLS.Check.transcript{Tr.agrees limit parse})
  (f:Ex.functions{Ex.realizes f}) :
  Lemma (let msg = server.messages in let x = DH.encode msg.client_public in let y = DH.encode msg.server_public in
    let hello = X.from_bytes (Ag.hellos msg) in let fin = X.from_bytes (Ag.finished msg tag) in
    let r = Sch.make_nodes x y hello fin in let db = Gen.combined f client.seed server.seed in
    let next = Plan.finish pr db (Sch.witnesses r (Mat.no_psk pr (X.encode server.shared) hello fin)) in
    E.run (Plan.program (Sch.commands r)) (Plan.checked_handler pr parse (DH.completion f)) db == D.Return (E.Normal ((),next)) /\
    real_rows (Ag.observation point server tag) next) =
  let msg = server.messages in let x = DH.encode msg.client_public in let y = DH.encode msg.server_public in
  let hello = X.from_bytes (Ag.hellos msg) in let fin = X.from_bytes (Ag.finished msg tag) in
  let r = Sch.make_nodes x y hello fin in let db = Gen.combined f client.seed server.seed in
  TLS13.Crypto.Spec.lemma_x25519_shared_agreement client.seed server.seed msg.client_public msg.server_public;
  DH.roundtrip client.seed; DH.roundtrip msg.server_public;
  assert (f.public client.seed == msg.client_public /\ f.public server.seed == msg.server_public);
  assert (f.shared client.seed msg.server_public == Some server.shared);
  Sch.initialized pr f client.seed server.seed;
  compatible limit parse msg tag;
  let shared = X.encode server.shared in let mat = Mat.no_psk pr shared hello fin in let es = Sch.witnesses r mat in
  Sch.materialized pr db x y shared hello fin r; Sch.authorized parse x y hello fin r;
  Sch.commands_match r mat;
  let allowed (e:Plan.entry) : Lemma (L.mem e es ==> Plan.authorized parse e.operation) =
    if L.mem e es then Plan.operation_member e es in
  FStar.Classical.forall_intro allowed; Plan.run_checked pr parse (DH.completion f) db es;
  Mat.correspondence limit pr server.shared (Ag.hellos msg) (Ag.finished msg tag);
  Pick.local_addresses point server tag

module Shared = Atlas.KeySchedule.ActiveSharedSchedule

let shared_install (point:N.point) (server:Ag.local{Ag.server server}) (tag:Fin.finished)
  (limit:nat{Bytes.length (Ag.hellos server.messages) <= limit /\ Bytes.length (Ag.finished server.messages tag) <= limit})
  (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit pr}) (parse:TLS.Check.transcript{Tr.agrees limit parse})
  (dh:Core.dh) (db:B.state{Shared.valid pr db}) :
  Lemma (requires (let msg = server.messages in Atlas.KeySchedule.CoreLink.roots db
    (H.dh_handle (DH.encode msg.client_public) (DH.encode msg.server_public)) {K.value=X.encode server.shared;honest=true}))
    (ensures (let msg = server.messages in let hello = X.from_bytes (Ag.hellos msg) in let fin = X.from_bytes (Ag.finished msg tag) in
      let r = Sch.make_nodes (DH.encode msg.client_public) (DH.encode msg.server_public) hello fin in
      let next = Shared.finish pr db (Sch.witnesses r (Mat.no_psk pr (X.encode server.shared) hello fin)) in
      E.run (Plan.program (Sch.commands r)) (Plan.checked_handler pr parse dh) db == D.Return (E.Normal ((),next)) /\
      real_rows (Ag.observation point server tag) next /\ Shared.valid pr next)) =
  let msg = server.messages in let x = DH.encode msg.client_public in let y = DH.encode msg.server_public in
  let hello = X.from_bytes (Ag.hellos msg) in let fin = X.from_bytes (Ag.finished msg tag) in
  let r = Sch.make_nodes x y hello fin in compatible limit parse msg tag;
  Shared.materialized pr parse dh db x y (X.encode server.shared) hello fin r;
  Mat.correspondence limit pr server.shared (Ag.hellos msg) (Ag.finished msg tag);
  Pick.local_addresses point server tag;
  let m = Mat.no_psk pr (X.encode server.shared) hello fin in
  let next = Shared.finish pr db (Sch.witnesses r m) in
  assert ((next.stores TLS.Types.CAT).keys (Plan.address r.client_application) == Some {K.value=m.client_application;honest=true} /\
    (next.stores TLS.Types.SAT).keys (Plan.address r.server_application) == Some {K.value=m.server_application;honest=true});
  assert (Pick.addresses (Ag.observation point server tag) == (Plan.address r.client_application,Plan.address r.server_application));
  let v = Ag.observation point server tag in
  assert (m.client_application == X.encode v.app.client_app /\ m.server_application == X.encode v.app.server_app);
  assert (real_rows v next)

let shared_suffix (#a:Type0) (v:N.agreement) (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript)
  (dh:Core.dh) (db:B.state{Shared.valid pr db /\ real_rows v db}) (p:O.code Core.request Core.response a) :
  Lemma (D.supported (E.run p (Plan.checked_handler pr parse dh) db)
    (SSProve.Hoare.outcome #a (fun _ next -> real_rows v next))) =
  let c,s = Pick.addresses v in
  let one (z:E.result (a & B.state)) : Lemma (SSProve.Hoare.outcome #a (fun _ next -> TLS.StateExtension.extends db next) z ==>
    SSProve.Hoare.outcome #a (fun _ next -> real_rows v next) z) =
    match z with | E.Win -> () | E.Normal (_,next) -> if TLS.StateExtension.extends db next then (
      TLS.StateExtension.lookup db next TLS.Types.CAT c {K.value=X.encode v.app.client_app;honest=true};
      TLS.StateExtension.lookup db next TLS.Types.SAT s {K.value=X.encode v.N.app.N.server_app;honest=true}) in
  Shared.suffix pr parse dh db p; FStar.Classical.forall_intro one;
  D.supported_mono (E.run p (Plan.checked_handler pr parse dh) db)
    (SSProve.Hoare.outcome #a (fun _ next -> TLS.StateExtension.extends db next))
    (SSProve.Hoare.outcome #a (fun _ next -> real_rows v next))

// The tickets name the revealed sessions and their installed addresses.
let rec known (#s:Type0) (st:T.state s) (rs:list RT.ticket) : option (list (N.sid & N.app_keys)) =
  match rs with
  | [] -> Some []
  | (j,_,_)::t -> (match Pick.nominated st j,known st t with
    | Some v,Some l -> Some ((j,v.N.app)::l)
    | _ -> None)

let rec ticket_rows (#s:Type0) (st:T.state s) (rs:list RT.ticket) (db:B.state) : prop =
  match rs with
  | [] -> True
  | (j,c,s)::t -> (match Pick.nominated st j with
    | Some v -> Pick.addresses v == (c,s) /\ real_rows v db
    | None -> False) /\ ticket_rows st t db

let tickets_ok (#t:Type0) (cap:nat) (st:T.state t) (i:N.sid) (c:Pair.client) (s:Pair.server) (rs:list RT.ticket) (db:B.state) : prop =
  RT.wf cap c s rs /\ ticket_rows st rs db /\
  (match known st rs with Some l -> RT.rebuild l == N.revealed st.world i | None -> False)

let corresponds (#s:Type0) (cap:nat) (j:nat) (v:Store.terminal s) (z:real_end) : prop =
  let st,i = v in let t = head j st i in match z with
  | E.Win -> t == None
  | E.Normal (u,db) -> (match t,u with
    | None,None -> True
    | Some (h,i',c,s),Some (h',i'',c',s',rs) -> h' == h /\ i'' == i' /\ c' == c /\ s' == s /\
      tickets_ok cap st i c s rs db /\ (match Pick.nominated st i with | None -> False | Some w -> real_rows w db)
    | _ -> False)

let checked_prefix (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (p:prefix) =
  E.run p (Plan.checked_handler pr parse dh) B.initial

let checked_score (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (a:N.adversary) (cap:nat) (random:bool) =
  Bind.scored (challenge_tail a cap random) (Plan.checked_handler pr parse dh) (D.indicator bit)

// The real store, read through the checked handler.
let rreal (db:B.state) (o:H.output_handle) : option A.answer =
  match (db.stores (H.name_of o)).keys o with Some k -> Some (Exec.answer o k) | None -> None

private let rreal_spec (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (db:B.state) (o:H.output_handle) :
  Lemma (requires Some? (rreal db o)) (ensures RT.read_spec (Plan.checked_handler pr parse dh) db o (rreal db o)) =
  let Some k = (db.stores (H.name_of o)).keys o in Exec.get pr parse dh db o k

private let honest_value (db:B.state) (o:H.output_handle) (x:C.secret) :
  Lemma (requires (db.stores (H.name_of o)).keys o == Some {K.value=X.encode x;honest=true})
    (ensures Some? (rreal db o) /\ RT.vread (rreal db) o == Some x) =
  Exec.answer_value o {K.value=X.encode x;honest=true}; X.decode_encode x

private let rec ticket_values (#s:Type0) (st:T.state s) (rs:list RT.ticket) (db:B.state) :
  Lemma (requires ticket_rows st rs db)
    (ensures (forall o. L.mem o (RT.flat rs) ==> Some? (rreal db o)) /\
      RT.pairs rs (L.map (RT.vread (rreal db)) (RT.flat rs)) == known st rs) (decreases rs) =
  match rs with
  | [] -> ()
  | (j,c,s)::t ->
    let Some v = Pick.nominated st j in
    honest_value db c v.N.app.N.client_app; honest_value db s v.N.app.N.server_app;
    ticket_values st t db;
    assert ({N.client_app=v.N.app.N.client_app;N.server_app=v.N.app.N.server_app} == v.N.app)

private let prob_is (#t:Type0) (code:A.code) (step:E.handler Core.request Core.response t) (st:t) :
  Lemma (RT.prob code step st == D.expect (E.run code step st) (D.indicator (E.resolve false))) = ()

private let real_leaf (#s:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (a:N.adversary)
  (cap:nat) (random:bool) (j:nat) (st:T.state s) (i:N.sid) (z:real_end{corresponds cap j (st,i) z}) :
  Lemma (checked_score pr dh parse a cap random z == Index.at a random j st i) =
  match z with
  | E.Win | E.Normal (None,_) -> (match Pick.nominated st i with | Some _ | None -> ())
  | E.Normal (Some (h,id,c,s,rs),db) ->
    let Some v = Pick.nominated st i in Pick.eligible st i;
    let step = Plan.checked_handler pr parse dh in
    let run = E.run (challenge_tail a cap random (Some (h,id,c,s,rs))) step db in
    assert (checked_score pr dh parse a cap random (E.Normal (Some (h,id,c,s,rs),db)) ==
      D.probability (E.run (challenge_tail a cap random (Some (h,id,c,s,rs))) (Plan.checked_handler pr parse dh) db) bit) by (FStar.Tactics.trefl ());
    D.expect_ext run (D.indicator bit) (D.indicator (E.resolve false));
    prob_is (RT.tail a cap random (Some (h,id,c,s,rs))) step db;
    honest_value db c v.N.app.N.client_app; honest_value db s v.N.app.N.server_app;
    ticket_values st rs db;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (rreal_spec pr dh parse db));
    RT.scored step db (rreal db) a cap random h id c s rs;
    let Some l = known st rs in
    let ws = L.map (RT.vread (rreal db)) (RT.flat rs) in
    assert (RT.rtest a h id rs ws == Pair.observe a h id (RT.rebuild l));
    assert ({N.client_app=v.N.app.N.client_app;N.server_app=v.N.app.N.server_app} == v.N.app);
    if random then Pair.random_answer a st.world i

let checked_observe (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (p:prefix)
  (a:N.adversary) (cap:nat) (random:bool) :
  Lemma (Filter.win (TLS.Check.observe pr parse dh Core.real_policy false 0 (challenge_program p a cap random) false) ==
    D.expect (checked_prefix pr dh parse p) (checked_score pr dh parse a cap random)) =
  let prog = challenge_program p a cap random in
  let linked = O.link prog (TLS.Check.implementation parse dh false 0) in
  E.observe_return linked (B.step pr Core.real_policy) B.initial false;
  D.expect_map_as (E.run linked (B.step pr Core.real_policy) B.initial) (E.resolve false) (D.indicator Filter.accepts) (D.indicator bit);
  assert (TLS.Check.observe pr parse dh Core.real_policy false 0 prog false ==
    E.observe (O.link prog (TLS.Check.implementation parse dh false 0)) (B.step pr Core.real_policy) (D.Return B.initial) false) by (FStar.Tactics.trefl ());
  Plan.interpret_checked pr parse dh B.initial prog (D.indicator bit);
  Bind.bound_run p (challenge_tail a cap random) (Plan.checked_handler pr parse dh) B.initial (D.indicator bit);
  assert (Filter.win (TLS.Check.observe pr parse dh Core.real_policy false 0 prog false) ==
    D.probability (E.run linked (B.step pr Core.real_policy) B.initial) bit);
  assert (Filter.win (TLS.Check.observe pr parse dh Core.real_policy false 0 prog false) ==
    D.probability (E.run prog (Plan.checked_handler pr parse dh) B.initial) bit);
  assert (D.expect (checked_prefix pr dh parse p) (checked_score pr dh parse a cap random) ==
    D.expect (E.run p (Plan.checked_handler pr parse dh) B.initial)
      (Bind.scored (challenge_tail a cap random) (Plan.checked_handler pr parse dh) (D.indicator bit))) by (FStar.Tactics.trefl ())

type joined (s:Type0) = Store.terminal s & real_end
let native_end (#s:Type0) (z:joined s) = fst z
let core_end (#s:Type0) (z:joined s) = snd z
let native_score (#s:Type0) (a:N.adversary) (random:bool) (j:nat) (v:Store.terminal s) =
  Index.at a random j (fst v) (snd v)

let native_prefix (#s:Type0) (d:D.dist (T.state s)) (a:N.adversary) = D.bind d (Store.named a)
let native_part (#s:Type0) (d:D.dist (T.state s)) (a:N.adversary) (random:bool) (j:nat) :
  Lemma (D.expect (native_prefix d a) (native_score a random j) == Index.part d a random j) =
  let f = native_score #s a random j in let g = Index.at #s a random j in
  let each (st:T.state s) : Lemma (D.expect (Store.named a st) f == Index.choose a g st) =
    D.expect_map_as (a.nominate st.world.public_log) (fun i -> st,i) f (g st) in
  FStar.Classical.forall_intro each; D.expect_bind d (Store.named a) f;
  D.expect_ext d (fun st -> D.expect (Store.named a st) f) (Index.choose a g)

// Both marginals here are real executions. No equality with random keys or
// equality of the entire private states is part of this simulation relation.
let real_simulation (#s:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (p:prefix)
  (a:N.adversary) (cap:nat) (d:D.dist (T.state s)) (j:nat) (law:D.dist (joined s)) =
  D.equivalent (D.map native_end law) (native_prefix d a) /\
  D.equivalent (D.map core_end law) (checked_prefix pr dh parse p) /\
  D.supported law (fun z -> corresponds cap j (fst z) (snd z))

private let transport (#t #u #v:Type0) (d:D.dist t) (l:t -> u) (r:t -> v)
  (dl:D.dist u{D.equivalent (D.map l d) dl}) (dr:D.dist v{D.equivalent (D.map r d) dr})
  (f:u -> Tot FStar.Real.real) (g:v -> Tot FStar.Real.real) :
  Lemma (requires D.supported d (fun x -> f (l x) == g (r x)))
    (ensures D.expect dl f == D.expect dr g) =
  eliminate forall (h:u -> Tot FStar.Real.real). D.expect (D.map l d) h == D.expect dl h with f;
  eliminate forall (h:v -> Tot FStar.Real.real). D.expect (D.map r d) h == D.expect dr h with g;
  D.expect_map_as d l f (fun x -> f (l x)); D.expect_map_as d r g (fun x -> g (r x));
  D.expect_supported_ext d (fun x -> f (l x)) (fun x -> g (r x))

let native_exact (#s:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (p:prefix)
  (a:N.adversary) (cap:nat) (d:D.dist (T.state s)) (j:nat) (law:D.dist (joined s){real_simulation pr dh parse p a cap d j law})
  (random:bool) :
  Lemma (Filter.win (TLS.Check.observe pr parse dh Core.real_policy false 0 (challenge_program p a cap random) false) ==
    Index.part d a random j) =
  let one (z:joined s) : Lemma (corresponds cap j (fst z) (snd z) ==>
    native_score #s a random j (native_end z) == checked_score pr dh parse a cap random (core_end z)) =
    let ((st,i),out) = z in if corresponds cap j (st,i) out then real_leaf pr dh parse a cap random j st i out in
  FStar.Classical.forall_intro one;
  D.supported_mono law (fun z -> corresponds cap j (fst z) (snd z)) (fun z ->
    native_score #s a random j (native_end z) == checked_score pr dh parse a cap random (core_end z));
  transport law (native_end #s) (core_end #s) (native_prefix d a) (checked_prefix pr dh parse p)
    (native_score #s a random j) (checked_score pr dh parse a cap random);
  native_part d a random j; checked_observe pr dh parse p a cap random

let realizes (#s #u:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (j:nat) (r:reduction u) =
  certified r /\ r.adversary == a /\
  (exists law. real_simulation r.pr r.dh r.parse (O.bind r.before r.after) a r.reveals (T.experiment b k a.act) j law)

private let score_ranges (#s:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript)
  (a:N.adversary) (cap:nat) (random:bool) (j:nat) (v:Store.terminal s) (z:real_end) :
  Lemma (let l = native_score a random j v in let h = checked_score pr dh parse a cap random z in
    0.0R <=. l /\ l <=. 1.0R /\ 0.0R <=. h /\ h <=. 1.0R) =
  let st,i = v in D.probability_bounds (Nom.selected a random st.world i) Filter.accepts;
  assert (native_score a random j (st,i) == (if Index.index st i = Some j then
    Filter.win (Nom.selected a random st.world i) else 0.0R)) by (FStar.Tactics.trefl ());
  match z with | E.Win -> () | E.Normal vs ->
    let d = Bind.next (challenge_tail a cap random) (Plan.checked_handler pr parse dh) vs in
    assert (checked_score pr dh parse a cap random (E.Normal vs) ==
      D.probability (Bind.next (challenge_tail a cap random) (Plan.checked_handler pr parse dh) vs) bit) by (FStar.Tactics.trefl ());
    D.probability_bounds d bit

private let mapped_mean (#s #t:Type0) (law:D.dist s) (project:s -> Tot t)
  (target:D.dist t{D.equivalent (D.map project law) target}) (f:t -> Tot FStar.Real.real) :
  Lemma (D.expect target f == D.expect law (fun z -> f (project z))) =
  eliminate forall (g:t -> Tot FStar.Real.real). D.expect (D.map project law) g == D.expect target g with f;
  D.expect_map_as law project f (fun z -> f (project z))

private let sandwich (a b x y e c:FStar.Real.real) :
  Lemma (requires Game.gap_le a x e /\ Game.gap_le b y e /\ Game.gap_le x y c)
    (ensures Game.gap_le a b (c +. 2.0R *. e)) = ()

// Keep the joint trace: a collision at generation need not be observable
// in either terminal marginal, let alone in the public transcript.
let charged_bound (#s #u #w:Type0) (d:D.dist (T.state s)) (j:nat) (r:reduction u{certified r})
  (law:D.dist w) (native:w -> Tot (Store.terminal s)) (core:w -> Tot real_end) (bad:w -> Tot bool) :
  Lemma (requires D.equivalent (D.map native law) (native_prefix d r.adversary) /\
    D.equivalent (D.map core law) (checked_prefix r.pr r.dh r.parse (O.bind r.before r.after)) /\
    D.supported law (fun z -> not (bad z) ==> corresponds r.reveals j (native z) (core z)))
  (ensures Game.gap_le (Index.part d r.adversary false j) (Index.part d r.adversary true j)
    (cost r +. 2.0R *. D.probability law bad)) =
  let p = O.bind r.before r.after in let a = r.adversary in
  let side (random:bool) : Lemma (Game.gap_le (Index.part d a random j) (real_at r random) (D.probability law bad)) =
    let f = native_score #s a random j in let g = checked_score r.pr r.dh r.parse a r.reveals random in
    let l z = f (native z) in let h z = g (core z) in let c = D.indicator bad in
    let close (z:w) : Lemma ((not (bad z) ==> corresponds r.reveals j (native z) (core z)) ==>
      Game.gap_le (l z) (h z) (c z)) =
      let st,i = native z in let out = core z in
      if bad z then score_ranges r.pr r.dh r.parse a r.reveals random j (native z) (core z)
      else if corresponds r.reveals j (st,i) out then real_leaf r.pr r.dh r.parse a r.reveals random j st i out in
    FStar.Classical.forall_intro close;
    D.supported_mono law (fun z -> not (bad z) ==> corresponds r.reveals j (native z) (core z))
      (fun z -> Game.gap_le (l z) (h z) (c z));
    Budget.mix law l h c;
    mapped_mean law native (native_prefix d r.adversary) f;
    mapped_mean law core (checked_prefix r.pr r.dh r.parse (O.bind r.before r.after)) g;
    native_part d a random j; checked_observe r.pr r.dh r.parse p a r.reveals random in
  side false; side true; security r;
  sandwich (Index.part d r.adversary false j) (Index.part d r.adversary true j)
    (real_at r false) (real_at r true) (D.probability law bad) (cost r)

let native_bound (#s #u:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (j:nat) (r:reduction u{realizes b k a j r}) :
  Lemma (let d = T.experiment b k a.act in Game.gap_le (Index.part d a false j) (Index.part d a true j) (cost r)) =
  let p = O.bind r.before r.after in let d = T.experiment b k a.act in
  let close (law:D.dist (joined s){real_simulation r.pr r.dh r.parse p a r.reveals d j law}) :
    Lemma (Game.gap_le (Index.part d a false j) (Index.part d a true j) (cost r)) =
    native_exact r.pr r.dh r.parse p a r.reveals d j law false; native_exact r.pr r.dh r.parse p a r.reveals d j law true; security r in
  eliminate exists law. real_simulation r.pr r.dh r.parse p a r.reveals d j law with (close law)

type reductions (s t u:Type0) = N.setup s -> t -> nat -> reduction u
let at_setup (#s #t #u:Type0) (b:N.limits) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (r:reductions s t u) (j:nat) (z:N.setup s) =
  let (|pub,k|) = z in D.supported coins (fun rho -> realizes b k (f pub rho) j (r z rho j))
let setup_cost (#s #t #u:Type0) (coins:N.law t) (r:reductions s t u) (j:nat) (z:N.setup s) =
  D.expect coins (fun rho -> cost (r z rho j))
let sampled_cost (#s #t #u:Type0) (setup:N.law (N.setup s)) (coins:N.law t) (r:reductions s t u) (j:nat) =
  D.expect setup (setup_cost coins r j)

private let mix_index (#s #t:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (j:nat) (valid:N.setup s -> t -> prop) (charge:N.setup s -> t -> Tot FStar.Real.real)
  (local:(z:N.setup s -> rho:t -> Lemma (let (|pub,k|) = z in let a = f pub rho in
    let d = T.experiment b k a.act in valid z rho ==> Game.gap_le (Index.part d a false j) (Index.part d a true j) (charge z rho)))) :
  Lemma (requires D.supported setup (fun z -> D.supported coins (valid z)))
    (ensures Game.gap_le (Index.per_index b setup coins f false j) (Index.per_index b setup coins f true j)
      (D.expect setup (fun z -> D.expect coins (charge z)))) =
  let outer (z:N.setup s) : Lemma (D.supported coins (valid z) ==> Game.gap_le
    (Index.score_at b coins f false j z) (Index.score_at b coins f true j z) (D.expect coins (charge z))) =
    if D.supported coins (valid z) then (
      let (|pub,k|) = z in
      let point bit rho = let a = f pub rho in Index.part (T.experiment b k a.act) a bit j in
      let loss = charge z in let ok = valid z in
      let one rho : Lemma (ok rho ==> Game.gap_le (point false rho) (point true rho) (loss rho)) =
        local z rho in
      FStar.Classical.forall_intro one; D.supported_mono coins ok (fun rho -> Game.gap_le (point false rho) (point true rho) (loss rho));
      Budget.mix coins (point false) (point true) loss;
      let eq bit : Lemma (Index.score_at b coins f bit j (|pub,k|) == D.expect coins (point bit)) =
        assert (Index.score_at b coins f bit j (|pub,k|) == D.expect coins (fun rho -> let a = f pub rho in
          Index.part (T.experiment b k a.act) a bit j)) by (FStar.Tactics.trefl ());
        D.expect_ext coins (point bit) (fun rho -> let a = f pub rho in Index.part (T.experiment b k a.act) a bit j) in
      eq false; eq true) in
  FStar.Classical.forall_intro outer;
  D.supported_mono setup (fun z -> D.supported coins (valid z)) (fun z -> Game.gap_le
    (Index.score_at b coins f false j z) (Index.score_at b coins f true j z) (D.expect coins (charge z)));
  Budget.mix setup (Index.score_at b coins f false j) (Index.score_at b coins f true j) (fun z -> D.expect coins (charge z));
  Index.per_index_expect b setup coins f false j; Index.per_index_expect b setup coins f true j

let sampled_bound (#s #t #u:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t) (f:N.public_setup -> t -> N.adversary)
  (r:reductions s t u) (j:nat) :
  Lemma (requires D.supported setup (at_setup b coins f r j))
    (ensures Game.gap_le (Index.per_index b setup coins f false j) (Index.per_index b setup coins f true j) (sampled_cost setup coins r j)) =
  let valid (z:N.setup s) rho = let (|pub,k|) = z in realizes b k (f pub rho) j (r z rho j) in
  let local (z:N.setup s) rho : Lemma (let (|pub,k|) = z in let a = f pub rho in let d = T.experiment b k a.act in
    valid z rho ==> Game.gap_le (Index.part d a false j) (Index.part d a true j) (cost (r z rho j))) =
    let (|pub,k|) = z in if valid z rho then native_bound b k (f pub rho) j (r z rho j) in
  let supports (z:N.setup s) : Lemma (at_setup b coins f r j z ==> D.supported coins (valid z)) =
    let (|pub,k|) = z in if at_setup b coins f r j z then (
      assert (at_setup b coins f r j (|pub,k|) == D.supported coins (fun rho -> realizes b k (f pub rho) j (r (|pub,k|) rho j))) by (FStar.Tactics.trefl ());
      D.supported_mono coins (fun rho -> realizes b k (f pub rho) j (r (|pub,k|) rho j)) (valid z)) in
  FStar.Classical.forall_intro supports; D.supported_mono setup (at_setup b coins f r j) (fun z -> D.supported coins (valid z));
  assert (sampled_cost setup coins r j == D.expect setup (fun z -> D.expect coins (fun rho -> cost (r z rho j)))) by (FStar.Tactics.trefl ());
  mix_index b setup coins f j valid (fun z rho -> cost (r z rho j)) local

noeq type trace (s w:Type0) = {
  law:D.dist w; native:w -> Tot (Store.terminal s); core:w -> Tot real_end; bad:w -> Tot bool
}
type traces (s t w:Type0) = N.setup s -> t -> nat -> trace s w
let charge (#s #u #w:Type0) (r:reduction u) (v:trace s w) = cost r +. 2.0R *. D.probability v.law v.bad
let coupled (#s #u #w:Type0) (d:D.dist (T.state s)) (j:nat) (r:reduction u) (v:trace s w) =
  D.equivalent (D.map v.native v.law) (native_prefix d r.adversary) /\
  D.equivalent (D.map v.core v.law) (checked_prefix r.pr r.dh r.parse (O.bind r.before r.after)) /\
  D.supported v.law (fun x -> not (v.bad x) ==> corresponds r.reveals j (v.native x) (v.core x))

let on_trace (#s #u #w:Type0) (d:D.dist (T.state s)) (j:nat) (r:reduction u{certified r}) (v:trace s w{coupled d j r v}) :
  Lemma (Game.gap_le (Index.part d r.adversary false j) (Index.part d r.adversary true j) (charge r v)) =
  charged_bound d j r v.law v.native v.core v.bad

let coupled_at (#s #t #u #w:Type0) (b:N.limits) (f:N.public_setup -> t -> N.adversary)
  (r:reductions s t u) (v:traces s t w) (j:nat) (z:N.setup s) (rho:t) =
  let (|pub,k|) = z in let a = f pub rho in let r = r z rho j in let v = v z rho j in
  certified r /\ r.adversary == a /\
  coupled (T.experiment b k a.act) j r v

let sampled_charge (#s #t #u #w:Type0) (setup:N.law (N.setup s)) (coins:N.law t)
  (r:reductions s t u) (v:traces s t w) (j:nat) =
  D.expect setup (fun z -> D.expect coins (fun rho -> charge (r z rho j) (v z rho j)))

let sampled_charged_bound (#s #t #u #w:Type0) (b:N.limits) (setup:N.law (N.setup s)) (coins:N.law t)
  (f:N.public_setup -> t -> N.adversary) (r:reductions s t u) (v:traces s t w) (j:nat) :
  Lemma (requires D.supported setup (fun z -> D.supported coins (coupled_at b f r v j z)))
    (ensures Game.gap_le (Index.per_index b setup coins f false j) (Index.per_index b setup coins f true j)
      (sampled_charge setup coins r v j)) =
  let local (z:N.setup s) rho : Lemma (let (|pub,k|) = z in let a = f pub rho in let d = T.experiment b k a.act in
    coupled_at b f r v j z rho ==> Game.gap_le (Index.part d a false j) (Index.part d a true j) (charge (r z rho j) (v z rho j))) =
    let (|pub,k|) = z in let a = f pub rho in let tr = v z rho j in
    if coupled_at b f r v j z rho then on_trace (T.experiment b k a.act) j (r z rho j) tr in
  mix_index b setup coins f j (coupled_at b f r v j) (fun z rho -> charge (r z rho j) (v z rho j)) local
