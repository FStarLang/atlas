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

let response (a:N.adversary) (h:N.history) (i:N.sid) (c s:A.answer) : D.dist bool =
  let ck = (fst c).K.value in let sk = (fst s).K.value in
  if snd c && snd s && L.length ck = 256 && L.length sk = 256 then
    a.distinguish h i (Some {N.client_app=X.decode ck;server_app=X.decode sk})
  else D.Abort

let finish (a:N.adversary) (h:N.history) (i:N.sid) (c s:A.answer) : A.code = O.sample (response a h i c s)
let read (a:N.adversary) (h:N.history) (i:N.sid) (r:Sch.nodes) : A.code =
  A.outputs (Plan.address r.client_application) (Plan.address r.server_application) (finish a h i)

let after (a:N.adversary) (h:N.history) (i:N.sid) (r:Sch.nodes) (_:unit) = read a h i r
let program (a:N.adversary) (h:N.history) (i:N.sid) (r:Sch.nodes) : A.code =
  O.bind (Plan.program (Sch.commands r)) (after a h i r)

let bounded (a:N.adversary) (h:N.history) (i:N.sid) (r:Sch.nodes) :
  Lemma (Q.bounded (program a h i r) 11) =
  FStar.Classical.forall_intro_2 (fun c s -> Atlas.KeySchedule.ActiveTrafficFinished.no_calls #Core.request #Core.response (response a h i c s));
  A.outputs_bounded (Plan.address r.client_application) (Plan.address r.server_application) (finish a h i) 0;
  Sch.bounded r; Q.bind (Plan.program (Sch.commands r)) (after a h i r) 9 2

let bit (v:E.result (bool & B.state)) = E.resolve false v

private let sampled (d:D.dist bool) (handler:E.handler Core.request Core.response B.state) (s:B.state) :
  Lemma (D.probability (E.run (O.sample d) handler s) bit == Filter.win d) =
  E.run_sample d handler s (D.indicator bit);
  D.expect_ext d (fun b -> D.indicator bit (E.Normal (b,s))) (D.indicator Filter.accepts)

private let executed (a:N.adversary) (h:N.history) (i:N.sid) (r:Sch.nodes) (p:TLS.Crypto.primitives)
  (parse:TLS.Check.transcript) (dh:Core.dh) (s:B.state) (m:Mat.material) :
  Lemma (requires (let es = Sch.witnesses r m in let next = Plan.finish p s es in
    Plan.ready p s es /\ (forall op. L.mem op (Sch.commands r) ==> Plan.authorized parse op) /\
    (next.stores TLS.Types.CAT).keys (Plan.address r.client_application) == Some {K.value=m.client_application;honest=true} /\
    (next.stores TLS.Types.SAT).keys (Plan.address r.server_application) == Some {K.value=m.server_application;honest=true}))
    (ensures (let left = Exec.answer (Plan.address r.client_application) {K.value=m.client_application;honest=true} in
      let right = Exec.answer (Plan.address r.server_application) {K.value=m.server_application;honest=true} in
      D.probability (E.run (program a h i r) (Plan.checked_handler p parse dh) s) bit == Filter.win (response a h i left right))) =
  let es = Sch.witnesses r m in let next = Plan.finish p s es in let handler = Plan.checked_handler p parse dh in
  let c = Plan.address r.client_application in let sh = Plan.address r.server_application in
  let keyc:K.stored = {value=m.client_application;honest=true} in let keys:K.stored = {value=m.server_application;honest=true} in
  Sch.commands_match r m;
  let allowed (e:Plan.entry) : Lemma (L.mem e es ==> Plan.authorized parse e.operation) =
    if L.mem e es then Plan.operation_member e es in
  FStar.Classical.forall_intro allowed;
  Exec.plan_then p parse dh s es (Sch.commands r) (after a h i r) (D.indicator bit);
  assert (program a h i r == O.bind (Plan.program (Sch.commands r)) (after a h i r)) by (FStar.Tactics.trefl ());
  Exec.outputs p parse dh next c sh keyc keys (finish a h i);
  let left = Exec.answer c keyc in let right = Exec.answer sh keys in
  assert (E.run (read a h i r) handler next == E.run (finish a h i left right) handler next);
  assert (D.probability (E.run (program a h i r) handler s) bit == D.probability (E.run (read a h i r) handler next) bit);
  sampled (response a h i left right) (Plan.checked_handler p parse dh) next;
  assert (finish a h i (Exec.answer c keyc) (Exec.answer sh keys) ==
    O.sample #Core.request #Core.response (response a h i (Exec.answer c keyc) (Exec.answer sh keys))) by (FStar.Tactics.trefl ())

let real (#u:Type0) (a:N.adversary) (st:T.state u) (i:N.sid) (point:N.point) (l:Ag.local) (tag:Fin.finished)
  (limit:nat{Bytes.length (Ag.hellos l.messages) <= limit /\ Bytes.length (Ag.finished l.messages tag) <= limit})
  (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p}) (parse:TLS.Check.transcript) (dh:Core.dh) (s:B.state) :
  Lemma (requires Pick.nominated st i == Some (Ag.observation point l tag) /\
    (let x = DH.encode l.messages.client_public in let y = DH.encode l.messages.server_public in
      Sch.initial s x y (X.encode l.shared) /\
      Sch.compatible parse x y (X.from_bytes (Ag.hellos l.messages)) (X.from_bytes (Ag.finished l.messages tag))))
    (ensures (let r = Sch.make_nodes (DH.encode l.messages.client_public) (DH.encode l.messages.server_public)
      (X.from_bytes (Ag.hellos l.messages)) (X.from_bytes (Ag.finished l.messages tag)) in
      D.probability (E.run (program a st.world.public_log i r) (Plan.checked_handler p parse dh) s) bit ==
        Filter.win (Nom.selected a false st.world i))) =
  let x = DH.encode l.messages.client_public in let y = DH.encode l.messages.server_public in
  let hello = X.from_bytes (Ag.hellos l.messages) in let fin = X.from_bytes (Ag.finished l.messages tag) in
  let shared = X.encode l.shared in let r = Sch.make_nodes x y hello fin in let m = Mat.no_psk p shared hello fin in
  let h = st.world.public_log in
  let c = Plan.address r.client_application in let sh = Plan.address r.server_application in
  let keyc:K.stored = {value=m.client_application;honest=true} in let keys:K.stored = {value=m.server_application;honest=true} in
  let left = Exec.answer c keyc in let right = Exec.answer sh keys in
  Sch.materialized p s x y shared hello fin r; Sch.authorized parse x y hello fin r;
  executed a h i r p parse dh s m;
  Mat.correspondence limit p l.shared (Ag.hellos l.messages) (Ag.finished l.messages tag);
  Mat.decoded_correspondence limit p l.shared (Ag.hellos l.messages) (Ag.finished l.messages tag) m;
  Pick.eligible st i;
  assert (N.nominated_keys st.world i == Some (Ag.observation point l tag).app);
  assert (response a h i left right == Nom.selected a false st.world i)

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

let matched (#u:Type0) (a:N.adversary) (st:T.state u) (i:N.sid) (point:N.point)
  (client:Ag.local{Ag.client client}) (server:Ag.local{Ag.server server /\ Ag.same_hellos client.messages server.messages})
  (tag:Fin.finished{Pick.nominated st i == Some (Ag.observation point server tag)})
  (limit:nat{Bytes.length (Ag.hellos server.messages) <= limit /\ Bytes.length (Ag.finished server.messages tag) <= limit})
  (p:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit p}) (parse:TLS.Check.transcript{Tr.agrees limit parse})
  (f:Ex.functions{Ex.realizes f}) :
  Lemma (let m = server.messages in let r = Sch.make_nodes (DH.encode m.client_public) (DH.encode m.server_public)
    (X.from_bytes (Ag.hellos m)) (X.from_bytes (Ag.finished m tag)) in
    D.probability (E.run (program a st.world.public_log i r) (Plan.checked_handler p parse (DH.completion f))
      (Gen.combined f client.seed server.seed)) bit == Filter.win (Nom.selected a false st.world i)) =
  let m = server.messages in
  TLS13.Crypto.Spec.lemma_x25519_shared_agreement client.seed server.seed m.client_public m.server_public;
  DH.roundtrip client.seed; DH.roundtrip m.server_public;
  assert (f.public client.seed == m.client_public /\ f.public server.seed == m.server_public);
  assert (f.shared client.seed m.server_public == Some server.shared);
  Sch.initialized p f client.seed server.seed;
  compatible limit parse m tag;
  real a st i point server tag limit p parse (DH.completion f) (Gen.combined f client.seed server.seed)

module Pair = Atlas.KeySchedule.ActiveAppFreshPair
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module Sim = TLS.OutputSimulator
module Game = SSProve.Game

// The prefix samples the schedule and nomination inside Core, not as advice
// conditioned on the selected private DH keys. None is the filtered-out mass.
type target = N.history & N.sid & Pair.client & Pair.server
type prefix = O.code Core.request Core.response (option target)

let challenge_response (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (c s:A.answer) =
  if random && snd c && snd s && L.length (fst c).K.value = 256 && L.length (fst s).K.value = 256
  then N.random_pair a.distinguish h i else response a h i c s

let challenge_last (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (x y:A.answer) : A.code =
  O.sample (challenge_response a random h i x y)

let challenge_second (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (s:Pair.server) (x:A.answer) : A.code =
  O.Call (Core.GetOutput s) (challenge_last a random h i x)

let challenge_tail (a:N.adversary) (random:bool) (v:option target) : A.code =
  match v with
  | None -> O.Ret false
  | Some (h,i,c,s) -> O.Call (Core.GetOutput c) (challenge_second a random h i s)

let challenge_program (p:prefix) (a:N.adversary) (random:bool) = O.bind p (challenge_tail a random)

private let challenge_budget (p:prefix) (a:N.adversary) (random:bool) (n:nat{Q.bounded p n}) :
  Lemma (Q.bounded (challenge_program p a random) (n+2)) =
  let one (v:option target) : Lemma (Q.bounded (challenge_tail a random v) 2) =
    match v with | None -> Q.ret #Core.request #bool #Core.response false 2
    | Some (h,i,c,s) ->
      FStar.Classical.forall_intro_2 (fun x y -> Atlas.KeySchedule.ActiveTrafficFinished.no_calls
        #Core.request #Core.response (challenge_response a random h i x y));
      FStar.Classical.forall_intro (fun x -> Q.call #Core.request #bool #Core.response (Core.GetOutput s) (challenge_last a random h i x) 0);
      Q.call #Core.request #bool #Core.response (Core.GetOutput c) (challenge_second a random h i s) 1 in
  FStar.Classical.forall_intro one; Q.bind p (challenge_tail a random) n 2

let computational (p:prefix) (a:N.adversary) (n:nat{Q.bounded p n}) (limit:nat{2*(n+2) <= limit})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (dh:Core.dh)
  (pre:DR.stage -> Tot FStar.Real.real) (entry sodh xtr xpd hash endpoint_hash early outputs middle:FStar.Real.real) :
  Lemma (requires (forall random. let prog = challenge_program p a random in
    DR.assumptions pr parse dh 0 limit prog false pre /\
    (forall bit. RH.assumptions (RH.context pr parse dh 0 limit prog false bit) entry sodh xtr xpd hash) /\
    (forall bit. ER.assumptions (RH.context pr parse dh 0 limit prog false bit) endpoint_hash early outputs)) /\
    (let ideal random = Sim.observe pr dh 0 limit parse (challenge_program p a random) false in
      Game.indistinguishable (ideal false) (ideal true) (fun b -> b) middle))
    (ensures (let real_game random = TLS.Check.observe pr parse dh Core.real_policy false 0 (challenge_program p a random) false in
      let hop = (DR.cost pre +. RH.chain_cost limit entry sodh xtr xpd hash) +. (endpoint_hash +. (early +. outputs)) in
      Game.indistinguishable (real_game false) (real_game true) (fun b -> b) (hop +. middle +. hop))) =
  let side random : Lemma (let prog = challenge_program p a random in
    Game.indistinguishable (TLS.Check.observe pr parse dh Core.real_policy false 0 prog false)
      (Sim.observe pr dh 0 limit parse prog false) (fun b -> b)
      ((DR.cost pre +. RH.chain_cost limit entry sodh xtr xpd hash) +. (endpoint_hash +. (early +. outputs)))) =
    challenge_budget p a random n;
    TLS.Security.bound pr parse dh 0 limit (n+2) (challenge_program p a random) false pre entry sodh xtr xpd hash endpoint_hash early outputs in
  side false; side true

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

let simulator_tail (sim:Out.simulator Sim.state) (local:Sim.state) (db:Out.state)
  (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (c:Pair.client) (s:Pair.server)
  (ck:W.word 256{Install.stored c ck db}) (sk:W.word 256{Install.stored s sk db}) :
  Lemma (let step = CT.interpret (Out.implementation sim) Out.step in
    D.probability (E.run (challenge_tail a random (Some (h,i,c,s))) step (local,db)) (E.resolve false) ==
      (if random then Pair.uniform (Pair.observe a h i) else Pair.observe a h i {N.client_app=X.decode ck;server_app=X.decode sk})) =
  let step = CT.interpret (Out.implementation sim) Out.step in
  forwarded sim local db c ck; forwarded sim local db s sk;
  let out = challenge_response a random h i (honest ck) (honest sk) in
  let last = O.sample #Core.request #Core.response out in
  read_call step (local,db) c (honest ck) (challenge_second a random h i s);
  read_call step (local,db) s (honest sk) (challenge_last a random h i (honest ck));
  assert (E.run (challenge_tail a random (Some (h,i,c,s))) step (local,db) == E.run last step (local,db));
  E.run_sample out step (local,db) (D.indicator (E.resolve false));
  D.expect_ext out (fun b -> D.indicator (E.resolve false) (E.Normal (b,(local,db)))) (D.indicator Filter.accepts);
  if random then Pair.random_test a h i

module Cut = Atlas.KeySchedule.ActivePairSimulatorCut
type outcome = E.result (option target & (Sim.state & Out.state))

let installed (z:outcome) : prop =
  match z with
  | E.Normal (Some (_,_,c,s),(_,db)) ->
    exists (ck sk:W.word 256). Install.stored c ck db /\ Install.stored s sk db
  | _ -> True

let value (a:N.adversary) (random:bool) (z:outcome) =
  match z with
  | E.Normal (Some (h,i,c,s),(_,db)) ->
    D.probability_bounds (N.random_pair a.distinguish h i) Filter.accepts;
    Pair.observation c s (if random then (fun _ -> Filter.win (N.random_pair a.distinguish h i)) else Pair.observe a h i) db
  | _ -> 0.0R

let ideal_prefix (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix) =
  E.run p (Cut.step pr dh 0 limit parse) (Sim.initial,Out.initial)

module Bind = Atlas.KeySchedule.ActiveAppPlanBind

private let stored_value (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (c:Pair.client) (s:Pair.server)
  (local:Sim.state) (db:Out.state) (ck:W.word 256{Install.stored c ck db}) (sk:W.word 256{Install.stored s sk db}) :
  Lemma (value a random (E.Normal (Some (h,i,c,s),(local,db))) ==
    (if random then Pair.uniform (Pair.observe a h i) else Pair.observe a h i {N.client_app=X.decode ck;server_app=X.decode sk})) =
  assert (Pair.read c db == Some (X.decode ck) /\ Pair.read s db == Some (X.decode sk));
  Pair.random_test a h i

let ideal_score (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript)
  (p:prefix) (a:N.adversary) (random:bool) :
  Lemma (requires D.supported (ideal_prefix pr dh limit parse p) installed)
    (ensures Filter.win (Sim.observe pr dh 0 limit parse (challenge_program p a random) false) ==
      D.expect (ideal_prefix pr dh limit parse p) (value a random)) =
  let step = Cut.step pr dh 0 limit parse in let init = Sim.initial,Out.initial in
  let prog = challenge_program p a random in let d = ideal_prefix pr dh limit parse p in
  let k = challenge_tail a random in
  let sc = Bind.scored k step (D.indicator (E.resolve false)) in
  Cut.observe pr dh 0 limit parse prog false (D.indicator Filter.accepts);
  D.expect_ext (E.run prog step init) (fun z -> D.indicator Filter.accepts (E.resolve false z)) (D.indicator (E.resolve false));
  Bind.bound_run p k step init (D.indicator (E.resolve false));
  let leaf (z:outcome) : Lemma (installed z ==> sc z == value a random z) =
    match z with | E.Win | E.Normal (None,_) -> ()
    | E.Normal (Some (h,i,c,s),(local,db)) ->
      if installed z then (
        assert (Bind.scored k step (D.indicator (E.resolve false)) (E.Normal (Some (h,i,c,s),(local,db))) ==
          D.probability (E.run (k (Some (h,i,c,s))) step (local,db)) (E.resolve false)) by (FStar.Tactics.trefl ());
        assert (Cut.step pr dh 0 limit parse == CT.interpret (Out.implementation (Sim.simulate pr dh 0 limit parse)) Out.step) by (FStar.Tactics.trefl ());
        let each (ck:W.word 256) (sk:W.word 256{Install.stored s sk db}) : Lemma (Install.stored c ck db ==> sc z == value a random z) =
          if Install.stored c ck db then (
            simulator_tail (Sim.simulate pr dh 0 limit parse) local db a random h i c s ck sk;
            stored_value a random h i c s local db ck sk) in
        eliminate exists (ck sk:W.word 256). Install.stored c ck db /\ Install.stored s sk db with (each ck sk)) in
  FStar.Classical.forall_intro leaf;
  D.supported_mono d installed (fun z -> sc z == value a random z);
  D.expect_supported_ext d sc (value a random)

module Ordered = Atlas.KeySchedule.ActiveAppOrderedIssue
module First = Atlas.KeySchedule.ActiveAppFirstIssue
module Guard = Atlas.KeySchedule.ActiveAppGuardedTest
module Loss = Atlas.KeySchedule.ActiveAppOriginBound
module Ref = Atlas.KeySchedule.ActiveAppCollisionReference
module Suffix = Atlas.KeySchedule.ActiveAppSuffixLoss
module Zero = Atlas.KeySchedule.ActiveAppAddressTest

let nominated_test (a:N.adversary) : Bind.test (option target) =
  fun z -> match z with
    | E.Normal (Some (h,i,_,_),_) -> Pair.observe a h i
    | _ -> fun _ -> 0.0R

let selected_pair (c:Pair.client) (s:Pair.server) (z:outcome) =
  installed z /\ (match z with | E.Normal (Some (_,_,u,v),_) -> u == c /\ v == s | _ -> True)

let pair_test (a:N.adversary) (random:bool) : Bind.test (option target) =
  Zero.zero ();
  if random then Suffix.random (nominated_test a) else nominated_test a

private let final_score (a:N.adversary) (c:Pair.client) (s:Pair.server) (random:bool) (z:outcome{selected_pair c s z}) :
  Lemma (Bind.final c s (pair_test a random) z == value a random z) =
  match z with
  | E.Win -> ()
  | E.Normal (None,(_,db)) ->
    Zero.zero (); (match Pair.read c db,Pair.read s db with | Some _,Some _ | _,_ -> ())
  | E.Normal (Some (h,i,_,_),(_,db)) ->
    Pair.random_test a h i;
    (match Pair.read c db,Pair.read s db with | Some _,Some _ | _,_ -> ())

let backend (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) : Bind.impl =
  Out.implementation (Sim.simulate pr dh 0 limit parse)

let reduced (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix) =
  CT.reduce p (backend pr dh limit parse) Sim.initial

private let together (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript)
  (p:prefix) (c:Pair.client) (s:Pair.server) (t:Bind.test (option target)) :
  Lemma (Suffix.game c s t (reduced pr dh limit parse p) Out.initial ==
    D.expect (ideal_prefix pr dh limit parse p) (Bind.final c s t)) =
  Bind.together c s t p (backend pr dh limit parse) Sim.initial Out.initial;
  assert (ideal_prefix pr dh limit parse p == E.run p (CT.interpret (backend pr dh limit parse) Out.step)
    (Sim.initial,Out.initial)) by (FStar.Tactics.trefl ())

let ordered_middle (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript)
  (p:prefix) (a:N.adversary) (c:Pair.client) (s:Pair.server) (fuel:nat) :
  Lemma (requires (let code = reduced pr dh limit parse p in Ordered.ordered c s code /\ First.usable c s code fuel) /\
      D.supported (ideal_prefix pr dh limit parse p) (selected_pair c s))
    (ensures (let side random = Sim.observe pr dh 0 limit parse (challenge_program p a random) false in
      Game.indistinguishable (side false) (side true) Filter.accepts (Loss.collision (Ref.size Out.initial + fuel)))) =
  let d = ideal_prefix pr dh limit parse p in let test = nominated_test a in
  let code = reduced pr dh limit parse p in
  D.supported_mono d (selected_pair c s) installed;
  let eq (random:bool) : Lemma (let t = pair_test a random in
    Filter.win (Sim.observe pr dh 0 limit parse (challenge_program p a random) false) == Suffix.game c s t code Out.initial) =
    let t = pair_test a random in
    let each (z:outcome) : Lemma (selected_pair c s z ==> Bind.final c s t z == value a random z) =
      if selected_pair c s z then final_score a c s random z in
    FStar.Classical.forall_intro each;
    D.supported_mono d (selected_pair c s) (fun z -> Bind.final c s t z == value a random z);
    D.expect_supported_ext d (Bind.final c s t) (value a random);
    together pr dh limit parse p c s t;
    ideal_score pr dh limit parse p a random in
  eq false; eq true;
  assert (Guard.vacant c s Out.initial);
  Ordered.bound c s code fuel Out.initial test

// The pair can depend on the simulator execution up to the cut. Vacancy
// must hold there, before the first issuance, not after observing its keys.
module Budget = Atlas.KeySchedule.ActiveAppReportBudget
let branch_loss (db:Out.state) (fuel:nat) = Loss.collision (Ref.size db + fuel)

let branch_ok (impl:Bind.impl) (p:prefix) (c:Pair.client) (s:Pair.server) (fuel:nat) (u:Sim.state) (db:Out.state) =
  let code = CT.reduce p impl u in
  Guard.vacant c s db /\ Ordered.ordered c s code /\ First.usable c s code fuel /\
  D.supported (E.run p (CT.interpret impl Out.step) (u,db)) (selected_pair c s)

private let branch (impl:Bind.impl) (p:prefix) (a:N.adversary) (c:Pair.client) (s:Pair.server) (fuel:nat)
  (u:Sim.state) (db:Out.state{branch_ok impl p c s fuel u db}) :
  Lemma (let d = E.run p (CT.interpret impl Out.step) (u,db) in
    Game.gap_le (D.expect d (value a false)) (D.expect d (value a true)) (branch_loss db fuel)) =
  let d = E.run p (CT.interpret impl Out.step) (u,db) in let code = CT.reduce p impl u in
  let eq random : Lemma (D.expect d (value a random) == Suffix.game c s (pair_test a random) code db) =
    let t = pair_test a random in
    let each (z:outcome) : Lemma (selected_pair c s z ==> Bind.final c s t z == value a random z) =
      if selected_pair c s z then final_score a c s random z in
    FStar.Classical.forall_intro each;
    D.supported_mono d (selected_pair c s) (fun z -> Bind.final c s t z == value a random z);
    D.expect_supported_ext d (Bind.final c s t) (value a random);
    Bind.together c s t p impl u db in
  eq false; eq true; Ordered.bound c s code fuel db (nominated_test a)

type split_result (t:Type0) = E.result (t & (Sim.state & Out.state))
let at_cut (#t:Type0) (impl:Bind.impl) (k:t -> prefix) (pair:t -> Pair.client & Pair.server) (fuel:t -> nat)
  (z:split_result t) =
  match z with | E.Win -> True | E.Normal (v,(u,db)) -> branch_ok impl (k v) (fst (pair v)) (snd (pair v)) (fuel v) u db
let at_cost (#t:Type0) (fuel:t -> nat) (z:split_result t) =
  match z with | E.Win -> 0.0R | E.Normal (v,(_,db)) -> branch_loss db (fuel v)

let prelaw (#t:Type0) (impl:Bind.impl) (p:O.code Core.request Core.response t) =
  E.run p (CT.interpret impl Out.step) (Sim.initial,Out.initial)

private let mix_branches (#t:Type0) (impl:Bind.impl) (before:O.code Core.request Core.response t) (k:t -> prefix)
  (pair:t -> Pair.client & Pair.server) (fuel:t -> nat) (a:N.adversary) :
  Lemma (requires D.supported (prelaw impl before) (at_cut impl k pair fuel))
    (ensures Game.gap_le (D.expect (prelaw impl (O.bind before k)) (value a false))
      (D.expect (prelaw impl (O.bind before k)) (value a true)) (D.expect (prelaw impl before) (at_cost fuel))) =
  let d = prelaw impl before in
  let left = Bind.scored k (CT.interpret impl Out.step) (value a false) in
  let right = Bind.scored k (CT.interpret impl Out.step) (value a true) in
  let one (z:split_result t) : Lemma (at_cut impl k pair fuel z ==> Game.gap_le (left z) (right z) (at_cost fuel z)) =
    match z with | E.Win -> () | E.Normal (v,(u,db)) ->
      if at_cut impl k pair fuel z then branch impl (k v) a (fst (pair v)) (snd (pair v)) (fuel v) u db in
  FStar.Classical.forall_intro one;
  D.supported_mono d (at_cut impl k pair fuel) (fun z -> Game.gap_le (left z) (right z) (at_cost fuel z));
  Budget.mix d left right (at_cost fuel);
  Bind.bound_run before k (CT.interpret impl Out.step) (Sim.initial,Out.initial) (value a false);
  Bind.bound_run before k (CT.interpret impl Out.step) (Sim.initial,Out.initial) (value a true)

module Ho = SSProve.Hoare
module Support = Atlas.KeySchedule.StoppedSupport

let terminal_installed (#t:Type0) (impl:Bind.impl) (before:O.code Core.request Core.response t) (after:t -> prefix)
  (pair:t -> Pair.client & Pair.server) (fuel:t -> nat) :
  Lemma (requires D.supported (prelaw impl before) (at_cut impl after pair fuel))
    (ensures D.supported (prelaw impl (O.bind before after)) installed) =
  let step = CT.interpret impl Out.step in let init = Sim.initial,Out.initial in
  let mid (v:t) (state:Sim.state & Out.state) =
    branch_ok impl (after v) (fst (pair v)) (snd (pair v)) (fuel v) (fst state) (snd state) in
  let pre = E.run before step init in
  let point (z:split_result t) : Lemma (at_cut impl after pair fuel z ==> Ho.outcome mid z) =
    match z with | E.Win | E.Normal (_,(_,_)) -> () in
  FStar.Classical.forall_intro point; D.supported_mono pre (at_cut impl after pair fuel) (Ho.outcome mid);
  Support.complete before step mid init;
  let post (v:option target) (state:Sim.state & Out.state) = installed (E.Normal (v,state)) in
  let one (v:t) (state:Sim.state & Out.state{mid v state}) : Lemma (Ho.wp (after v) step post state) =
    let c,s = pair v in let d = E.run (after v) step state in
    let each (z:outcome) : Lemma (selected_pair c s z ==> Ho.outcome post z) =
      match z with | E.Win | E.Normal _ -> () in
    FStar.Classical.forall_intro each; D.supported_mono d (selected_pair c s) (Ho.outcome post);
    Support.complete (after v) step post state in
  Ho.bind_rule before after step mid post one init;
  let prog = O.bind before after in Ho.sound prog step post init;
  let each (z:outcome) : Lemma (Ho.outcome post z ==> installed z) =
    match z with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro each; D.supported_mono (E.run prog step init) (Ho.outcome post) installed

let adaptive_middle (#t:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript)
  (before:O.code Core.request Core.response t) (k:t -> prefix) (pair:t -> Pair.client & Pair.server)
  (fuel:t -> nat) (a:N.adversary) :
  Lemma (requires (let impl = backend pr dh limit parse in
      D.supported (prelaw impl before) (at_cut impl k pair fuel)))
    (ensures (let p = O.bind before k in let side random = Sim.observe pr dh 0 limit parse (challenge_program p a random) false in
      let d = prelaw (backend pr dh limit parse) before in
      Game.indistinguishable (side false) (side true) Filter.accepts (D.expect d (at_cost fuel)))) =
  let p = O.bind before k in
  terminal_installed (backend pr dh limit parse) before k pair fuel;
  mix_branches (backend pr dh limit parse) before k pair fuel a;
  assert (ideal_prefix pr dh limit parse p == prelaw (backend pr dh limit parse) p) by (FStar.Tactics.trefl ());
  ideal_score pr dh limit parse p a false; ideal_score pr dh limit parse p a true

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

// What the challenge tail scores from a coherent ideal store.
let tail_value (sim:Out.simulator Sim.state) (local:Sim.state) (db:Out.state{OS.coherent db})
  (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (c:Pair.client) (s:Pair.server) :
  Lemma (D.probability (E.run (challenge_tail a random (Some (h,i,c,s))) (CT.interpret (Out.implementation sim) Out.step) (local,db))
      (E.resolve false) == SS.sobs random (Pair.observe a h i) (Pair.read c db) (Pair.read s db)) =
  let step = CT.interpret (Out.implementation sim) Out.step in let st = (local,db) in
  outcome_of sim local db c; outcome_of sim local db s;
  let second = challenge_second a random h i s in
  assert (challenge_tail a random (Some (h,i,c,s)) == O.Call (Core.GetOutput c) second);
  match (db (H.name_of c)).K.keys c,(db (H.name_of s)).K.keys s with
  | None,_ -> aborted step st c second
  | Some kc,None ->
    returned step st c (answer kc c) second;
    aborted step st s (challenge_last a random h i (answer kc c))
  | Some kc,Some ks ->
    let x = answer kc c in let y = answer ks s in
    returned step st c x second;
    returned step st s y (challenge_last a random h i x);
    let out = challenge_response a random h i x y in
    E.run_sample out step st (D.indicator (E.resolve false));
    D.expect_ext out (fun b -> D.indicator (E.resolve false) (E.Normal (b,st))) (D.indicator Filter.accepts);
    assert (D.probability (E.run (challenge_tail a random (Some (h,i,c,s))) step st) (E.resolve false) ==
      Filter.win out);
    assert (Log.query c (db (H.name_of c)).K.log == Some c /\ Log.query s (db (H.name_of s)).K.log == Some s);
    if kc.K.honest && ks.K.honest && L.length kc.K.value = 256 && L.length ks.K.value = 256 then (
      if random then Pair.random_test a h i)

// The nominee is read off the prefix result.
type nominee = Bind.result (option target)
let pick (a:N.adversary) : SS.pick nominee =
  fun x -> match x with | E.Normal (Some (h,i,c,s),_) -> Some (c,s,Pair.observe a h i) | _ -> None

let tail_score (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (a:N.adversary) (random:bool) =
  Bind.scored (challenge_tail a random) (Cut.step pr dh 0 limit parse) (D.indicator (E.resolve false))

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
  (random:bool) (z:E.result (nominee & Out.state)) :
  Lemma (requires Ho.outcome #nominee (coherent_after #nominee) z)
    (ensures tail_score pr dh limit parse a random (CT.merge z) == SS.score (pick a) random z) =
  match z with
  | E.Win | E.Normal (E.Win,_) | E.Normal (E.Normal (None,_),_) -> ()
  | E.Normal (E.Normal (Some (h,i,c,s),u),db) ->
    let step = Cut.step pr dh 0 limit parse in
    assert (CT.merge z == E.Normal (Some (h,i,c,s),(u,db)));
    assert (tail_score pr dh limit parse a random (E.Normal (Some (h,i,c,s),(u,db))) ==
      D.probability (E.run (challenge_tail a random (Some (h,i,c,s))) (Cut.step pr dh 0 limit parse) (u,db)) (E.resolve false)) by (FStar.Tactics.trefl ());
    assert (Cut.step pr dh 0 limit parse == CT.interpret (Out.implementation (Sim.simulate pr dh 0 limit parse)) Out.step) by (FStar.Tactics.trefl ());
    tail_value (Sim.simulate pr dh 0 limit parse) u db a random h i c s

let ideal (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix)
  (a:N.adversary) (random:bool) =
  Filter.win (Sim.observe pr dh 0 limit parse (challenge_program p a random) false)

private let sound_at (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix)
  (sc:E.result (option target & (Sim.state & Out.state)) -> Tot FStar.Real.real) :
  Lemma (D.expect (E.run (reduced pr dh limit parse p) Out.step Out.initial) (fun z -> sc (CT.merge z)) ==
    D.expect (ideal_prefix pr dh limit parse p) sc) =
  CT.sound p (backend pr dh limit parse) Out.step Sim.initial Out.initial sc;
  assert (ideal_prefix pr dh limit parse p == E.run p (CT.interpret (backend pr dh limit parse) Out.step)
    (Sim.initial,Out.initial)) by (FStar.Tactics.trefl ())

private let observed_at (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix)
  (a:N.adversary) (random:bool) :
  Lemma (ideal pr dh limit parse p a random == D.expect (ideal_prefix pr dh limit parse p) (tail_score pr dh limit parse a random)) =
  let step = Cut.step pr dh 0 limit parse in let init = Sim.initial,Out.initial in
  let prog = challenge_program p a random in let k = challenge_tail a random in
  Cut.observe pr dh 0 limit parse prog false (D.indicator Filter.accepts);
  D.expect_ext (E.run prog step init) (fun z -> D.indicator Filter.accepts (E.resolve false z)) (D.indicator (E.resolve false));
  assert (ideal pr dh limit parse p a random == D.expect (Sim.observe pr dh 0 limit parse prog false) (D.indicator Filter.accepts));
  assert (ideal pr dh limit parse p a random == D.expect (E.run prog step init) (D.indicator (E.resolve false)));
  Bind.bound_run p k step init (D.indicator (E.resolve false));
  assert (ideal pr dh limit parse p a random == D.expect (E.run p step init) (Bind.scored k step (D.indicator (E.resolve false))));
  assert (D.expect (ideal_prefix pr dh limit parse p) (tail_score pr dh limit parse a random) ==
    D.expect (E.run p (Cut.step pr dh 0 limit parse) (Sim.initial,Out.initial))
      (Bind.scored (challenge_tail a random) (Cut.step pr dh 0 limit parse) (D.indicator (E.resolve false)))) by (FStar.Tactics.trefl ())

let reduced_score (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript) (p:prefix)
  (a:N.adversary) (random:bool) :
  Lemma (ideal pr dh limit parse p a random ==
    D.expect (E.run (reduced pr dh limit parse p) Out.step Out.initial) (SS.score (pick a) random)) =
  let sc = tail_score pr dh limit parse a random in
  observed_at pr dh limit parse p a random; sound_at pr dh limit parse p sc;
  let d = E.run (reduced pr dh limit parse p) Out.step Out.initial in
  coherent_run #nominee (reduced pr dh limit parse p);
  FStar.Classical.forall_intro (FStar.Classical.move_requires (leaf pr dh limit parse a random));
  D.supported_mono d (Ho.outcome #nominee (coherent_after #nominee)) (fun z -> sc (CT.merge z) == SS.score (pick a) random z);
  D.expect_supported_ext d (fun z -> sc (CT.merge z)) (SS.score (pick a) random)

let empty_lonely () : Lemma (Cp.lonely Out.initial /\ Ref.size Out.initial == 0) = ()

let middle (n:nat) : FStar.Real.real = SS.sealed_budget (QC.output_budget n) 0

// Joint secrecy in the ideal Core world, for every unread prefix and any
// nomination it makes.
let ideal_secrecy (pr:TLS.Crypto.primitives) (dh:Core.dh) (limit:nat) (parse:TLS.Check.transcript)
  (p:prefix{unread p}) (n:nat{Q.bounded p n}) (a:N.adversary) :
  Lemma (Game.gap_le (ideal pr dh limit parse p a false) (ideal pr dh limit parse p a true) (middle n)) =
  let code = reduced pr dh limit parse p in
  assert (reduced pr dh limit parse p == CT.reduce p (Out.implementation (Sim.simulate pr dh 0 limit parse)) Sim.initial) by (FStar.Tactics.trefl ());
  reduce (Sim.simulate pr dh 0 limit parse) p Sim.initial;
  QC.reduce pr dh 0 limit parse p n Sim.initial;
  empty_lonely ();
  reduced_score pr dh limit parse p a false; reduced_score pr dh limit parse p a true;
  SS.secrecy code (QC.output_budget n) Out.initial (pick a)

noeq type reduction (t:Type0) = {
  pr:TLS.Crypto.primitives; dh:Core.dh; limit:nat; parse:TLS.Check.transcript;
  before:O.code Core.request Core.response t; after:t -> prefix;
  queries:n:nat{Q.bounded (O.bind before after) n /\ 2*(n+2) <= limit};
  pair:t -> Pair.client & Pair.server; fuel:t -> nat;
  adversary:N.adversary; preprocess:DR.stage -> Tot FStar.Real.real;
  entry:FStar.Real.real; sodh:FStar.Real.real; xtr:FStar.Real.real; xpd:FStar.Real.real;
  hash:FStar.Real.real; endpoint_hash:FStar.Real.real; early:FStar.Real.real; outputs:FStar.Real.real
}

let program_at (#t:Type0) (r:reduction t) (random:bool) =
  challenge_program (O.bind r.before r.after) r.adversary random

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
  ideal_secrecy r.pr r.dh r.limit r.parse p r.queries r.adversary;
  let same random : Lemma (let d = Sim.observe r.pr r.dh 0 r.limit r.parse (program_at r random) false in
    Filter.win d == D.probability d (fun b -> b)) =
    D.expect_ext (Sim.observe r.pr r.dh 0 r.limit r.parse (program_at r random) false)
      (D.indicator Filter.accepts) (D.indicator (fun b -> b)) in
  same false; same true;
  computational p r.adversary r.queries r.limit r.pr r.parse r.dh r.preprocess r.entry r.sodh r.xtr r.xpd
    r.hash r.endpoint_hash r.early r.outputs (middle_cost r);
  let eq random : Lemma (real_at r random == D.probability
    (TLS.Check.observe r.pr r.parse r.dh Core.real_policy false 0 (program_at r random) false) (fun b -> b)) =
    D.expect_ext (TLS.Check.observe r.pr r.parse r.dh Core.real_policy false 0 (program_at r random) false)
      (D.indicator Filter.accepts) (D.indicator (fun b -> b)) in
  eq false; eq true

module Index = Atlas.KeySchedule.ActiveAppAcceptanceIndex
module Store = Atlas.KeySchedule.ActiveAppReportStore

type real_end = E.result (option target & B.state)
let chosen (#s:Type0) (j:nat) (st:T.state s) (i:N.sid) : option target =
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
      TLS.StateExtension.lookup db next TLS.Types.SAT s {K.value=X.encode v.app.server_app;honest=true}) in
  Shared.suffix pr parse dh db p; FStar.Classical.forall_intro one;
  D.supported_mono (E.run p (Plan.checked_handler pr parse dh) db)
    (SSProve.Hoare.outcome #a (fun _ next -> TLS.StateExtension.extends db next))
    (SSProve.Hoare.outcome #a (fun _ next -> real_rows v next))

let corresponds (#s:Type0) (j:nat) (v:Store.terminal s) (z:real_end) : prop =
  let st,i = v in let t = chosen j st i in match z with
  | E.Win -> t == None
  | E.Normal (u,db) -> u == t /\ (Some? t ==> (match Pick.nominated st i with | None -> False | Some w -> real_rows w db))

let checked_prefix (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (p:prefix) =
  E.run p (Plan.checked_handler pr parse dh) B.initial

let checked_score (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (a:N.adversary) (random:bool) =
  Bind.scored (challenge_tail a random) (Plan.checked_handler pr parse dh) (D.indicator bit)

private let real_leaf (#s:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (a:N.adversary)
  (random:bool) (j:nat) (st:T.state s) (i:N.sid) (z:real_end{corresponds j (st,i) z}) :
  Lemma (checked_score pr dh parse a random z == Index.at a random j st i) =
  match z with
  | E.Win | E.Normal (None,_) -> (match Pick.nominated st i with | Some _ | None -> ())
  | E.Normal (Some (h,id,c,s),db) ->
    let Some v = Pick.nominated st i in Pick.eligible st i;
    let ck = X.encode v.app.client_app in let sk = X.encode v.app.server_app in
    let step = Plan.checked_handler pr parse dh in
    Exec.get pr parse dh db c {K.value=ck;honest=true}; Exec.get pr parse dh db s {K.value=sk;honest=true};
    read_call step db c (honest ck) (challenge_second a random h id s);
    read_call step db s (honest sk) (challenge_last a random h id (honest ck));
    let d = challenge_response a random h id (honest ck) (honest sk) in
    sampled d step db;
    X.decode_encode v.app.client_app; X.decode_encode v.app.server_app;
    assert (d == Nom.selected a random st.world i);
    assert (checked_score pr dh parse a random (E.Normal (Some (h,id,c,s),db)) ==
      D.probability (E.run (challenge_tail a random (Some (h,id,c,s))) (Plan.checked_handler pr parse dh) db) bit) by (FStar.Tactics.trefl ())

let checked_observe (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript) (p:prefix)
  (a:N.adversary) (random:bool) :
  Lemma (Filter.win (TLS.Check.observe pr parse dh Core.real_policy false 0 (challenge_program p a random) false) ==
    D.expect (checked_prefix pr dh parse p) (checked_score pr dh parse a random)) =
  let prog = challenge_program p a random in
  let linked = O.link prog (TLS.Check.implementation parse dh false 0) in
  E.observe_return linked (B.step pr Core.real_policy) B.initial false;
  D.expect_map_as (E.run linked (B.step pr Core.real_policy) B.initial) (E.resolve false) (D.indicator Filter.accepts) (D.indicator bit);
  assert (TLS.Check.observe pr parse dh Core.real_policy false 0 prog false ==
    E.observe (O.link prog (TLS.Check.implementation parse dh false 0)) (B.step pr Core.real_policy) (D.Return B.initial) false) by (FStar.Tactics.trefl ());
  Plan.interpret_checked pr parse dh B.initial prog (D.indicator bit);
  Bind.bound_run p (challenge_tail a random) (Plan.checked_handler pr parse dh) B.initial (D.indicator bit);
  assert (Filter.win (TLS.Check.observe pr parse dh Core.real_policy false 0 prog false) ==
    D.probability (E.run linked (B.step pr Core.real_policy) B.initial) bit);
  assert (Filter.win (TLS.Check.observe pr parse dh Core.real_policy false 0 prog false) ==
    D.probability (E.run prog (Plan.checked_handler pr parse dh) B.initial) bit);
  assert (D.expect (checked_prefix pr dh parse p) (checked_score pr dh parse a random) ==
    D.expect (E.run p (Plan.checked_handler pr parse dh) B.initial)
      (Bind.scored (challenge_tail a random) (Plan.checked_handler pr parse dh) (D.indicator bit))) by (FStar.Tactics.trefl ())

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
  (a:N.adversary) (d:D.dist (T.state s)) (j:nat) (law:D.dist (joined s)) =
  D.equivalent (D.map native_end law) (native_prefix d a) /\
  D.equivalent (D.map core_end law) (checked_prefix pr dh parse p) /\
  D.supported law (fun z -> corresponds j (fst z) (snd z))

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
  (a:N.adversary) (d:D.dist (T.state s)) (j:nat) (law:D.dist (joined s){real_simulation pr dh parse p a d j law})
  (random:bool) :
  Lemma (Filter.win (TLS.Check.observe pr parse dh Core.real_policy false 0 (challenge_program p a random) false) ==
    Index.part d a random j) =
  let one (z:joined s) : Lemma (corresponds j (fst z) (snd z) ==>
    native_score #s a random j (native_end z) == checked_score pr dh parse a random (core_end z)) =
    let ((st,i),out) = z in if corresponds j (st,i) out then real_leaf pr dh parse a random j st i out in
  FStar.Classical.forall_intro one;
  D.supported_mono law (fun z -> corresponds j (fst z) (snd z)) (fun z ->
    native_score #s a random j (native_end z) == checked_score pr dh parse a random (core_end z));
  transport law (native_end #s) (core_end #s) (native_prefix d a) (checked_prefix pr dh parse p)
    (native_score #s a random j) (checked_score pr dh parse a random);
  native_part d a random j; checked_observe pr dh parse p a random

let realizes (#s #u:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (j:nat) (r:reduction u) =
  certified r /\ r.adversary == a /\
  (exists law. real_simulation r.pr r.dh r.parse (O.bind r.before r.after) a (T.experiment b k a.act) j law)

private let score_ranges (#s:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (parse:TLS.Check.transcript)
  (a:N.adversary) (random:bool) (j:nat) (v:Store.terminal s) (z:real_end) :
  Lemma (let l = native_score a random j v in let h = checked_score pr dh parse a random z in
    0.0R <=. l /\ l <=. 1.0R /\ 0.0R <=. h /\ h <=. 1.0R) =
  let st,i = v in D.probability_bounds (Nom.selected a random st.world i) Filter.accepts;
  assert (native_score a random j (st,i) == (if Index.index st i = Some j then
    Filter.win (Nom.selected a random st.world i) else 0.0R)) by (FStar.Tactics.trefl ());
  match z with | E.Win -> () | E.Normal vs ->
    let d = Bind.next (challenge_tail a random) (Plan.checked_handler pr parse dh) vs in
    assert (checked_score pr dh parse a random (E.Normal vs) ==
      D.probability (Bind.next (challenge_tail a random) (Plan.checked_handler pr parse dh) vs) bit) by (FStar.Tactics.trefl ());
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
    D.supported law (fun z -> not (bad z) ==> corresponds j (native z) (core z)))
  (ensures Game.gap_le (Index.part d r.adversary false j) (Index.part d r.adversary true j)
    (cost r +. 2.0R *. D.probability law bad)) =
  let p = O.bind r.before r.after in let a = r.adversary in
  let side (random:bool) : Lemma (Game.gap_le (Index.part d a random j) (real_at r random) (D.probability law bad)) =
    let f = native_score #s a random j in let g = checked_score r.pr r.dh r.parse a random in
    let l z = f (native z) in let h z = g (core z) in let c = D.indicator bad in
    let close (z:w) : Lemma ((not (bad z) ==> corresponds j (native z) (core z)) ==>
      Game.gap_le (l z) (h z) (c z)) =
      let st,i = native z in let out = core z in
      if bad z then score_ranges r.pr r.dh r.parse a random j (native z) (core z)
      else if corresponds j (st,i) out then real_leaf r.pr r.dh r.parse a random j st i out in
    FStar.Classical.forall_intro close;
    D.supported_mono law (fun z -> not (bad z) ==> corresponds j (native z) (core z))
      (fun z -> Game.gap_le (l z) (h z) (c z));
    Budget.mix law l h c;
    mapped_mean law native (native_prefix d r.adversary) f;
    mapped_mean law core (checked_prefix r.pr r.dh r.parse (O.bind r.before r.after)) g;
    native_part d a random j; checked_observe r.pr r.dh r.parse p a random in
  side false; side true; security r;
  sandwich (Index.part d r.adversary false j) (Index.part d r.adversary true j)
    (real_at r false) (real_at r true) (D.probability law bad) (cost r)

let native_bound (#s #u:Type0) (b:N.limits) (k:N.kernel s) (a:N.adversary) (j:nat) (r:reduction u{realizes b k a j r}) :
  Lemma (let d = T.experiment b k a.act in Game.gap_le (Index.part d a false j) (Index.part d a true j) (cost r)) =
  let p = O.bind r.before r.after in let d = T.experiment b k a.act in
  let close (law:D.dist (joined s){real_simulation r.pr r.dh r.parse p a d j law}) :
    Lemma (Game.gap_le (Index.part d a false j) (Index.part d a true j) (cost r)) =
    native_exact r.pr r.dh r.parse p a d j law false; native_exact r.pr r.dh r.parse p a d j law true; security r in
  eliminate exists law. real_simulation r.pr r.dh r.parse p a d j law with (close law)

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
  D.supported v.law (fun x -> not (v.bad x) ==> corresponds j (v.native x) (v.core x))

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
