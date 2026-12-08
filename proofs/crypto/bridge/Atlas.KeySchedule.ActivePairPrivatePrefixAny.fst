module Atlas.KeySchedule.ActivePairPrivatePrefixAny

(* [ActivePairPrivateStages] and [ActivePairPrivatePrefix] for a Core DH
   root of any width: the only use the classical proofs make of
   [N.initial before x y shared] is that the DH root is stored honest and
   the schedule stores are empty, which [NoPSKExecutionAny.initial_any]
   states for an arbitrary [S.secret] (the hybrid root is 512 bits).
   The private helpers are copied verbatim; the public stage/live/valid
   predicates and lemmas that do not mention [N.initial] are reused. *)

open TLS.Types
module St = Atlas.KeySchedule.ActivePairPrivateStages
module PP = Atlas.KeySchedule.ActivePairPrivatePrefix
module P = Atlas.KeySchedule.ActivePairPrivatePlan
module MP = Atlas.KeySchedule.ActivePairPrivateMappedPlan
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module Plan = Atlas.KeySchedule.Plan
module N = Atlas.KeySchedule.NoPSKExecution
module NA = Atlas.KeySchedule.NoPSKExecutionAny
module Map = TLS.Mapping
module Sim = TLS.OutputSimulator
module H = TLS.Handles
module K = TLS.Store
module Core = TLS.Core
module B = TLS.Components
module C = TLS.Crypto
module Ho = SSProve.Hoare
module E = SSProve.Stopped
module O = SSProve.Oracle
module D = SSProve.Distribution
module L = FStar.List.Tot
module Prefix = Atlas.KeySchedule.ActivePairSimulatorPrefix
module Access = SSProve.Access
module F = TLS.OutputFunctionality
module X = SSProve.Context

#set-options "--z3rlimit 10"

let initial_stage (x y:nat) (shared:TLS.Secrets.secret) (r:N.nodes) (s:B.state) :
  Lemma (requires NA.initial_any s x y shared) (ensures St.stage r s s 0) =
  let one (j:St.index) : Lemma (let h = Plan.address (St.node r j) in s.stores (H.name_of h) == K.empty (H.name_of h)) =
    match j with | St.Early | St.EarlySalt | St.Handshake | St.HandshakeSalt | St.Master -> () in
  FStar.Classical.forall_intro one

private let sparents (pr:C.primitives) (s:B.state) (op:Plan.legal_operation) (b:bool) :
  Lemma (requires
    (let h = Plan.address op in s.stores (H.name_of h) == K.empty (H.name_of h)) /\
    (match op with
     | Plan.ExtractNode HS _ y -> b /\ P.tag s y true
     | Plan.ExtractNode _ x y -> P.tag s x b /\ P.tag s y false
     | Plan.ExpandNode _ x _ -> P.tag s x b))
    (ensures P.inputs pr op s b) =
  match op with
  | Plan.ExtractNode n x y -> if n <> HS then (
    match (s.stores (H.name_of x)).keys x,(s.stores (H.name_of y)).keys y with
    | Some _,Some _ -> () | _ -> ())
  | Plan.ExpandNode _ x _ -> match (s.stores (H.name_of x)).keys x with | Some _ | None -> ()

let ready (pr:C.primitives) (x y:nat) (shared:TLS.Secrets.secret) (hello fin:bytes)
  (r:N.nodes{N.layout x y hello fin r}) (before:B.state{NA.initial_any before x y shared})
  (s:B.state) (i:St.index) :
  Lemma (requires St.stage r before s (St.rank i)) (ensures P.inputs pr (St.node r i) s (St.rank i >= 2)) =
  match i with
  | St.Early -> sparents pr s r.early false
  | St.EarlySalt -> sparents pr s r.early_salt false
  | St.Handshake -> sparents pr s r.handshake true
  | St.HandshakeSalt -> sparents pr s r.handshake_salt true
  | St.Master -> sparents pr s r.master true


private let other (m:Map.table) (h:H.handle) (k:H.handle{k <> h}) : Lemma (Map.put m h h k == m k) = ()

private let same_rank (i j:St.index{St.rank j == St.rank i}) : Lemma (i == j) =
  match i,j with
  | St.Early,St.Early | St.EarlySalt,St.EarlySalt | St.Handshake,St.Handshake
  | St.HandshakeSalt,St.HandshakeSalt | St.Master,St.Master -> () | _ -> ()

private let present (m:Map.table) (h k:H.handle{k == h \/ MP.self m k}) :
  Lemma (MP.self (Map.put m h h) k) =
  if k = h then Map.lookup_put m h h else other m h k

private let advance (x y:nat) (r:N.nodes) (before:B.state) (i:St.index) (st:Sim.state)
  (v:H.handle) (t:Sim.state) :
  Lemma (requires PP.valid x y r before (St.rank i) st /\
    MP.post (snd st) (fst st) (St.node r i) (St.rank i >= 2) v t)
    (ensures PP.valid x y r before (St.rank i+1) t) =
  let h = Plan.address (St.node r i) in let m = fst st in
  let keep (k:H.handle{m k == Some k}) : Lemma (Map.put m h h k == Some k) =
    if k = h then Map.lookup_put m h h else other m h k in
  keep (H.dh_handle x y); keep H.ZeroSalt; keep (H.NoPSK SHA256); keep (H.ZeroIKM SHA256);
  Map.lookup_put m h h;
  let one (j:St.index{St.rank j < St.rank i + 1}) :
    Lemma (MP.self (Map.put m h h) (Plan.address (St.node r j))) =
    if not (St.rank j < St.rank i) then same_rank i j else (
      assert (PP.live x y r m (St.rank i));
      eliminate forall k. St.rank k < St.rank i ==> MP.self m (Plan.address (St.node r k)) with j);
    present m h (Plan.address (St.node r j)) in
  FStar.Classical.forall_intro one;
  St.advance r before (snd st) i v (snd t)

private let parents (x y:nat) (hello fin:bytes) (r:N.nodes{N.layout x y hello fin r}) (m:Map.table) (j:St.index) :
  Lemma (requires PP.live x y r m (St.rank j)) (ensures MP.parents (St.node r j) m) =
  assert (PP.roots m x y);
  let prev (k:St.index{St.rank k < St.rank j}) :
    Lemma (MP.self m (Plan.address (St.node r k))) =
    eliminate forall k. St.rank k < St.rank j ==> MP.self m (Plan.address (St.node r k)) with k in
  let ext (op:Plan.legal_operation) (n:name{n == ES \/ n == HS \/ n == AS}) (a b:H.handle) :
    Lemma (requires op == Plan.ExtractNode n a b /\ MP.self m a /\ MP.self m b) (ensures MP.parents op m) =
    match op with | Plan.ExtractNode _ _ _ | Plan.ExpandNode _ _ _ -> () in
  let exp (op:Plan.legal_operation) (n:Atlas.KeySchedule.Constants.derived_name) (a:H.handle) :
    Lemma (requires op == Plan.ExpandNode n a [] /\ MP.self m a) (ensures MP.parents op m) =
    match op with | Plan.ExtractNode _ _ _ | Plan.ExpandNode _ _ _ -> () in
  match j with
  | St.Early -> ext r.early ES H.ZeroSalt (H.NoPSK SHA256)
  | St.EarlySalt -> prev St.Early; exp r.early_salt ESALT (Plan.address r.early)
  | St.Handshake -> prev St.EarlySalt; ext r.handshake HS (Plan.address r.early_salt) (H.dh_handle x y)
  | St.HandshakeSalt -> prev St.Handshake; exp r.handshake_salt HSALT (Plan.address r.handshake)
  | St.Master -> prev St.HandshakeSalt; ext r.master AS (Plan.address r.handshake_salt) (H.ZeroIKM SHA256)

private let cons (pr:C.primitives) (dh:Core.dh) (l limit:nat) (op:Plan.legal_operation) (ops:list Plan.legal_operation)
  (st:Sim.state{MP.parents op (fst st)}) (b:bool{Atlas.KeySchedule.ActivePairPrivatePlan.inputs pr op (snd st) b})
  (post:unit -> Sim.state -> prop) (next:(v:H.handle -> t:Sim.state{MP.post (snd st) (fst st) op b v t} ->
    Lemma (Ho.wp (Plan.program ops) (Cmd.local pr dh l limit) post t))) :
  Lemma (Ho.wp (Plan.program (op::ops)) (Cmd.local pr dh l limit) post st) =
  MP.local pr dh l limit op (fst st) (snd st) b;
  match op with
  | Plan.ExtractNode n x y ->
    assert (Plan.program ((Plan.ExtractNode n x y)::ops) == O.Call #Core.request #Core.response #unit
      (Core.Extract n x y) (fun _ -> Plan.program ops)) by (FStar.Tactics.trefl ());
    Ho.call_rule #Core.request #unit #Sim.state #Core.response (Core.Extract n x y) (fun _ -> Plan.program ops)
      (Cmd.local pr dh l limit) (MP.post (snd st) (fst st) op b) post next st
  | Plan.ExpandNode n x a ->
    assert (Plan.program ((Plan.ExpandNode n x a)::ops) == O.Call #Core.request #Core.response #unit
      (Core.Expand n x false a) (fun _ -> Plan.program ops)) by (FStar.Tactics.trefl ());
    Ho.call_rule #Core.request #unit #Sim.state #Core.response (Core.Expand n x false a) (fun _ -> Plan.program ops)
      (Cmd.local pr dh l limit) (MP.post (snd st) (fst st) op b) post next st

let rec chain (pr:C.primitives) (dh:Core.dh) (l limit:nat) (x y:nat) (shared:TLS.Secrets.secret)
  (hello fin:bytes) (r:N.nodes{N.layout x y hello fin r}) (before:B.state{NA.initial_any before x y shared})
  (i:nat) (js:list St.index{St.ordered i js}) (st:Sim.state{PP.valid x y r before i st}) :
  Lemma (ensures Ho.wp (Plan.program (L.map (St.node r) js)) (Cmd.local pr dh l limit)
    (fun _ t -> PP.valid x y r before 5 t) st) (decreases js) =
  match js with | [] ->
    assert (i == 5);
    assert (Plan.program (L.map (St.node r) js) == O.Ret #Core.request #Core.response ());
    assert (PP.valid x y r before 5 st);
    assert (Ho.wp (O.Ret #Core.request #Core.response ()) (Cmd.local pr dh l limit)
      (fun _ t -> PP.valid x y r before 5 t) st) by
      (FStar.Tactics.norm [delta_only [`%Ho.wp]; iota; zeta]; FStar.Tactics.smt ())
  | j::rest ->
    let op = St.node r j in let b = St.rank j >= 2 in
    ready pr x y shared hello fin r before (snd st) j; parents x y hello fin r (fst st) j;
    let next (v:H.handle) (t:Sim.state{MP.post (snd st) (fst st) op b v t}) :
      Lemma (Ho.wp (Plan.program (L.map (St.node r) rest)) (Cmd.local pr dh l limit) (fun _ u -> PP.valid x y r before 5 u) t) =
      advance x y r before j st v t;
      chain pr dh l limit x y shared hello fin r before (i+1) rest t in
    assert (L.map (St.node r) js == op::L.map (St.node r) rest);
    cons pr dh l limit op (L.map (St.node r) rest) st b (fun _ t -> PP.valid x y r before 5 t) next

private let prepend (op:Plan.legal_operation) (ops:list Plan.legal_operation) :
  Lemma (requires (let n = H.name_of (Plan.address op) in n == ES \/ n == ESALT \/ n == HS \/ n == HSALT \/ n == AS) /\
      Access.uses (Plan.program ops) Cmd.plain)
    (ensures Access.uses (Plan.program (op::ops)) Cmd.plain) =
  match op with | Plan.ExtractNode _ _ _ | Plan.ExpandNode _ _ _ -> ()

let checked_any (pr:C.primitives) (dh:Core.dh) (l limit:nat) (parse:TLS.Check.transcript)
  (x y:nat) (shared:TLS.Secrets.secret) (hello fin:bytes) (r:N.nodes{N.layout x y hello fin r})
  (s:B.state{NA.initial_any s x y shared}) :
  Lemma (let p = Plan.program (Prefix.first r) in let h = H.dh_handle x y in let st = Map.put Map.initial h h,s in
    let d = E.run p (Cmd.local pr dh l limit) st in
    X.reduce p (F.implementation (Sim.simulate pr dh l limit parse)) st == O.sample d /\
    D.supported d (Ho.outcome (PP.honest r))) =
  let h = H.dh_handle x y in let st:Sim.state = Map.put Map.initial h h,s in
  let p = Plan.program (Prefix.first r) in let d = E.run p (Cmd.local pr dh l limit) st in
  let js = [St.Early;St.EarlySalt;St.Handshake;St.HandshakeSalt;St.Master] in
  assert_norm (St.ordered 0 [St.Early;St.EarlySalt;St.Handshake;St.HandshakeSalt;St.Master]);
  assert_norm (L.map (St.node r) [St.Early;St.EarlySalt;St.Handshake;St.HandshakeSalt;St.Master] == Prefix.first r);
  initial_stage x y shared r s; PP.start x y r;
  chain pr dh l limit x y shared hello fin r s 0 js st;
  Ho.sound p (Cmd.local pr dh l limit) (fun _ t -> PP.valid x y r s 5 t) st;
  let each (z:E.result (unit & Sim.state){Ho.outcome (fun _ t -> PP.valid x y r s 5 t) z}) :
    Lemma (Ho.outcome (PP.honest r) z) =
    match z with | E.Win -> () | E.Normal (_,t) ->
      assert (St.row r (snd t) 5 St.Handshake);
      assert (MP.self (fst t) (Plan.address (St.node r St.Handshake))) in
  FStar.Classical.forall_intro each;
  D.supported_mono d (Ho.outcome (fun _ t -> PP.valid x y r s 5 t)) (Ho.outcome (PP.honest r));
  prepend r.master []; prepend r.handshake_salt [r.master]; prepend r.handshake [r.handshake_salt;r.master];
  prepend r.early_salt [r.handshake;r.handshake_salt;r.master];
  prepend r.early [r.early_salt;r.handshake;r.handshake_salt;r.master];
  Cmd.prefix pr dh l limit parse p st
