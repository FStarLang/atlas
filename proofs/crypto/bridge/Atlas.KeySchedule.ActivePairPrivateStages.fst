module Atlas.KeySchedule.ActivePairPrivateStages

open TLS.Types
module P = Atlas.KeySchedule.ActivePairPrivatePlan
module Plan = Atlas.KeySchedule.Plan
module N = Atlas.KeySchedule.NoPSKExecution
module Cmd = Atlas.KeySchedule.ActivePairPrivateCommands
module B = TLS.Components
module H = TLS.Handles
module K = TLS.Store
module C = TLS.Crypto
module Core = TLS.Core
module E = SSProve.Stopped
module Ho = SSProve.Hoare
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

type index = | Early | EarlySalt | Handshake | HandshakeSalt | Master
let rank (i:index) : nat = match i with | Early -> 0 | EarlySalt -> 1 | Handshake -> 2 | HandshakeSalt -> 3 | Master -> 4
let node (r:N.nodes) (i:index) : Plan.legal_operation =
  match i with | Early -> r.early | EarlySalt -> r.early_salt | Handshake -> r.handshake
  | HandshakeSalt -> r.handshake_salt | Master -> r.master

let position (n:name) = match n with | ES -> 0 | ESALT -> 1 | HS -> 2 | HSALT -> 3 | AS -> 4 | _ -> 5

let numbered (r:N.nodes) (j:index) : Lemma (position (H.name_of (Plan.address (node r j))) == rank j) =
  match j with
  | Early | EarlySalt | Handshake | HandshakeSalt | Master -> ()

let row (r:N.nodes) (s:B.state) (i:nat) (j:index) =
  let h = Plan.address (node r j) in
  if rank j < i then P.tag s h (rank j >= 2) else s.stores (H.name_of h) == K.empty (H.name_of h)

let stage (r:N.nodes) (before s:B.state) (i:nat) =
  s.exponents == before.exponents /\
  (forall (j:index). row r s i j) /\
  (forall n. n <> ES /\ n <> ESALT /\ n <> HS /\ n <> HSALT /\ n <> AS ==> s.stores n == before.stores n)

let initial (x y:nat) (shared:SSProve.Word.word 256) (r:N.nodes) (s:B.state) :
  Lemma (requires N.initial s x y shared) (ensures stage r s s 0) =
  let one (j:index) : Lemma (let h = Plan.address (node r j) in s.stores (H.name_of h) == K.empty (H.name_of h)) =
    match j with | Early | EarlySalt | Handshake | HandshakeSalt | Master -> () in
  FStar.Classical.forall_intro one

let advance (r:N.nodes) (before s:B.state) (i:index) (v:H.handle) (t:B.state) :
  Lemma (requires stage r before s (rank i) /\ P.stored s (node r i) (rank i >= 2) v t)
    (ensures stage r before t (rank i+1)) =
  numbered r i;
  let one (j:index) : Lemma (row r t (rank i+1) j) =
    eliminate forall (k:index). row r s (rank i) k with j;
    numbered r j;
    if rank j = rank i then (match j,i with | Early,Early | EarlySalt,EarlySalt | Handshake,Handshake
      | HandshakeSalt,HandshakeSalt | Master,Master -> () | _ -> ()) else (
      let n = H.name_of (Plan.address (node r j)) in
      assert (n <> H.name_of (Plan.address (node r i)));
      assert (t.stores n == s.stores n)) in
  FStar.Classical.forall_intro one

private let parents (pr:C.primitives) (s:B.state) (op:Plan.legal_operation) (b:bool) :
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

let ready (pr:C.primitives) (x y:nat) (shared:SSProve.Word.word 256) (hello fin:bytes)
  (r:N.nodes{N.layout x y hello fin r}) (before:B.state{N.initial before x y shared})
  (s:B.state) (i:index) :
  Lemma (requires stage r before s (rank i)) (ensures P.inputs pr (node r i) s (rank i >= 2)) =
  match i with
  | Early -> parents pr s r.early false
  | EarlySalt -> parents pr s r.early_salt false
  | Handshake -> parents pr s r.handshake true
  | HandshakeSalt -> parents pr s r.handshake_salt true
  | Master -> parents pr s r.master true

let rec ordered (i:nat) (js:list index) : Tot prop (decreases js) =
  match js with | [] -> i == 5 | j::rest -> rank j == i /\ ordered (i+1) rest

private let cons (pr:C.primitives) (dh:Core.dh) (limit:nat) (op:Plan.legal_operation) (ops:list Plan.legal_operation)
  (s:B.state) (b:bool{P.inputs pr op s b}) (post:unit -> B.state -> prop)
  (next:(v:H.handle -> t:B.state{P.stored s op b v t} -> Lemma (Ho.wp (Plan.program ops) (Cmd.core pr dh limit) post t))) :
  Lemma (Ho.wp (Plan.program (op::ops)) (Cmd.core pr dh limit) post s) =
  P.canonical pr dh limit op s b;
  match op with
  | Plan.ExtractNode n l q ->
    assert (Plan.program ((Plan.ExtractNode n l q)::ops) == SSProve.Oracle.Call #Core.request #Core.response #unit (Core.Extract n l q) (fun _ -> Plan.program ops)) by (FStar.Tactics.trefl ());
    Ho.call_rule #Core.request #unit #B.state #Core.response (Core.Extract n l q) (fun _ -> Plan.program ops) (Cmd.core pr dh limit) (P.stored s op b) post next s
  | Plan.ExpandNode n p a ->
    assert (Plan.program ((Plan.ExpandNode n p a)::ops) == SSProve.Oracle.Call #Core.request #Core.response #unit (Core.Expand n p false a) (fun _ -> Plan.program ops)) by (FStar.Tactics.trefl ());
    Ho.call_rule #Core.request #unit #B.state #Core.response (Core.Expand n p false a) (fun _ -> Plan.program ops) (Cmd.core pr dh limit) (P.stored s op b) post next s

let rec chain (pr:C.primitives) (dh:Core.dh) (limit:nat) (x y:nat) (shared:SSProve.Word.word 256)
  (hello fin:bytes) (r:N.nodes{N.layout x y hello fin r}) (before:B.state{N.initial before x y shared})
  (i:nat) (js:list index{ordered i js}) (s:B.state{stage r before s i}) :
  Lemma (ensures Ho.wp (Plan.program (FStar.List.Tot.map (node r) js)) (Cmd.core pr dh limit)
    (fun _ t -> stage r before t 5) s) (decreases js) =
  match js with | [] -> () | j::rest ->
    let op = node r j in let step = Cmd.core pr dh limit in let b = rank j >= 2 in
    let middle = P.stored s op b in let post = fun (_:unit) t -> stage r before t 5 in
    let tail = Plan.program (FStar.List.Tot.map (node r) rest) in
    ready pr x y shared hello fin r before s j;
    let next (v:H.handle) (t:B.state{middle v t}) : Lemma (Ho.wp tail step post t) =
      advance r before s j v t;
      chain pr dh limit x y shared hello fin r before (i+1) rest t in
    assert (FStar.List.Tot.map (node r) js == op::FStar.List.Tot.map (node r) rest);
    cons pr dh limit op (FStar.List.Tot.map (node r) rest) s b (fun _ t -> stage r before t 5) next

let prefix (pr:C.primitives) (dh:Core.dh) (limit:nat) (x y:nat) (shared:SSProve.Word.word 256)
  (hello fin:bytes) (r:N.nodes{N.layout x y hello fin r}) (s:B.state{N.initial s x y shared}) :
  Lemma (let ops = [r.early;r.early_salt;r.handshake;r.handshake_salt;r.master] in
    D.supported (E.run (Plan.program ops) (Cmd.core pr dh limit) s) (Ho.outcome (fun _ t -> stage r s t 5))) =
  let js = [Early;EarlySalt;Handshake;HandshakeSalt;Master] in let ops = FStar.List.Tot.map (node r) js in
  assert_norm (ordered 0 [Early;EarlySalt;Handshake;HandshakeSalt;Master]);
  assert_norm (FStar.List.Tot.map (node r) [Early;EarlySalt;Handshake;HandshakeSalt;Master] ==
    [r.early;r.early_salt;r.handshake;r.handshake_salt;r.master]);
  initial x y shared r s;
  chain pr dh limit x y shared hello fin r s 0 js s;
  Ho.sound (Plan.program ops) (Cmd.core pr dh limit) (fun _ t -> stage r s t 5) s
