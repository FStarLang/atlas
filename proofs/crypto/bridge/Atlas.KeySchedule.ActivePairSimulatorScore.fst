module Atlas.KeySchedule.ActivePairSimulatorScore

open FStar.Real
open TLS.Types
module J = Atlas.KeySchedule.ActivePairSimulatorIssuance
module T = Atlas.KeySchedule.ActivePairSimulatorExpand
module P = Atlas.KeySchedule.ActivePairSimulatorPrefix
module N = Atlas.KeySchedule.NoPSKExecution
module Plan = Atlas.KeySchedule.Plan
module R = Atlas.KeySchedule.ActivePairIdealReads
module I = Atlas.KeySchedule.ActivePairIdealPrefix
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module H = TLS.Handles
module Check = TLS.Check
module K = TLS.Store
module M = TLS.Mapping
module B = TLS.Components
module X = SSProve.Context
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

let client (r:N.nodes) : R.client = Plan.address r.client_handshake
let server (r:N.nodes) : R.server = Plan.address r.server_handshake

type answers = R.answer & R.answer
let read_pair (c:R.client) (h:R.server) (_:unit) : J.code answers =
  O.Call (TLS.Core.GetOutput c) (fun kc -> O.Call (TLS.Core.GetOutput h) (fun ks -> O.Ret (kc,ks)))
let deliver (go:R.answer -> R.answer -> R.program) (z:E.result (answers & Sim.state)) =
  match z with | E.Win -> O.Ret false | E.Normal ((kc,ks),_) -> go kc ks

let experiment (pr:TLS.Crypto.primitives) (dh:TLS.Core.dh) (parse:Check.transcript) (limit:nat)
  (r:N.nodes) (st:Sim.state) (go:R.answer -> R.answer -> R.program) =
  let impl = F.implementation (Sim.simulate pr dh 0 limit parse) in
  O.bind (X.reduce (O.bind (Plan.program (P.last r)) (read_pair (client r) (server r))) impl st) (deliver go)

private let interrupted (c:R.client) : R.program = J.fresh c O.Fail
private let at_client (c:R.client) (h:R.server) (go:R.answer -> R.answer -> R.program) (_:unit) = R.trial c h go
let ideal (c:R.client) (h:R.server) (go:R.answer -> R.answer -> R.program) =
  I.issue c (at_client c h go)

private let eta (go:R.answer -> R.answer -> R.program) (c h:R.answer) = go c h
private let normalized (c:R.client) (h:R.server) (go:R.answer -> R.answer -> R.program)
  (sim:F.simulator Sim.state) (st:Sim.state) :
  Lemma (O.bind (J.fresh c (J.fresh h (X.reduce (read_pair c h ()) (F.implementation sim) st))) (deliver go) ==
    ideal c h (eta go)) =
  assert (O.bind (J.fresh c (J.fresh h (X.reduce (read_pair c h ()) (F.implementation sim) st))) (deliver go) ==
    ideal c h (eta go)) by (FStar.Tactics.trefl ())

private let call_ext (q:F.request) (k j:F.response q -> R.program) (s:F.state)
  (law:(v:F.response q -> st:F.state -> Lemma (E.run (k v) F.step st == E.run (j v) F.step st))) :
  Lemma (E.run (O.Call q k) F.step s == E.run (O.Call q j) F.step s) =
  let left = fun (vs:F.response q & F.state) -> E.run (k (fst vs)) F.step (snd vs) in
  let right = fun (vs:F.response q & F.state) -> E.run (j (fst vs)) F.step (snd vs) in
  let each (z:E.result (F.response q & F.state)) : Lemma (E.finish left z == E.finish right z) =
    match z with | E.Win -> () | E.Normal (v,st) -> law v st in
  let unroll (f:F.response q -> R.program) :
    Lemma (E.run (O.Call q f) F.step s == D.bind (F.step q s)
      (E.finish (fun vs -> E.run (f (fst vs)) F.step (snd vs)))) =
    assert (E.run (O.Call q f) F.step s == D.bind (F.step q s)
      (E.finish (fun vs -> E.run (f (fst vs)) F.step (snd vs)))) by (FStar.Tactics.trefl ()) in
  unroll k; unroll j;
  FStar.Classical.forall_intro each; D.bind_ext (F.step q s) (E.finish left) (E.finish right)

private let eta_run (c:R.client) (h:R.server) (go:R.answer -> R.answer -> R.program) (s:F.state) :
  Lemma (E.run (ideal c h (eta go)) F.step s == E.run (ideal c h go) F.step s) =
  let shape (k:R.answer -> R.answer -> R.program) : Lemma (ideal c h k == O.Call (F.Fresh c) (at_client c h k)) =
    assert (ideal c h k == O.Call (F.Fresh c) (at_client c h k)) by (FStar.Tactics.trefl ()) in
  shape go; shape (eta go);
  let pair (st:F.state) = call_ext (F.Read c) (R.second h (eta go)) (R.second h go) st
    (fun kc st -> call_ext (F.Read h) (eta go kc) (go kc) st (fun _ _ -> ())) in
  call_ext (F.Fresh c) (at_client c h (eta go)) (at_client c h go) s
    (fun _ st -> call_ext (F.Fresh h) (R.both c h (eta go)) (R.both c h go) st (fun _ st -> pair st))

private let interrupted_zero (c:R.client) (s:F.state) :
  Lemma (D.probability (E.run (interrupted c) F.step s) I.bit == 0.0R) =
  let sub (_:unit) : R.program = O.Fail in
  let rec zero (d:D.dist (E.result (unit & F.state))) :
    Lemma (D.probability (E.bind d (R.cont sub)) I.bit == 0.0R) (decreases d) =
    match d with | D.Choice l r | D.Weighted _ l r -> zero l; zero r
    | D.Return (E.Normal ((),_)) | D.Return E.Win | D.Abort -> () in
  zero (F.step (F.Fresh c) s);
  assert (E.run (interrupted c) F.step s == E.bind (F.step (F.Fresh c) s)
    (R.cont (fun _ -> O.Fail))) by (FStar.Tactics.trefl ())

let interrupted_score (c:R.client) (s:F.state) :
  Lemma (D.probability (E.run (J.fresh c (O.Fail <: R.program)) F.step s) I.bit == 0.0R) =
  interrupted_zero c s

let ideal_eta (c:R.client) (h:R.server) (go:R.answer -> R.answer -> R.program) (s:F.state) :
  Lemma (E.run (J.fresh c (J.fresh h (O.Call (F.Read c) (fun kc -> O.Call (F.Read h) (fun ks -> go kc ks))))) F.step s ==
    E.run (ideal c h go) F.step s) =
  assert (J.fresh c (J.fresh h (O.Call (F.Read c) (fun kc -> O.Call (F.Read h) (fun ks -> go kc ks)))) ==
    ideal c h (eta go)) by (FStar.Tactics.trefl ());
  eta_run c h go s

let compare (pr:TLS.Crypto.primitives) (dh:TLS.Core.dh) (parse:Check.transcript) (limit:nat)
  (u v:nat) (args finished:bytes) (r:N.nodes{N.layout u v args finished r})
  (canon:H.handle{H.name_of canon == HS /\ H.algorithm canon == Some SHA256 /\ H.level canon <= limit})
  (m:M.table) (s:B.state) (key:TLS.Secrets.secret) (store:F.state) (go:R.answer -> R.answer -> R.program) :
  Lemma (requires N.compatible parse u v args args /\ m (Plan.address r.handshake) == Some canon /\
      (s.stores HS).keys canon == Some {K.value=key;honest=true})
    (ensures D.probability (E.run (experiment pr dh parse limit r (m,s) go) F.step store) I.bit <=.
      D.probability (E.run (ideal (Plan.address r.client_handshake) (Plan.address r.server_handshake) go) F.step store) I.bit) =
  let p = Plan.address r.handshake in let c = Plan.address r.client_handshake in let h = Plan.address r.server_handshake in
  let ca = J.address CHT args p canon in let ha = J.address SHT args p canon in
  let prog = experiment pr dh parse limit r (m,s) go in
  J.plan pr dh parse limit u v args finished r canon m s key (read_pair c h);
  D.probability_bounds (E.run (ideal c h go) F.step store) I.bit;
  match T.evaluated pr limit SHA256 args ca.label key s with | None -> assert (prog == O.Fail)
  | Some sc -> match T.evaluated pr limit SHA256 args ha.label key sc with
    | None ->
      assert (O.bind (J.fresh c (O.Fail <: J.output (E.result (answers & Sim.state)))) (deliver go) ==
        interrupted c) by (FStar.Tactics.trefl ());
      interrupted_zero c store
    | Some sh ->
      let st = M.put (M.put m ca.src ca.dst) ha.src ha.dst,sh in
      normalized c h go (Sim.simulate pr dh 0 limit parse) st;
      eta_run c h go store

type resume = R.answer -> R.answer -> R.program
noeq type game (c:R.client) (h:R.server) = {
  run:resume -> R.program;
  bound:go:resume -> store:F.state -> Lemma
    (D.probability (E.run (run go) F.step store) I.bit <=.
      D.probability (E.run (ideal c h go) F.step store) I.bit)
}

let identity (r:N.nodes) : g:game (client r) (server r){forall go. g.run go == ideal (client r) (server r) go} =
  {run=ideal (client r) (server r);bound=(fun _ _ -> ())}

let simulator (pr:TLS.Crypto.primitives) (dh:TLS.Core.dh) (parse:Check.transcript) (limit u v:nat)
  (args finished:bytes) (r:N.nodes{N.layout u v args finished r /\ N.compatible parse u v args args})
  (canon:H.handle{H.name_of canon == HS /\ H.algorithm canon == Some SHA256 /\ H.level canon <= limit})
  (m:M.table{m (Plan.address r.handshake) == Some canon}) (s:B.state)
  (key:TLS.Secrets.secret{(s.stores HS).keys canon == Some {K.value=key;honest=true}}) :
  g:game (client r) (server r){forall go. g.run go == experiment pr dh parse limit r (m,s) go} =
  {run=experiment pr dh parse limit r (m,s);
   bound=(fun go store -> compare pr dh parse limit u v args finished r canon m s key store go)}
