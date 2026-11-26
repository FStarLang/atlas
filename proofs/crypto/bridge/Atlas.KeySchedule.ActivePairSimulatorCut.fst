module Atlas.KeySchedule.ActivePairSimulatorCut

open FStar.Real

module Scope = Atlas.KeySchedule.ActivePairSimulatorAccess
module Prefix = Atlas.KeySchedule.ActivePairSimulatorPrefix
module Core = TLS.Core
module F = TLS.OutputFunctionality
module Sim = TLS.OutputSimulator
module X = SSProve.Context
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module A = SSProve.Access
module Ho = SSProve.Hoare

type code (a:Type0) = O.code Core.request Core.response a
unfold let quiet = Scope.permits Prefix.none

// Return the unexecuted request together with its original continuation.
let rec cut (#a:Type0) (p:code a) : Tot (code (code a)) (decreases p) =
  match p with
  | O.Ret _ -> O.Ret p | O.Fail -> O.Fail
  | O.Flip x y -> O.Flip (cut x) (cut y)
  | O.Choose w x y -> O.Choose w (cut x) (cut y)
  | O.Call q k -> if quiet q then O.Call q (fun v -> cut (k v)) else O.Ret p

let rec access (#a:Type0) (p:code a) : Lemma (A.uses (cut p) quiet) (decreases p) =
  match p with | O.Ret _ | O.Fail -> ()
  | O.Flip x y | O.Choose _ x y -> access x; access y
  | O.Call q k -> if quiet q then FStar.Classical.forall_intro (fun v -> access (k v))

let no_issuance (#a:Type0) (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat)
  (parse:TLS.Check.transcript) (p:code a) (local:Sim.state) (store:F.state) :
  Lemma (let impl = F.implementation (Sim.simulate pr dh l limit parse) in
    D.supported (E.run (X.reduce (cut p) impl local) F.step store)
      (Ho.outcome (fun _ st -> Prefix.unchanged store st))) =
  access p; Prefix.frame pr dh l limit parse (cut p) local store

let resume (#a:Type0) (p:code a) = p
private let later (#a:Type0) (q:Core.request) (k:Core.response q -> code a) (v:Core.response q) = cut (k v)
private let next (#a:Type0) (q:Core.request) (k:Core.response q -> code a) (v:Core.response q) = O.bind (cut (k v)) resume
private let branch (#a:Type0) (b:bool) (q:Core.request) (k:Core.response q -> code a) : code (code a) =
  if b then O.Call q (later q k) else O.Ret (O.Call q k)
private let opened (#a:Type0) (q:Core.request{quiet q}) (k:Core.response q -> code a) :
  Lemma (O.bind (cut (O.Call q k)) resume == O.Call q (next q k)) =
  assert (cut (O.Call q k) == branch (quiet q) q k) by (FStar.Tactics.trefl ());
  assert (branch true q k == O.Call q (later q k)) by (FStar.Tactics.trefl ());
  assert (O.bind (O.Call q (later q k)) resume == O.Call q (next q k)) by (FStar.Tactics.trefl ())

private let call_run (#a #s:Type0) (q:Core.request) (k:Core.response q -> code a)
  (step:E.handler Core.request Core.response s) (st:s) :
  Lemma (E.run (O.Call q k) step st == D.bind (step q st)
    (E.finish (fun vs -> E.run (k (fst vs)) step (snd vs)))) =
  assert (E.run (O.Call q k) step st == D.bind (step q st)
    (E.finish (fun vs -> E.run (k (fst vs)) step (snd vs)))) by (FStar.Tactics.trefl ())

let rec exact (#a #s:Type0) (p:code a) (step:E.handler Core.request Core.response s) (st:s) :
  Lemma (E.run (O.bind (cut p) resume) step st == E.run p step st) (decreases p) =
  match p with | O.Ret _ | O.Fail -> ()
  | O.Flip x y | O.Choose _ x y -> exact x step st; exact y step st
  | O.Call q k -> if quiet q then (
    let l = fun (vs:Core.response q & s) -> E.run (next q k (fst vs)) step (snd vs) in
    let r = fun (vs:Core.response q & s) -> E.run (k (fst vs)) step (snd vs) in
    let each (z:E.result (Core.response q & s)) : Lemma (E.finish l z == E.finish r z) =
      match z with | E.Win -> () | E.Normal (v,t) -> exact (k v) step t in
    FStar.Classical.forall_intro each; D.bind_ext (step q st) (E.finish l) (E.finish r);
    call_run q (next q k) step st; call_run q k step st; opened q k)

let step (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (parse:TLS.Check.transcript) :
  E.handler Core.request Core.response (Sim.state & F.state) =
  X.interpret (F.implementation (Sim.simulate pr dh l limit parse)) F.step
let observe (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (parse:TLS.Check.transcript)
  (p:code bool) (on_win:bool) (test:bool -> Tot real) :
  Lemma (D.expect (Sim.observe pr dh l limit parse p on_win) test ==
    D.expect (E.run p (step pr dh l limit parse) (Sim.initial,F.initial)) (fun z -> test (E.resolve on_win z))) =
  let impl = F.implementation (Sim.simulate pr dh l limit parse) in
  let prog = X.reduce p impl Sim.initial in
  calc (==) {
    D.expect (Sim.observe pr dh l limit parse p on_win) test;
    == {assert (Sim.observe pr dh l limit parse p on_win ==
          E.observe (O.bind (X.reduce p (F.implementation (Sim.simulate pr dh l limit parse)) Sim.initial)
            (fun z -> O.Ret (E.resolve on_win z))) F.step (D.Return F.initial) on_win) by (FStar.Tactics.trefl ())}
      D.expect (E.observe (O.bind prog (fun z -> O.Ret (E.resolve on_win z))) F.step (D.Return F.initial) on_win) test;
    == {X.resolve_observe prog F.step F.initial on_win test}
      D.expect (E.run prog F.step F.initial) (fun z -> test (E.resolve on_win (X.merge z)));
    == {X.sound p (F.implementation (Sim.simulate pr dh l limit parse)) F.step Sim.initial F.initial (fun z -> test (E.resolve on_win z))}
      D.expect (E.run p (step pr dh l limit parse) (Sim.initial,F.initial)) (fun z -> test (E.resolve on_win z));
  }

let observed (pr:TLS.Crypto.primitives) (dh:Core.dh) (l limit:nat) (parse:TLS.Check.transcript)
  (p:code bool) (on_win:bool) (test:bool -> Tot real) :
  Lemma (D.expect (Sim.observe pr dh l limit parse (O.bind (cut p) resume) on_win) test ==
    D.expect (Sim.observe pr dh l limit parse p on_win) test) =
  observe pr dh l limit parse (O.bind (cut p) resume) on_win test;
  observe pr dh l limit parse p on_win test;
  exact p (step pr dh l limit parse) (Sim.initial,F.initial)
