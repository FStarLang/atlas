module Atlas.KeySchedule.EntropyObservation

open FStar.Real

module Program = Atlas.KeySchedule.EntropyProgram
module Random = Atlas.KeySchedule.RandomTrace
module RT = TLS13.Crypto.RandomTrace
module O = SSProve.Oracle
module D = SSProve.Distribution

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let map (#a #b:Type0) (code:Program.code a) (observe:a -> Tot b) : Program.code b =
  O.bind code (fun result -> O.Ret (observe result))

let rec sequential (#a #b:Type0) (code:Program.code a) (observe:a -> Tot b)
  : Lemma
      (requires Program.sequential code)
      (ensures Program.sequential (map code observe))
      (decreases code)
  =
  match code with
  | O.Ret _ -> ()
  | O.Call _ next -> FStar.Classical.forall_intro (fun value -> sequential (next value) observe)
  | _ -> false_elim ()

let rec trace (#a #b:Type0) (code:Program.code a) (observe:a -> Tot b) (events:RT.trace) (result:a)
  : Lemma
      (requires Program.executes code events result)
      (ensures Program.executes (map code observe) events (observe result))
      (decreases code)
  =
  match code with
  | O.Ret _ -> ()
  | O.Call width next ->
    (match events with
     | event::rest -> trace (next event.value) observe rest result
     | [] -> false_elim ())
  | _ -> false_elim ()

let expectation (#a #b:Type0) (code:Program.code a) (observe:a -> Tot b)
  (rng:Random.source) (history:RT.trace) (test:b -> Tot real)
  : Lemma (
      D.expect (Program.run (map code observe) rng history) test ==
      D.expect (Program.run code rng history) (fun result -> test (observe result)))
  =
  assert (Program.run (map code observe) rng history ==
    D.map fst (O.run (map code observe) (Program.handler rng) history)) by (FStar.Tactics.trefl ());
  assert (Program.run code rng history ==
    D.map fst (O.run code (Program.handler rng) history)) by (FStar.Tactics.trefl ());
  D.expect_map_as #(b & RT.trace) #b (O.run (map code observe) (Program.handler rng) history)
    fst test (fun result -> test (fst result));
  O.run_bind code (fun result -> O.Ret (observe result)) (Program.handler rng) history
    (fun result -> test (fst result));
  D.expect_ext (O.run code (Program.handler rng) history)
    (fun result -> D.expect (O.run (O.Ret (observe (fst result))) (Program.handler rng) (snd result))
      (fun result -> test (fst result)))
    (fun result -> test (observe (fst result)));
  D.expect_map_as #(a & RT.trace) #a (O.run code (Program.handler rng) history) fst
    (fun result -> test (observe result)) (fun result -> test (observe (fst result)))
