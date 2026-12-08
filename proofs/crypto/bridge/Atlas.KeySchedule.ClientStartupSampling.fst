module Atlas.KeySchedule.ClientStartupSampling

open FStar.Real

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CH = TLS13.Impl.Client.HandshakeTrace
module CT = TLS13.Impl.Client.Types
module Q = TLS13.Impl.ConnectionState.Queries
module CLH = TLS13.Impl.ConnectionState.LocalHandshake
module Startup = Atlas.KeySchedule.ClientStartup
module KEX = TLS13.KEX
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Entropy = Atlas.KeySchedule.Entropy
module D = SSProve.Distribution
module L = FStar.List.Tot
module ID = FStar.IndefiniteDescription
module Program = Atlas.KeySchedule.EntropyProgram
module O = SSProve.Oracle

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let widths : list nat = L.append [32;32;32] (if KEX.client_offers_hybrid then [96] else [])

type samples (sizes:list nat) = draws:RT.trace{L.map (fun event -> event.RT.width) draws == sizes}

private let prepend (size:nat) (value:option (B.bytes_of_len size)) (sizes:list nat)
  (rest:samples sizes) : samples (size::sizes) =
  {RT.width=size; RT.value=value}::rest

private let rec batch (sizes:list nat) (rng:Random.source) (history:RT.trace)
  : Tot (D.dist (samples sizes)) (decreases sizes) =
  match sizes with
  | [] -> D.Return []
  | size::rest ->
    D.bind (rng history size) (fun value ->
      D.map (prepend size value rest)
        (batch rest rng (L.append history [{RT.width=size; RT.value=value}])))

private let batch_after (size:nat) (rest:list nat) (rng:Random.source) (history:RT.trace)
  (value:option (B.bytes_of_len size)) : D.dist (samples (size::rest)) =
  D.map (prepend size value rest)
    (batch rest rng (L.append history [{RT.width=size; RT.value=value}]))

private let batch_step (size:nat) (rest:list nat) (rng:Random.source) (history:RT.trace)
  (test:samples (size::rest) -> Tot real)
  : Lemma (D.expect (batch (size::rest) rng history) test ==
      D.expect (D.bind (rng history size) (batch_after size rest rng history)) test)
  =
  assert (D.expect (batch (size::rest) rng history) test ==
    D.expect (D.bind (rng history size) (batch_after size rest rng history)) test)
    by (FStar.Tactics.trefl ())

private let rec batch_refines (sizes:list nat) (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (batch sizes rng history) (batch sizes (Random.ideal_source policy) history))
      (decreases sizes)
  =
  match sizes with
  | [] -> ()
  | size::rest ->
    let one (value:option (B.bytes_of_len size))
      : Lemma (D.equivalent (batch_after size rest rng history value)
          (batch_after size rest (Random.ideal_source policy) history value)) =
      let next = L.append history [{RT.width=size; RT.value=value}] in
      batch_refines rest rng policy next;
      let observed (test:samples (size::rest) -> Tot real)
        : Lemma (D.expect (batch_after size rest rng history value) test ==
            D.expect (batch_after size rest (Random.ideal_source policy) history value) test) =
        D.expect_map (batch rest rng next) (prepend size value rest) test;
        D.expect_map (batch rest (Random.ideal_source policy) next) (prepend size value rest) test in
      FStar.Classical.forall_intro observed in
    FStar.Classical.forall_intro one;
    let law (test:samples (size::rest) -> Tot real)
      : Lemma (D.expect (batch (size::rest) rng history) test ==
          D.expect (batch (size::rest) (Random.ideal_source policy) history) test) =
      batch_step size rest rng history test;
      batch_step size rest (Random.ideal_source policy) history test;
      D.bind_congr (rng history size) (Random.ideal_source policy history size)
        (batch_after size rest rng history) (batch_after size rest (Random.ideal_source policy) history) test in
    FStar.Classical.forall_intro law

private let rec batch_normalized (sizes:list nat) (policy:Random.failure_policy) (history:RT.trace)
  : Lemma (ensures D.mass (batch sizes (Random.ideal_source policy) history) == 1.0R)
      (decreases sizes)
  =
  match sizes with
  | [] -> ()
  | size::rest ->
    let source = Random.ideal_source policy in
    batch_step size rest source history (fun _ -> 1.0R);
    let one (value:option (B.bytes_of_len size))
      : Lemma (D.mass (batch_after size rest source history value) == 1.0R) =
      let next = L.append history [{RT.width=size; RT.value=value}] in
      batch_normalized rest policy next;
      D.expect_map (batch rest source next) (prepend size value rest) (fun _ -> 1.0R) in
    FStar.Classical.forall_intro one;
    D.expect_bind (source history size) (batch_after size rest source history) (fun _ -> 1.0R);
    D.expect_ext (source history size)
      (fun value -> D.mass (batch_after size rest source history value)) (fun _ -> 1.0R);
    Entropy.attempt_normalized size (policy (RT.public_history history) size);
    assert (D.mass (source history size) == 1.0R);
    assert (D.mass (D.bind (source history size) (batch_after size rest source history)) == 1.0R);
    assert (D.expect (batch (size::rest) source history) (fun _ -> 1.0R) == 1.0R);
    D.expect_ext (batch sizes source history) (fun (_:samples (size::rest)) -> 1.0R)
      (fun (_:samples sizes) -> 1.0R)

type outcome = {
  draws: samples widths;
  successful: (success:bool{success == CLH.successful_draws draws})
}

let observed (draws:samples widths) : outcome =
  {draws; successful=CLH.successful_draws draws}

let run (rng:Random.source) (history:RT.trace) : D.dist outcome =
  D.map observed (batch widths rng history)

private let rec batch_public (sizes:list nat) (policy:Random.failure_policy) (h1 h2:RT.trace)
  : Lemma (requires RT.public_history h1 == RT.public_history h2)
    (ensures batch sizes (Random.ideal_source policy) h1 == batch sizes (Random.ideal_source policy) h2)
    (decreases sizes) =
  match sizes with
  | [] -> ()
  | n::rest ->
    let rng = Random.ideal_source policy in
    let one (v:option (B.bytes_of_len n)) : Lemma
      (batch_after n rest rng h1 v == batch_after n rest rng h2 v) =
      let ds = [{RT.width=n;RT.value=v}] in
      FStar.List.Tot.Properties.map_append (fun (e:RT.event) -> e.width,Some? e.value) h1 ds;
      FStar.List.Tot.Properties.map_append (fun (e:RT.event) -> e.width,Some? e.value) h2 ds;
      batch_public rest policy (L.append h1 ds) (L.append h2 ds) in
    FStar.Classical.forall_intro one;
    D.bind_ext (rng h1 n) (batch_after n rest rng h1) (batch_after n rest rng h2);
    assert (batch (n::rest) rng h1 == D.bind (rng h1 n) (batch_after n rest rng h1)) by (FStar.Tactics.trefl ());
    assert (batch (n::rest) rng h2 == D.bind (rng h2 n) (batch_after n rest rng h2)) by (FStar.Tactics.trefl ())

let run_public (policy:Random.failure_policy) (h1 h2:RT.trace)
  : Lemma (requires RT.public_history h1 == RT.public_history h2)
    (ensures run (Random.ideal_source policy) h1 == run (Random.ideal_source policy) h2) =
  batch_public widths policy h1 h2

let run_refines (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (run rng history) (run (Random.ideal_source policy) history))
  =
  batch_refines widths rng policy history;
  let law (test:outcome -> Tot real)
    : Lemma (D.expect (run rng history) test == D.expect (run (Random.ideal_source policy) history) test) =
    D.expect_map (batch widths rng history) observed test;
    D.expect_map (batch widths (Random.ideal_source policy) history) observed test in
  FStar.Classical.forall_intro law

let run_normalized (rng:Random.source) (policy:Random.failure_policy) (history:RT.trace)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.mass (run rng history) == 1.0R)
  =
  run_refines rng policy history;
  batch_normalized widths policy history;
  D.expect_map (batch widths (Random.ideal_source policy) history) observed (fun _ -> 1.0R)

private let batch_expectation (size:nat) (rest:list nat) (rng:Random.source) (history:RT.trace)
  (test:samples (size::rest) -> Tot real)
  : Lemma (
      D.expect (batch (size::rest) rng history) test ==
      D.expect (rng history size) (fun value ->
        D.expect (batch rest rng (L.append history [{RT.width=size; RT.value=value}]))
          (fun tail -> test (prepend size value rest tail))))
  =
  batch_step size rest rng history test;
  D.expect_bind (rng history size) (batch_after size rest rng history) test;
  let one (value:option (B.bytes_of_len size))
    : Lemma (
        D.expect (batch_after size rest rng history value) test ==
        D.expect (batch rest rng (L.append history [{RT.width=size; RT.value=value}]))
          (fun tail -> test (prepend size value rest tail))) =
    D.expect_map (batch rest rng (L.append history [{RT.width=size; RT.value=value}]))
      (prepend size value rest) test in
  FStar.Classical.forall_intro one;
  D.expect_ext (rng history size)
    (fun value -> D.expect (batch_after size rest rng history value) test)
    (fun value -> D.expect (batch rest rng (L.append history [{RT.width=size; RT.value=value}]))
      (fun tail -> test (prepend size value rest tail)))

let classical_samples (random own:option (B.bytes_of_len 32))
  (auxiliary:option (B.bytes_of_len 32){not KEX.client_offers_hybrid})
  : draws:samples widths{draws == [{RT.width=32; RT.value=random};
      {RT.width=32; RT.value=own}; {RT.width=32; RT.value=auxiliary}]} =
  let third = prepend 32 auxiliary [] [] in
  assert (third == [{RT.width=32; RT.value=auxiliary}]);
  let second = prepend 32 own [32] third in
  assert (second == [{RT.width=32; RT.value=own}; {RT.width=32; RT.value=auxiliary}]);
  let draws = prepend 32 random [32;32] second in
  assert (widths == [32;32;32])
    by (FStar.Tactics.norm [delta_only [`%widths; `%L.append]; iota; zeta]; FStar.Tactics.smt ());
  assert (draws == [{RT.width=32; RT.value=random};
    {RT.width=32; RT.value=own}; {RT.width=32; RT.value=auxiliary}]);
  draws

let after_classical_draw (history:RT.trace) (value:option (B.bytes_of_len 32)) : RT.trace =
  L.append history [{RT.width=32; RT.value=value}]

let classical_expectation (rng:Random.source) (history:RT.trace) (test:outcome -> Tot real)
  : Lemma
      (requires not KEX.client_offers_hybrid)
      (ensures
        D.expect (run rng history) test ==
        D.expect (rng history 32) (fun random ->
          D.expect (rng (after_classical_draw history random) 32) (fun own ->
            D.expect (rng (after_classical_draw (after_classical_draw history random) own) 32) (fun auxiliary ->
              test (observed (classical_samples random own auxiliary))))))
  =
  assert (widths == [32;32;32])
    by (FStar.Tactics.norm [delta_only [`%widths; `%L.append]; iota; zeta]; FStar.Tactics.smt ());
  assert (run rng history == D.map observed (batch widths rng history)) by (FStar.Tactics.trefl ());
  D.expect_map (batch widths rng history) observed test;
  D.expect_ext (batch widths rng history)
    (fun (draws:samples widths) -> test (observed draws))
    (fun (draws:samples [32;32;32]) -> test (observed draws));
  batch_expectation 32 [32;32] rng history (fun draws -> test (observed draws));
  let outer (random:option (B.bytes_of_len 32))
    : Lemma (
        D.expect (batch [32;32] rng (after_classical_draw history random))
          (fun rest -> test (observed (prepend 32 random [32;32] rest))) ==
        D.expect (rng (after_classical_draw history random) 32) (fun own ->
          D.expect (rng (after_classical_draw (after_classical_draw history random) own) 32) (fun auxiliary ->
            test (observed (classical_samples random own auxiliary))))) =
    let after_one rest = test (observed (prepend 32 random [32;32] rest)) in
    batch_expectation 32 [32] rng (after_classical_draw history random) after_one;
    let inner (own:option (B.bytes_of_len 32))
      : Lemma (
          D.expect (batch [32] rng (after_classical_draw (after_classical_draw history random) own))
            (fun rest -> after_one (prepend 32 own [32] rest)) ==
          D.expect (rng (after_classical_draw (after_classical_draw history random) own) 32) (fun auxiliary ->
            test (observed (classical_samples random own auxiliary)))) =
      batch_expectation 32 [] rng (after_classical_draw (after_classical_draw history random) own)
        (fun rest -> after_one (prepend 32 own [32] rest));
      D.expect_ext (rng (after_classical_draw (after_classical_draw history random) own) 32)
        (fun auxiliary -> D.expect (batch [] rng
          (L.append (after_classical_draw (after_classical_draw history random) own)
            [{RT.width=32; RT.value=auxiliary}]))
          (fun rest -> after_one (prepend 32 own [32] (prepend 32 auxiliary [] rest))))
        (fun auxiliary -> test (observed (classical_samples random own auxiliary))) in
    FStar.Classical.forall_intro inner;
    D.expect_ext (rng (after_classical_draw history random) 32)
      (fun own -> D.expect (batch [32] rng
        (L.append (after_classical_draw history random) [{RT.width=32; RT.value=own}]))
        (fun rest -> after_one (prepend 32 own [32] rest)))
      (fun own -> D.expect (rng (after_classical_draw (after_classical_draw history random) own) 32)
        (fun auxiliary -> test (observed (classical_samples random own auxiliary)))) in
  FStar.Classical.forall_intro outer;
  D.expect_ext (rng history 32)
    (fun random -> D.expect (batch [32;32] rng (L.append history [{RT.width=32; RT.value=random}]))
      (fun rest -> test (observed (prepend 32 random [32;32] rest))))
    (fun random ->
      D.expect (rng (after_classical_draw history random) 32) (fun own ->
        D.expect (rng (after_classical_draw (after_classical_draw history random) own) 32) (fun auxiliary ->
          test (observed (classical_samples random own auxiliary)))))

private let start_widths (start:CS.handshake_start)
  : Lemma (L.map (fun event -> event.RT.width) (CLH.start_draws start) == widths)
  =
  assert (L.map (fun event -> event.RT.width) (CLH.start_draws start) == widths)
    by (FStar.Tactics.norm [delta_only [`%CLH.start_draws; `%CLH.startup_draws; `%widths; `%L.map; `%L.append];
      iota; zeta]; FStar.Tactics.smt ())

let selected_widths (before after:CS.connection_state) (draws:RT.trace)
  : Lemma
      (requires Startup.selected before after draws)
      (ensures L.map (fun event -> event.RT.width) draws == widths)
  =
  reveal_opaque (`%Startup.selected) Startup.selected;
  let start = ID.indefinite_description_ghost CS.handshake_start
    (fun start -> draws == CLH.start_draws start) in
  start_widths start

let actual (step:CH.step)
  : Ghost outcome
      (requires CH.valid step /\ CH.Local? step.action /\ Q.client_start_ready step.before)
      (ensures (fun result ->
        step.final_history == L.append step.history result.draws /\ result == observed result.draws /\
        (match step.action with
         | CH.Local local _ _ ->
           (result.successful <==> local.ready_local_resp.status == CT.StepOk) /\
           (result.successful ==> Startup.selected step.before step.after result.draws)
         | _ -> False)))
  =
  let draws = Startup.actual step in
  match step.action with
  | CH.Local local _ _ ->
    (if local.ready_local_resp.status = CT.StepOk then selected_widths step.before step.after draws);
    observed draws
  | _ -> false_elim ()

private let rec batch_program (#a:Type0) (sizes:list nat) (observe:samples sizes -> Tot a)
  : Tot (Program.code a) (decreases sizes) =
  match sizes with
  | [] -> O.Ret (observe [])
  | size::rest -> O.Call #nat #Program.response #a size (fun value ->
      batch_program rest (fun tail -> observe (prepend size value rest tail)))

private let batch_next (#a:Type0) (size:nat) (rest:list nat)
  (observe:samples (size::rest) -> Tot a) (value:Program.response size) : Program.code a =
  batch_program rest (fun tail -> observe (prepend size value rest tail))

private let batch_program_step (#a:Type0) (size:nat) (rest:list nat)
  (observe:samples (size::rest) -> Tot a)
  : Lemma (batch_program (size::rest) observe == O.Call #nat #Program.response #a size (batch_next size rest observe))
  = assert (batch_program (size::rest) observe ==
      O.Call #nat #Program.response #a size (batch_next size rest observe))
      by (FStar.Tactics.trefl ())

private let rec batch_sequential (#a:Type0) (sizes:list nat) (observe:samples sizes -> Tot a)
  : Lemma (ensures Program.sequential (batch_program sizes observe)) (decreases sizes) =
  match sizes with
  | [] -> ()
  | size::rest ->
    let one (value:Program.response size)
      : Lemma (Program.sequential
          (batch_program rest (fun tail -> observe (prepend size value rest tail)))) =
      batch_sequential rest (fun tail -> observe (prepend size value rest tail)) in
    FStar.Classical.forall_intro one;
    Program.call_sequential size (batch_next size rest observe);
    batch_program_step size rest observe

private let rec batch_trace (#a:Type0) (sizes:list nat) (observe:samples sizes -> Tot a)
  (draws:samples sizes)
  : Lemma (ensures Program.executes (batch_program sizes observe) draws (observe draws))
      (decreases sizes) =
  match sizes,draws with
  | [],[] -> ()
  | size::rest,event::tail ->
    batch_trace rest (fun tail -> observe (prepend size event.RT.value rest tail)) tail;
    assert (draws == prepend size event.value rest tail);
    batch_program_step size rest observe;
    assert (batch_next size rest observe event.value ==
      batch_program rest (fun tail -> observe (prepend size event.value rest tail)))
      by (FStar.Tactics.trefl ());
    Program.call_trace size (batch_next size rest observe) event.value tail (observe draws)
  | _,_ -> false_elim ()

private let rec batch_program_expectation (#a:Type0) (sizes:list nat)
  (observe:samples sizes -> Tot a) (rng:Random.source) (history:RT.trace) (test:a -> Tot real)
  : Lemma (ensures D.expect (Program.run (batch_program sizes observe) rng history) test ==
      D.expect (batch sizes rng history) (fun draws -> test (observe draws)))
      (decreases sizes) =
  match sizes with
  | [] -> ()
  | size::rest ->
    let next = batch_next size rest observe in
    batch_program_step size rest observe;
    Program.call rng history size next test;
    batch_expectation size rest rng history (fun draws -> test (observe draws));
    D.expect_ext (batch sizes rng history)
      (fun (draws:samples sizes) -> test (observe draws))
      (fun (draws:samples (size::rest)) -> test (observe draws));
    let one (value:Program.response size)
      : Lemma (D.expect (Program.run (next value) rng
            (L.append history [{RT.width=size; RT.value=value}])) test ==
          D.expect (batch rest rng (L.append history [{RT.width=size; RT.value=value}]))
            (fun tail -> test (observe (prepend size value rest tail)))) =
      batch_program_expectation rest (fun tail -> observe (prepend size value rest tail)) rng
        (L.append history [{RT.width=size; RT.value=value}]) test in
    FStar.Classical.forall_intro one;
    D.expect_ext (rng history size)
      (fun value -> D.expect (Program.run (next value) rng
        (L.append history [{RT.width=size; RT.value=value}])) test)
      (fun value -> D.expect (batch rest rng (L.append history [{RT.width=size; RT.value=value}]))
        (fun tail -> test (observe (prepend size value rest tail))))

let with_samples (#a:Type0) (observe:outcome -> Tot a) : Program.code a =
  batch_program widths (fun draws -> observe (observed draws))

let with_samples_sequential (#a:Type0) (observe:outcome -> Tot a)
  : Lemma (Program.sequential (with_samples observe))
  = batch_sequential widths (fun draws -> observe (observed draws))

let with_samples_trace (#a:Type0) (observe:outcome -> Tot a) (startup:outcome)
  : Lemma (Program.executes (with_samples observe) startup.draws (observe startup))
  = batch_trace widths (fun draws -> observe (observed draws)) startup.draws

let with_samples_expectation (#a:Type0) (observe:outcome -> Tot a)
  (rng:Random.source) (history:RT.trace) (test:a -> Tot real)
  : Lemma (D.expect (Program.run (with_samples observe) rng history) test ==
      D.expect (run rng history) (fun startup -> test (observe startup)))
  =
  batch_program_expectation widths (fun draws -> observe (observed draws)) rng history test;
  D.expect_map (batch widths rng history) observed (fun startup -> test (observe startup))

(* --- The X25519MLKEM768 offer: four startup draws [32;32;32;96]. ---
   The classical statements above are the [not KEX.client_offers_hybrid]
   case; [offer_expectation] covers both builds. *)

let hybrid_samples (random own auxiliary:option (B.bytes_of_len 32))
  (hybrid:option (B.bytes_of_len 96){KEX.client_offers_hybrid})
  : draws:samples widths{draws == [{RT.width=32; RT.value=random};
      {RT.width=32; RT.value=own}; {RT.width=32; RT.value=auxiliary}; {RT.width=96; RT.value=hybrid}]} =
  let fourth = prepend 96 hybrid [] [] in
  assert (fourth == [{RT.width=96; RT.value=hybrid}]);
  let third = prepend 32 auxiliary [96] fourth in
  let second = prepend 32 own [32;96] third in
  let draws = prepend 32 random [32;32;96] second in
  assert (widths == [32;32;32;96])
    by (FStar.Tactics.norm [delta_only [`%widths; `%L.append]; iota; zeta]; FStar.Tactics.smt ());
  assert (draws == [{RT.width=32; RT.value=random}; {RT.width=32; RT.value=own};
    {RT.width=32; RT.value=auxiliary}; {RT.width=96; RT.value=hybrid}]);
  draws

private let hybrid_innermost (rng:Random.source) (h3:RT.trace)
  (random own auxiliary:option (B.bytes_of_len 32)) (test:outcome -> Tot real)
  (k:samples [96] -> Tot real)
  : Lemma (requires KEX.client_offers_hybrid /\ widths == [32;32;32;96] /\
      (forall (rest:samples [96]). k rest == test (observed (prepend 32 random [32;32;96]
          (prepend 32 own [32;96] (prepend 32 auxiliary [96] rest))))))
    (ensures
      D.expect (batch [96] rng (after_classical_draw h3 auxiliary)) k ==
      D.expect (rng (after_classical_draw h3 auxiliary) 96) (fun hybrid ->
        test (observed (hybrid_samples random own auxiliary hybrid))))
  =
  let h4 = after_classical_draw h3 auxiliary in
  batch_expectation 96 [] rng h4 k;
  let one (hybrid:option (B.bytes_of_len 96))
    : Lemma (D.expect (batch [] rng (L.append h4 [{RT.width=96; RT.value=hybrid}]))
        (fun rest -> k (prepend 96 hybrid [] rest)) ==
      test (observed (hybrid_samples random own auxiliary hybrid))) =
    assert (prepend 96 hybrid [] [] == [{RT.width=96; RT.value=hybrid}]) in
  FStar.Classical.forall_intro one;
  D.expect_ext (rng h4 96)
    (fun hybrid -> D.expect (batch [] rng (L.append h4 [{RT.width=96; RT.value=hybrid}]))
      (fun rest -> k (prepend 96 hybrid [] rest)))
    (fun hybrid -> test (observed (hybrid_samples random own auxiliary hybrid)))

let hybrid_expectation (rng:Random.source) (history:RT.trace) (test:outcome -> Tot real)
  : Lemma
      (requires KEX.client_offers_hybrid)
      (ensures
        D.expect (run rng history) test ==
        D.expect (rng history 32) (fun random ->
          D.expect (rng (after_classical_draw history random) 32) (fun own ->
            D.expect (rng (after_classical_draw (after_classical_draw history random) own) 32) (fun auxiliary ->
              D.expect (rng (after_classical_draw (after_classical_draw (after_classical_draw history random) own) auxiliary) 96)
                (fun hybrid -> test (observed (hybrid_samples random own auxiliary hybrid)))))))
  =
  assert (widths == [32;32;32;96])
    by (FStar.Tactics.norm [delta_only [`%widths; `%L.append]; iota; zeta]; FStar.Tactics.smt ());
  assert (run rng history == D.map observed (batch widths rng history)) by (FStar.Tactics.trefl ());
  D.expect_map (batch widths rng history) observed test;
  D.expect_ext (batch widths rng history)
    (fun (draws:samples widths) -> test (observed draws))
    (fun (draws:samples [32;32;32;96]) -> test (observed draws));
  batch_expectation 32 [32;32;96] rng history (fun draws -> test (observed draws));
  let outer (random:option (B.bytes_of_len 32))
    : Lemma (
        D.expect (batch [32;32;96] rng (after_classical_draw history random))
          (fun rest -> test (observed (prepend 32 random [32;32;96] rest))) ==
        D.expect (rng (after_classical_draw history random) 32) (fun own ->
          D.expect (rng (after_classical_draw (after_classical_draw history random) own) 32) (fun auxiliary ->
            D.expect (rng (after_classical_draw (after_classical_draw (after_classical_draw history random) own) auxiliary) 96)
              (fun hybrid -> test (observed (hybrid_samples random own auxiliary hybrid)))))) =
    let after_one (rest:samples [32;32;96]) = test (observed (prepend 32 random [32;32;96] rest)) in
    batch_expectation 32 [32;96] rng (after_classical_draw history random) after_one;
    let inner (own:option (B.bytes_of_len 32))
      : Lemma (
          D.expect (batch [32;96] rng (after_classical_draw (after_classical_draw history random) own))
            (fun rest -> after_one (prepend 32 own [32;96] rest)) ==
          D.expect (rng (after_classical_draw (after_classical_draw history random) own) 32) (fun auxiliary ->
            D.expect (rng (after_classical_draw (after_classical_draw (after_classical_draw history random) own) auxiliary) 96)
              (fun hybrid -> test (observed (hybrid_samples random own auxiliary hybrid))))) =
      batch_expectation 32 [96] rng (after_classical_draw (after_classical_draw history random) own) (fun rest -> after_one (prepend 32 own [32;96] rest));
      let mid (auxiliary:option (B.bytes_of_len 32))
        : Lemma (D.expect (batch [96] rng (L.append (after_classical_draw (after_classical_draw history random) own) [{RT.width=32; RT.value=auxiliary}]))
            (fun rest -> after_one (prepend 32 own [32;96] (prepend 32 auxiliary [96] rest))) ==
          D.expect (rng (after_classical_draw (after_classical_draw (after_classical_draw history random) own) auxiliary) 96)
            (fun hybrid -> test (observed (hybrid_samples random own auxiliary hybrid)))) =
        hybrid_innermost rng (after_classical_draw (after_classical_draw history random) own) random own auxiliary test
          (fun rest -> after_one (prepend 32 own [32;96] (prepend 32 auxiliary [96] rest))) in
      FStar.Classical.forall_intro mid;
      D.expect_ext (rng (after_classical_draw (after_classical_draw history random) own) 32)
        (fun auxiliary -> D.expect (batch [96] rng (L.append (after_classical_draw (after_classical_draw history random) own) [{RT.width=32; RT.value=auxiliary}]))
          (fun rest -> after_one (prepend 32 own [32;96] (prepend 32 auxiliary [96] rest))))
        (fun auxiliary -> D.expect (rng (after_classical_draw (after_classical_draw (after_classical_draw history random) own) auxiliary) 96)
          (fun hybrid -> test (observed (hybrid_samples random own auxiliary hybrid)))) in
    FStar.Classical.forall_intro inner;
    D.expect_ext (rng (after_classical_draw history random) 32)
      (fun own -> D.expect (batch [32;96] rng (L.append (after_classical_draw history random) [{RT.width=32; RT.value=own}]))
        (fun rest -> after_one (prepend 32 own [32;96] rest)))
      (fun own -> D.expect (rng (after_classical_draw (after_classical_draw history random) own) 32) (fun auxiliary ->
        D.expect (rng (after_classical_draw (after_classical_draw (after_classical_draw history random) own) auxiliary) 96)
          (fun hybrid -> test (observed (hybrid_samples random own auxiliary hybrid))))) in
  FStar.Classical.forall_intro outer;
  D.expect_ext (rng history 32)
    (fun random -> D.expect (batch [32;32;96] rng (L.append history [{RT.width=32; RT.value=random}]))
      (fun rest -> test (observed (prepend 32 random [32;32;96] rest))))
    (fun random ->
      D.expect (rng (after_classical_draw history random) 32) (fun own ->
        D.expect (rng (after_classical_draw (after_classical_draw history random) own) 32) (fun auxiliary ->
          D.expect (rng (after_classical_draw (after_classical_draw (after_classical_draw history random) own) auxiliary) 96)
            (fun hybrid -> test (observed (hybrid_samples random own auxiliary hybrid))))))
