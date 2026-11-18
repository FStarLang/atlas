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
