module Atlas.KeySchedule.ClientReceiveJournal

module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module HT = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module BS = Common.BufferedStream
module Workflow = TLS13.Impl.Client.HandshakeTrace.Workflow
module E = Atlas.KeySchedule.Encoding
module Run = Atlas.KeySchedule.ClientReceiveController
module Round = Atlas.KeySchedule.ClientReceiveRound
module Frame = Atlas.KeySchedule.ClientReceiveFrame
module Flight = Atlas.KeySchedule.ClientFinished
module BufferedFlight = Atlas.KeySchedule.ClientFlight
module Local = Atlas.KeySchedule.ClientAuthenticationLocal
module Head = Atlas.KeySchedule.ClientReceiveWorkflow

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec scope_networks input_limit transcript_limit key_limit signature_input_limit signature_limit steps =
  match steps with
  | [] -> ()
  | first::rest ->
    if Flight.receiving_control first.HT.before then (
      scope_networks input_limit transcript_limit key_limit signature_input_limit signature_limit rest;
      match first.action with
      | HT.Network _ _ _ _ execution ->
        (match execution.completed_drive_outcome with
         | BS.DriveYield _ _ _ _ | BS.DriveReject _ _ _ | BS.DriveExhausted -> ()
         | _ -> false_elim ())
      | _ -> ()
    )

private let peel (alg:C.aead_alg) (traffic:C.secret) (first:HT.step) (rest:list HT.step)
  (after middle:CS.connection_state) (final_history:RT.trace)
  : Lemma
      (requires Frame.frame alg traffic first.before /\ Flight.receiving_control first.before /\
        BufferedFlight.whole_network first /\
        HT.follows first.before after first.history final_history (first::rest) /\
        Flight.receiving_prefix_receipt first.before after first.history final_history (first::rest) middle)
      (ensures Frame.frame alg traffic first.after /\
        first.after.cs_model.model_config == first.before.cs_model.model_config /\
        first.final_history == first.history /\
        Flight.receiving_prefix_receipt first.after after first.final_history final_history rest middle)
  =
  assert (Flight.receiving_step first);
  Flight.receiving_step_frame first;
  Frame.step alg traffic first

private let local_count (first:HT.step)
  : Lemma (requires HT.Local? first.action) (ensures reads [first] == 0)
  = match first.action with | HT.Local _ _ _ -> () | _ -> false_elim ()

private let silent_cursor (before after:Run.state) (steps:list HT.step)
  : Lemma
      (requires after.read_index == before.read_index /\ reads steps == 0)
      (ensures after.read_index == before.read_index + reads steps)
  = ()

private let advancing_cursor (before next after:Run.state) (prefix suffix:list HT.step) (count:nat)
  : Lemma
      (requires next.read_index == before.read_index + count /\
        after.read_index == next.read_index + reads suffix /\
        reads prefix == count + reads suffix)
      (ensures after.read_index == before.read_index + reads prefix)
  = ()

private let pair_counts (first second:HT.step) (tail:list HT.step)
  : Lemma
      (requires HT.Local? first.action /\ Flight.receiving_control first.before /\
        Flight.receiving_control second.before)
      (ensures (
        let count = match second.action with
          | HT.Network _ _ _ _ execution -> FStar.List.Tot.length (Ghost.reveal execution.completed_drive_read_chunks)
          | _ -> 0 in
        reads (fst (Flight.receiving_split (first::second::tail))) ==
          count + reads (fst (Flight.receiving_split tail)) /\
        rounds (fst (Flight.receiving_split (first::second::tail))) ==
          1 + rounds (fst (Flight.receiving_split tail))))
  =
  let front, remaining = Flight.receiving_split tail in
  assert (Flight.receiving_split (first::second::tail) == (first::second::front,remaining));
  assert (reads (first::second::front) ==
    (match second.action with
     | HT.Network _ _ _ _ execution -> FStar.List.Tot.length (Ghost.reveal execution.completed_drive_read_chunks)
     | _ -> 0) + reads front)
    by (FStar.Tactics.norm [delta_only [`%reads]; iota; zeta]; FStar.Tactics.smt ())

let rec actual fuel input_limit transcript_limit alg hostname anchors time capacity certificate
  key_limit signature_input_limit signature_limit signature more read decoders finished build traffic
  before st0 after middle history final_history steps last =
  E.bytes_roundtrip before.Run.received;
  if not (Flight.receiving_control st0) then (
    Flight.receiving_prefix_stops st0 after middle history final_history steps
  ) else if fuel = 0 then (
    assert (steps == []);
    assert (Flight.receiving_split steps == ([],[]));
    assert (rounds (fst (Flight.receiving_split steps)) == 0);
    assert (not (Run.flight_received before))
  ) else (
    Frame.projection alg traffic st0;
    assert (not (Run.flight_received before));
    match steps with
    | [] -> false_elim ()
    | first::rest ->
      Head.head fuel after first rest final_history last;
      let result = Run.round fuel hostname certificate signature more read decoders finished build
        (E.encode traffic) before in
      Run.round_consistent fuel hostname certificate signature more read decoders finished build
        (E.encode traffic) before;
      match first.HT.action with
      | HT.Local action _ _ ->
        peel alg traffic first rest after middle final_history;
        if action.ready_local_action.next_local_ready then (
          Round.local fuel hostname anchors time capacity certificate
            key_limit signature_input_limit signature_limit signature more read decoders finished build
            (E.encode traffic) before first;
          assert (Flight.receiving_control first.after);
          if HT.continuing first.action then (
            Run.round_progress fuel hostname certificate signature more read decoders finished build
              (E.encode traffic) before;
            Run.round_continued fuel hostname certificate signature more read decoders finished build
              (E.encode traffic) before;
            match rest with
            | [] -> false_elim ()
            | drained::tail ->
              Round.drained result.next drained;
              peel alg traffic drained tail after middle final_history;
              pair_counts first drained tail;
              actual (fuel-1) input_limit transcript_limit alg hostname anchors time capacity certificate
                key_limit signature_input_limit signature_limit signature more read decoders finished build traffic
                result.next drained.after after middle drained.final_history final_history tail last
          ) else (
            Run.round_stopped fuel hostname certificate signature more read decoders finished build
              (E.encode traffic) before;
            assert (rest == []);
            assert (Flight.receiving_split steps == ([first],[]));
            local_count first;
            assert (reads (fst (Flight.receiving_split steps)) == 0);
            assert ((Run.run fuel hostname certificate signature more read decoders finished build
              (E.encode traffic) before).final_state.read_index == before.read_index);
            silent_cursor before
              (Run.run fuel hostname certificate signature more read decoders finished build
                (E.encode traffic) before).final_state (fst (Flight.receiving_split steps))
          )

        ) else (
          Local.idle hostname certificate signature first;
          match rest with
          | [] -> false_elim ()
          | network::tail ->
            pair_counts first network tail;
            match network.HT.action with
            | HT.Network old_network network_out old_app app execution ->
              Round.network fuel input_limit transcript_limit alg before.public.sequence hostname certificate signature
                more read decoders finished build traffic before network.before network.after
                old_network network_out old_app app execution;
              assert (reads (fst (Flight.receiving_split steps)) ==
                FStar.List.Tot.length (Ghost.reveal execution.completed_drive_read_chunks) +
                  reads (fst (Flight.receiving_split tail)));
              peel alg traffic network tail after middle final_history;
              E.bytes_inverse (BS.received_after (E.to_bytes before.received)
                (Ghost.reveal execution.completed_drive_read_chunks));
              match execution.completed_drive_outcome with
              | BS.DriveYield _ _ _ _ ->
                Run.round_progress fuel hostname certificate signature more read decoders finished build
                  (E.encode traffic) before;
                Run.round_continued fuel hostname certificate signature more read decoders finished build
                  (E.encode traffic) before;
                actual (fuel-1) input_limit transcript_limit alg hostname anchors time capacity certificate
                  key_limit signature_input_limit signature_limit signature more read decoders finished build traffic
                  result.next network.after after middle network.final_history final_history tail last;
                advancing_cursor before result.next
                  (Run.run fuel hostname certificate signature more read decoders finished build
                    (E.encode traffic) before).final_state
                  (fst (Flight.receiving_split steps)) (fst (Flight.receiving_split tail))
                  (FStar.List.Tot.length (Ghost.reveal execution.completed_drive_read_chunks))
              | BS.DriveReject _ _ _ ->
                Run.round_stopped fuel hostname certificate signature more read decoders finished build
                  (E.encode traffic) before;
                assert (tail == []);
                assert (middle == network.after);
                assert (Flight.receiving_split [network] == ([network],[]));
                assert (Flight.receiving_split steps == ([first;network],[]));
                assert (HT.received (E.to_bytes before.received) [first;network] ==
                  BS.received_after (E.to_bytes before.received)
                    (Ghost.reveal execution.completed_drive_read_chunks))
                  by (FStar.Tactics.norm [delta_only [`%HT.received; `%HT.step_received]; iota; zeta];
                      FStar.Tactics.smt ())
              | BS.DriveExhausted ->
                Run.round_stopped fuel hostname certificate signature more read decoders finished build
                  (E.encode traffic) before;
                assert (tail == []);
                assert (middle == network.after);
                assert (network.after == network.before);
                assert (Flight.receiving_split [network] == ([network],[]));
                assert (Flight.receiving_split steps == ([first;network],[]));
                assert (HT.received (E.to_bytes before.received) [first;network] ==
                  BS.received_after (E.to_bytes before.received)
                    (Ghost.reveal execution.completed_drive_read_chunks))
                  by (FStar.Tactics.norm [delta_only [`%HT.received; `%HT.step_received]; iota; zeta];
                      FStar.Tactics.smt ())
              | _ -> false_elim ()
            | _ -> false_elim ()
        )
      | _ -> false_elim ()
  )

private let rec rounds_length (steps:list HT.step) (count:nat)
  : Lemma
      (requires FStar.List.Tot.length steps == 2*count)
      (ensures rounds steps == count)
      (decreases steps)
  =
  match steps with
  | [] -> ()
  | [_] -> false_elim ()
  | first::second::rest ->
    assert (FStar.List.Tot.length (first::second::rest) == 1 + (1 + FStar.List.Tot.length rest))
      by (FStar.Tactics.trefl ());
    rounds_length rest (count-1)

let finished_tail fuel alg traffic before after middle history final_history steps last =
  Flight.receiving_finished_fuel before after middle history final_history steps fuel last;
  let count = FStar.IndefiniteDescription.indefinite_description_ghost nat
    (Flight.receiving_fuel_receipt fuel after steps last) in
  rounds_length (fst (Flight.receiving_split steps)) count
