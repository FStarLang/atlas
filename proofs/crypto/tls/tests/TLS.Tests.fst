module TLS.Tests

open FStar.Real
open TLS.Types
module D = SSProve.Distribution
module O = SSProve.Oracle
module H = SSProve.Heap
module K = TLS.KeyPackage
module S = TLS.KeySchedule
module X = TLS.Derivation
module Exposure = TLS.Exposure
module W = SSProve.Word
module Dep = TLS.Dependencies
module Public = TLS.Interface
module Handles = TLS.Handles
module Log = TLS.Log
module Store = TLS.Store
module Core = TLS.Core
module Check = TLS.Check
module Secrets = TLS.Secrets
module Crypto = TLS.Crypto
module CR = TLS.CollisionReduction
module Stop = SSProve.Stopped
module Mapping = TLS.Mapping
module KeyCode = TLS.KeyCode
module LogContext = TLS.LogContext
module Context = SSProve.Context
module Components = TLS.Components
module PG = TLS.PrimitiveGames
module ExpandReduction = TLS.ExpandReduction
module ExtractReduction = TLS.ExtractReduction
module SODHReduction = TLS.SODHReduction
module SODHSimulation = TLS.SODHSimulation
module PreimageReduction = TLS.PreimageReduction
module Pruning = TLS.CryptoPruning

let h : handle = {handle_name=ES; handle_algorithm=SHA384}
let address (_:handle) : nat = 0
let supplied = tag SHA256 HS
let vacant : K.table = fun _ -> None
let occupied : K.table = H.write vacant 0 (Some (supplied,true))

let missing_key_aborts () : Lemma
  (K.get address h vacant == D.Abort) = ()

let overwrite_skips_failing_hook () : Lemma
  (K.set address (fun _ _ _ -> D.Abort) true h false (tag SHA512 AS) occupied ==
   D.Return (h,occupied))
  = K.set_is_write_once address (fun _ _ _ -> D.Abort) true h false (tag SHA512 AS) occupied

let retrieval_retags_algorithm () : Lemma
  (K.get address h occupied == D.Return ((tag SHA384 HS,true),occupied))
  = K.lookup_after_write address h supplied true vacant

let finite_key_space () : Lemma
  (FStar.List.Tot.length K.all_keys == 60 /\ D.mass K.random_key == 1.0R)
  = K.all_keys_cardinality (); K.random_key_normalized ()

let failing_primitives : S.primitives = {
  S.extract=(fun _ _ _ -> S.Failure (S.PrimitiveError 7));
  S.hmac=(fun _ _ _ -> S.Failure (S.PrimitiveError 8));
  S.expand_label=(fun _ _ _ _ _ -> S.Failure (S.PrimitiveError 9))
}

let primitive_error_propagation (key:tagged_key) : Lemma
  (S.xtr failing_primitives key key == S.Failure (S.PrimitiveError 7) /\
   S.xpd failing_primitives key [] [] == S.Failure (S.PrimitiveError 8) /\
   S.xpd failing_primitives key [1] [] == S.Failure (S.PrimitiveError 9))
  = S.extract_spec failing_primitives key key;
    S.expand_spec failing_primitives key [] [];
    S.expand_spec failing_primitives key [1] []

let source_label_edge_cases () : Lemma
  (S.labels T_PSK true == S.Failure S.IncorrectState /\
   S.labels T_EAM false == S.labels T_EEM false /\
   S.labels T_BINDER false == S.Success [])
  = ()

let level_loss_is_explicit () : Lemma
  (concrete_handle (abstract_handle
    {tls_handle_name=T_PSK; tls_algorithm=SHA256; level=7}) ==
    {tls_handle_name=T_PSK; tls_algorithm=SHA256; level=0})
  = ()

let derivation_ops : X.operations nat = {
  X.labels=(fun _ _ -> D.Return #nat 0);
  X.extract_handle=(fun n left _ -> D.Return {left with handle_name=n});
  X.expand_handle=(fun n _ parent _ -> D.Return {parent with handle_name=n});
  X.extract=(fun k _ -> D.Return k);
  X.expand=(fun k _ context ->
    D.Return {k with key_name=(if context = 7 then CAT else SAT)})
}

let trace_step (q:X.request) (trace:list X.request)
  : D.dist (X.response q & list X.request) =
  match q with
  | X.ReadKey _ _ _ -> D.Return ((supplied,true),q::trace)
  | X.WriteKey _ _ h _ _ -> D.Return (h,q::trace)
  | X.Hash args -> D.Return (args+100,q::trace)

let psk_increments_level_without_hashing () : Lemma
  (O.run (X.xpd derivation_ops PSK 2 h true 7) trace_step [] ==
   D.Return ({h with handle_name=PSK},
     [X.WriteKey PSK 3 {h with handle_name=PSK} true (tag SHA256 CAT);
      X.ReadKey RM 2 h]))
  = assert (O.run (X.xpd derivation_ops PSK 2 h true 7) trace_step [] ==
      D.Return ({h with handle_name=PSK},
        [X.WriteKey PSK 3 {h with handle_name=PSK} true (tag SHA256 CAT);
         X.ReadKey RM 2 h])) by (FStar.Tactics.trefl ())

let other_expansions_hash_context () : Lemma
  (O.run (X.xpd derivation_ops CAT 2 h false 7) trace_step [] ==
   D.Return ({h with handle_name=CAT},
     [X.WriteKey CAT 2 {h with handle_name=CAT} true (tag SHA256 SAT);
      X.Hash 7; X.ReadKey AS 2 h]))
  = assert (O.run (X.xpd derivation_ops CAT 2 h false 7) trace_step [] ==
      D.Return ({h with handle_name=CAT},
        [X.WriteKey CAT 2 {h with handle_name=CAT} true (tag SHA256 SAT);
         X.Hash 7; X.ReadKey AS 2 h])) by (FStar.Tactics.trefl ())

let exposed_parent_distinguisher (derive:W.word 8 -> W.word 8) : Lemma
  (D.probability
    (O.observe (Exposure.adversary derive) Exposure.read
      (Exposure.real_state (W.uniform 8) derive)) (fun b -> b) == 1.0R /\
   D.probability
    (O.observe (Exposure.adversary derive) Exposure.read
      (Exposure.ideal_state (W.uniform 8) (W.uniform 8))) (fun b -> b) == 1.0R /. 256.0R)
  = W.uniform_mass 8;
    Exposure.exposed_parent_attack (W.uniform 8) derive;
    assert_norm (W.point_mass 8 == 1.0R /. 256.0R)

let public_parent_substitution_is_rejected () : Lemma
  (Public.implementation derivation_ops false
    (Public.Expand CET 0 {h with handle_name=CET} false 7) == O.Fail)
  = assert (Public.implementation derivation_ops false
      (Public.Expand CET 0 {h with handle_name=CET} false 7) == O.Fail)
      by (FStar.Tactics.trefl ())

let public_output_retrieval () : Lemma
  (O.run
    (Public.implementation derivation_ops false
      (Public.GetOutput 2 {h with handle_name=CAT}))
    trace_step [] ==
   D.Return ((supplied,true),[X.ReadKey CAT 2 {h with handle_name=CAT}]))
  = assert (O.run
      (Public.implementation derivation_ops false
        (Public.GetOutput 2 {h with handle_name=CAT}))
      trace_step [] ==
      D.Return ((supplied,true),[X.ReadKey CAT 2 {h with handle_name=CAT}]))
      by (FStar.Tactics.trefl ())

let resumption_breaks_name_cycle (level:nat) : Lemma
  (Dep.rank RM level < Dep.rank PSK (level+1) /\
   Dep.rank PSK (level+1) < Dep.rank ES (level+1))
  = Dep.parent_rank_decreases PSK (level+1);
    Dep.parent_rank_decreases ES (level+1)

let initial_psk = Handles.ApplicationPSK 0 SHA256
let early_secret = Handles.Extract ES Handles.ZeroSalt initial_psk
let early_salt = Handles.Expand ESALT (S.label_bytes S.Derived) early_secret []
let handshake_secret = Handles.Extract HS early_salt (Handles.dh_handle 2 1)
let handshake_salt = Handles.Expand HSALT (S.label_bytes S.Derived) handshake_secret []
let application_secret = Handles.Extract AS handshake_salt (Handles.ZeroIKM SHA256)
let resumption_master = Handles.Expand RM (S.label_bytes S.ResumptionMaster) application_secret []
let resumed_psk = Handles.Expand PSK (S.label_bytes S.Resumption) resumption_master [9]
let resumed_early_secret = Handles.Extract ES Handles.ZeroSalt resumed_psk

let structured_resumption_preserves_level () : Lemma
  (Handles.valid resumed_early_secret /\
   Handles.level initial_psk == 0 /\
   Handles.level resumed_psk == 1 /\
   Handles.level resumed_early_secret == 1 /\
   Handles.name_of resumed_psk == PSK /\
   Handles.name_of resumed_early_secret == ES)
  = assert_norm (Handles.valid resumed_early_secret /\
      Handles.level initial_psk == 0 /\
      Handles.level resumed_psk == 1 /\
      Handles.level resumed_early_secret == 1 /\
      Handles.name_of resumed_psk == PSK /\
      Handles.name_of resumed_early_secret == ES)

let structured_handles_distinguish_contexts () : Lemma
  (Handles.Expand CET [1] early_secret [10] <>
   Handles.Expand CET [1] early_secret [11])
  = Handles.expansion_identity CET CET [1] [1] early_secret early_secret [10] [11]

let dishonest_collision_is_not_masked_by_honest_entry () : Lemma
  (Log.collision_action #PSK Log.D 0 false [true]
    [{Log.source=Handles.ApplicationPSK 1 SHA256;
      Log.target=Handles.ApplicationPSK 1 SHA256;
      Log.honest=true; Log.value=[true]};
     {Log.source=Handles.ApplicationPSK 0 SHA256;
      Log.target=Handles.ApplicationPSK 0 SHA256;
      Log.honest=false; Log.value=[true]}] == Log.Abort)
  = assert_norm (Log.collision_action #PSK Log.D 0 false [true]
      [{Log.source=Handles.ApplicationPSK 1 SHA256;
        Log.target=Handles.ApplicationPSK 1 SHA256;
        Log.honest=true; Log.value=[true]};
       {Log.source=Handles.ApplicationPSK 0 SHA256;
        Log.target=Handles.ApplicationPSK 0 SHA256;
        Log.honest=false; Log.value=[true]}] == Log.Abort)

let resumption_mapping_is_once_only () : Lemma
  (Log.maps Log.Once 0 false 1 false false /\
   not (Log.maps Log.Once 0 false 1 false true) /\
   not (Log.maps Log.Once 0 true 1 false false))
  = ()

let honest_collision_wins_and_full_collision_aborts () : Lemma
  (Log.collision Log.R 0 true 1 false == Log.Win /\
   Log.collision Log.F 0 true 1 false == Log.Abort /\
   Log.collision Log.R 0 false 1 false == Log.Abort)
  = ()

let invalid_key_width_rejected () : Lemma
  (Store.set #PSK true Log.A Log.NoMap (Some 0) initial_psk true
    {Store.algorithm=Some SHA256; Store.value=[true]} (Store.empty PSK) == D.Abort)
  = assert_norm (Store.set #PSK true Log.A Log.NoMap (Some 0) initial_psk true
      {Store.algorithm=Some SHA256; Store.value=[true]} (Store.empty PSK) == D.Abort)

let paper_labels_fix_legacy_adapter_mismatches () : Lemma
  (Core.label EAM false == Some (S.label_bytes S.Exporter) /\
   Core.label PSK false == Some [114;101;115;117;109;112;116;105;111;110] /\
   Core.label BIND false <> Core.label BIND true)
  = assert_norm
      (Core.label EAM false == Some (S.label_bytes S.Exporter) /\
       Core.label PSK false == Some [114;101;115;117;109;112;116;105;111;110] /\
       Core.label BIND false <> Core.label BIND true)

let checked_resumed_early_secret : h:Handles.handle{h == resumed_early_secret} =
  structured_resumption_preserves_level ();
  resumed_early_secret

let resumed_binder_flag_is_checked (parse:Check.transcript) : Lemma
  (Check.check parse BIND checked_resumed_early_secret false [] == O.Fail)
  = structured_resumption_preserves_level ();
    Check.wrong_resumption_flag parse checked_resumed_early_secret [] false

let repeated_hash_input_is_not_a_collision (p:Crypto.primitives) (a:hash_algorithm) (args:bytes)
  : Lemma
      (CR.primitive p (fun _ -> true) (Crypto.HashInput a args)
        [(Crypto.HashInput a args,p.hash a args)] ==
       D.Return (Stop.Normal (p.hash a args,[(Crypto.HashInput a args,p.hash a args)])))
  = ()

let dummy_dh_is_not_a_hash_tagged_key () : Lemma
  (Handles.algorithm (Handles.NoDH SHA256) == None /\
   Handles.compatible (Some SHA384) (Handles.algorithm (Handles.NoDH SHA256)) /\
   Handles.algorithm
     (Handles.Extract HS
       (Handles.Expand ESALT [] (Handles.Extract ES Handles.ZeroSalt (Handles.NoPSK SHA384)) [])
       (Handles.NoDH SHA256)) == Some SHA384)
  = assert_norm
      (Handles.algorithm (Handles.NoDH SHA256) == None /\
       Handles.compatible (Some SHA384) (Handles.algorithm (Handles.NoDH SHA256)) /\
       Handles.algorithm
         (Handles.Extract HS
           (Handles.Expand ESALT [] (Handles.Extract ES Handles.ZeroSalt (Handles.NoPSK SHA384)) [])
           (Handles.NoDH SHA256)) == Some SHA384)

let mapping_returns_original_not_canonical () : Lemma
  (Mapping.remember Mapping.initial initial_psk resumed_psk ==
     O.Ret (Stop.Normal (initial_psk,Mapping.put Mapping.initial initial_psk resumed_psk)) /\
   (Mapping.put Mapping.initial initial_psk resumed_psk) initial_psk == Some resumed_psk /\
   Handles.level initial_psk <> Handles.level resumed_psk)
  = structured_resumption_preserves_level ();
    Mapping.remember_returns_original Mapping.initial initial_psk resumed_psk;
    Mapping.lookup_put Mapping.initial initial_psk resumed_psk

let collision_log : Log.log DH = {
  Log.entries=[{Log.source=Handles.dh_handle 0 1; Log.target=Handles.dh_handle 0 1;
    Log.honest=true; Log.value=[true]}];
  Log.mapped=[]
}

let shared_log_win_stops_private_key_program (keys:LogContext.keys) : Lemma
  (Stop.run
     (Context.reduce
       (O.bind (KeyCode.commit (Handles.dh_handle 2 3) false [true])
         (fun _ -> O.Fail #(KeyCode.request DH) #KeyCode.response #bool))
       LogContext.implementation keys)
     (LogContext.step Log.R Log.NoMap) collision_log ==
   D.Return Stop.Win)
  = assert (Stop.run
      (Context.reduce
        (O.bind (KeyCode.commit (Handles.dh_handle 2 3) false [true])
          (fun _ -> O.Fail #(KeyCode.request DH) #KeyCode.response #bool))
        LogContext.implementation keys)
      (LogContext.step Log.R Log.NoMap) collision_log ==
      D.Return Stop.Win) by (FStar.Tactics.trefl ())

let checked_resumption_master : h:Handles.handle{h == resumption_master} =
  assert_norm (Handles.valid resumption_master);
  resumption_master

let psk_challenge_checks_destination_level (p:Crypto.primitives) (policy:Components.policy)
  (dh:Core.dh) (state:Components.state) : Lemma
  (ExpandReduction.implementation p policy PSK 0 dh false 0
      (Core.Expand PSK checked_resumption_master false [9]) state == O.Fail /\
   ExpandReduction.implementation p policy PSK 0 dh false 1
      (Core.Expand PSK checked_resumption_master false [9]) state ==
    Context.forward (PG.ExpandChild PSK checked_resumption_master false [9]) state)
  = assert_norm (Handles.level checked_resumption_master == 0)

let checked_application_secret : h:Handles.handle{h == application_secret} =
  assert_norm (Handles.valid application_secret);
  application_secret

let sibling_challenge_forwards_at_same_level (p:Crypto.primitives) (policy:Components.policy)
  (dh:Core.dh) (state:Components.state) : Lemma
  (ExpandReduction.implementation p policy SAT 0 dh false 0
      (Core.Expand CAT checked_application_secret false [9]) state ==
    Context.forward (PG.ExpandChild CAT checked_application_secret false [9]) state)
  = assert_norm (Handles.level checked_application_secret == 0)

let mixed_history (p:Crypto.primitives) : Crypto.table =
  [(Crypto.ExpandInput SHA256 [] [] (Crypto.Raw []),p.hash SHA256 [0]);
   (Crypto.HashInput SHA256 [0],p.hash SHA256 [0])]

let pruned_history_state (p:Crypto.primitives) : Components.state =
  Pruning.project (PG.xp_policy CAT 0 false) {Components.initial with crypto=mixed_history p}

let pruning_keeps_repeated_hash_queries (p:Crypto.primitives) : Lemma
  (Pruning.step p (PG.xp_policy CAT 0 false) (Components.Eval (Crypto.HashInput SHA256 [0]))
     (pruned_history_state p) == D.Return (Stop.Normal (p.hash SHA256 [0],pruned_history_state p)))
  = assert ((pruned_history_state p).crypto == [(Crypto.HashInput SHA256 [0],p.hash SHA256 [0])]);
    assert (not (Crypto.collision (Crypto.HashInput SHA256 [0]) (p.hash SHA256 [0])
      (pruned_history_state p).crypto));
    assert (Crypto.record (Crypto.HashInput SHA256 [0]) (p.hash SHA256 [0])
      (pruned_history_state p).crypto == (pruned_history_state p).crypto)

let pruning_retains_hash_collision_abort (p:Crypto.primitives) : Lemma
  (requires p.hash SHA256 [0] == p.hash SHA256 [1])
  (ensures Pruning.step p (PG.xp_policy CAT 0 false) (Components.Eval (Crypto.HashInput SHA256 [1]))
     (pruned_history_state p) == D.Abort)
  = assert ((pruned_history_state p).crypto == [(Crypto.HashInput SHA256 [0],p.hash SHA256 [0])]);
    assert (Crypto.collision (Crypto.HashInput SHA256 [1]) (p.hash SHA256 [1])
      (pruned_history_state p).crypto)

let checked_resumed_psk : h:Handles.handle{h == resumed_psk} =
  assert_norm (Handles.valid resumed_psk);
  resumed_psk

let extract_challenge_checks_resumption_level (p:Crypto.primitives) (policy:Components.policy)
  (dh:Core.dh) (state:Components.state) : Lemma
  (ExtractReduction.implementation p policy ES 1 dh 0
      (Core.Extract ES Handles.ZeroSalt checked_resumed_psk) state == O.Fail /\
   ExtractReduction.implementation p policy ES 1 dh 1
      (Core.Extract ES Handles.ZeroSalt checked_resumed_psk) state ==
    Context.forward (PG.Extract Handles.ZeroSalt checked_resumed_psk) state)
  = structured_resumption_preserves_level ()

let extract_parent_read_is_blocked (p:Crypto.primitives) (policy:Components.policy)
  (state:Components.state) : Lemma
  (ExtractReduction.backend p policy ES 1 (Components.Get PSK checked_resumed_psk) state == O.Fail /\
   PG.xt_implementation ES 1 (PG.Read PSK 1 checked_resumed_psk) == O.Fail)
  = structured_resumption_preserves_level ();
    ExtractReduction.parent_read_blocked p policy ES 1 checked_resumed_psk state

let extract_public_dh_read_uses_other_slot (p:Crypto.primitives) (policy:Components.policy)
  (state:Components.state) : Lemma
  (ExtractReduction.backend p policy HS 2 (Components.Get DH (Handles.dh_handle 0 1)) state ==
    Context.forward (PG.Read DH 3 (Handles.dh_handle 0 1)) state /\
   PG.xt_implementation HS 2 (PG.Read DH 3 (Handles.dh_handle 0 1)) ==
    O.invoke (Components.Get DH (Handles.dh_handle 0 1)))
  = ()

let dh_trace_parameters : Core.dh = {
  group=(fun _ -> 0);
  origin=(fun _ -> 0);
  trusted=(fun _ _ -> true);
  sample_exponent=(fun _ -> D.Return 7);
  public_share=(fun _ _ -> 3);
  shared=(fun _ _ -> [true])
}

let dh_trace : O.code Core.request Core.response bool =
  O.Call (Core.Generate 0) (fun share ->
    O.Call (Core.Combine share share) (fun handle ->
      O.Ret (handle = Handles.dh_handle share share)))

let sodh_generation_preserves_exponents_for_combination (p:Crypto.primitives)
  (policy:Components.policy) (parse:Check.transcript) : Lemma
  (Stop.observe (SODHReduction.adversary p policy parse dh_trace_parameters 0 dh_trace false)
      (SODHSimulation.remote_step p dh_trace_parameters 0 false)
      (D.Return Components.initial) false == D.Return true)
  = assert (Stop.observe (SODHReduction.adversary p policy parse dh_trace_parameters 0 dh_trace false)
      (SODHSimulation.remote_step p dh_trace_parameters 0 false)
      (D.Return Components.initial) false == D.Return true) by (FStar.Tactics.trefl ())

let sodh_does_not_expose_challenge_exponents (p:Crypto.primitives) (policy:Components.policy)
  (state:Components.state) : Lemma
  (SODHReduction.backend p policy 0 (Components.ReadExponent 3) state == O.Fail /\
   SODHReduction.backend p policy 0 (Components.Get DH (Handles.dh_handle 3 3)) state == O.Fail)
  = ()

let colliding_dh_trace : O.code PG.sodh_request PG.sodh_response bool =
  O.Call (PG.GenerateDH 0) (fun share ->
    O.Call (PG.CombineDH share 4) (fun first ->
      O.Call (PG.CombineDH share 5) (fun second -> O.Ret (first = second))))

let sodh_canonicalizes_dishonest_dh_collisions (p:Crypto.primitives) (bit:bool) : Lemma
  (PG.sodh_observe p dh_trace_parameters 0 bit colliding_dh_trace false == D.Return true)
  = assert (PG.sodh_observe p dh_trace_parameters 0 bit colliding_dh_trace false == D.Return true)
      by (FStar.Tactics.trefl ())

let repeated_dh_registration : O.code PG.xt_request PG.xt_response bool =
  O.Call (PG.RegisterInput DH (Handles.dh_handle 3 4) false {Store.algorithm=None; Store.value=[true]}) (fun first ->
    O.Call (PG.RegisterInput DH (Handles.dh_handle 3 5) false {Store.algorithm=None; Store.value=[true]}) (fun second ->
      O.Call (PG.RegisterInput DH (Handles.dh_handle 3 5) false {Store.algorithm=None; Store.value=[false]}) (fun repeated ->
        O.Call (PG.Read DH 1 first) (fun (stored,honest) ->
          O.Ret (first = second && repeated = first && stored.value = [true] && not honest)))))

let xtr_reuses_canonical_dh_after_registration (p:Crypto.primitives) (bit:bool) : Lemma
  (PG.xt_observe p HS 0 bit repeated_dh_registration false == D.Return true)
  = if bit then
      assert (PG.xt_observe p HS 0 true repeated_dh_registration false == D.Return true)
        by (FStar.Tactics.trefl ())
    else
      assert (PG.xt_observe p HS 0 false repeated_dh_registration false == D.Return true)
        by (FStar.Tactics.trefl ())

let resumed_early_traffic : Handles.output_handle =
  Handles.Expand CET [1] checked_resumed_early_secret []

let populated_traffic_store (key:Store.stored) : Components.state =
  Components.replace Components.initial CET {Store.keys=(fun _ -> Some key); Store.log=Log.empty CET}

let preimage_out_of_range_reads_stay_private (p:Crypto.primitives) (policy:Components.policy)
  (key:Store.stored) : Lemma
  (PreimageReduction.backend p policy PG.Outputs 0 (Components.Get CET resumed_early_traffic)
      (populated_traffic_store key) ==
    O.Ret (Stop.Normal (({Store.algorithm=Handles.algorithm resumed_early_traffic; Store.value=key.value},key.honest),
      populated_traffic_store key)) /\
   PG.pi_implementation PG.Outputs 0 (PG.ReadChild resumed_early_traffic) == O.Fail)
  = assert_norm (Handles.level resumed_early_traffic == 1);
    assert (PreimageReduction.backend p policy PG.Outputs 0 (Components.Get CET resumed_early_traffic)
      (populated_traffic_store key) ==
      O.Ret (Stop.Normal (({Store.algorithm=Handles.algorithm resumed_early_traffic; Store.value=key.value},key.honest),
        populated_traffic_store key))) by (FStar.Tactics.trefl ())
