module TLS.OutputSimulatorState

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module Dep = TLS.Dependencies
module Map = TLS.Mapping
module Ideal = TLS.OutputFunctionality
module Simulator = TLS.OutputSimulator
module Store = TLS.OutputStoreRenaming
module F = SSProve.Function

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let hide (s:B.state) : B.state =
  {s with stores=(fun n -> if Dep.is_output n then K.empty n else s.stores n)}

let backend (m:Map.table) (canonical:B.state) (simulated:B.state & Ideal.state) : prop =
  fst simulated == hide canonical /\
  (forall (n:Dep.output_name). Store.related m ((snd simulated) n) (canonical.stores n))

let relation (canonical:Map.table & B.state) (simulated:Simulator.state & Ideal.state) : prop =
  fst (fst simulated) == fst canonical /\
  backend (fst canonical) (snd canonical) (snd (fst simulated),snd simulated)

let congruent (before after:Map.table) (canonical:B.state) (simulated:B.state & Ideal.state)
  : Lemma
      (requires backend before canonical simulated /\ (forall (h:H.output_handle). before h == after h))
      (ensures backend after canonical simulated)
  = FStar.Classical.forall_intro (fun (n:Dep.output_name) ->
      Store.congruent before after ((snd simulated) n) (canonical.stores n))

let extend (m:Map.table) (canonical:B.state) (simulated:B.state & Ideal.state) (h:H.handle)
  (target:H.handle{H.name_of target == H.name_of h})
  : Lemma
      (requires backend m canonical simulated /\ (m h == None \/ m h == Some target) /\
        (Dep.is_output (H.name_of h) /\ m h == None ==> (canonical.stores (H.name_of h)).keys target == None))
      (ensures backend (Map.put m h target) canonical simulated)
  = let per_name (n:Dep.output_name) : Lemma
      (Store.related (Map.put m h target) ((snd simulated) n) (canonical.stores n))
      = Store.extend m ((snd simulated) n) (canonical.stores n) h target in
    FStar.Classical.forall_intro per_name

let lookup (s:B.state) (n:name)
  : Lemma ((hide s).stores n == (if Dep.is_output n then K.empty n else s.stores n))
  = ()

let eta (s:B.state)
  : Lemma ((hide s).stores == (fun n -> (hide s).stores n))
  = assert ((hide s).stores == (fun n -> (hide s).stores n)) by (FStar.Tactics.trefl ())

let replace (s:B.state) (n:name) (next:K.state n)
  : Lemma
      (hide (B.replace s n next) ==
        (if Dep.is_output n then hide s else B.replace (hide s) n next))
  = let target = if Dep.is_output n then hide s else B.replace (hide s) n next in
    let per_name (other:name) : Lemma ((hide (B.replace s n next)).stores other == target.B.stores other)
      = if other <> n then B.replace_frame s n other next H.ZeroSalt in
    FStar.Classical.forall_intro per_name;
    eta (B.replace s n next);
    if Dep.is_output n then (
      eta s;
      F.abstract_ext (hide (B.replace s n next)).stores (hide s).stores
    ) else (
      B.replace_eta (hide s) n next;
      F.abstract_ext (hide (B.replace s n next)).stores (B.replace (hide s) n next).stores
    )

let initial_store (n:Dep.output_name)
  : Lemma (B.initial.stores n == K.empty n)
  = match n with
    | CET | EEM | BINDER | CHT | SHT | CAT | SAT | EAM -> ()
    | _ -> ()

let initial_hide () : Lemma (hide B.initial == B.initial) =
  let per_name (n:name) : Lemma ((hide B.initial).stores n == B.initial.stores n)
    = if Dep.is_output n then initial_store n in
  FStar.Classical.forall_intro per_name;
  eta B.initial;
  assert (B.initial.stores == (fun n -> B.initial.stores n)) by (FStar.Tactics.trefl ());
  F.abstract_ext (hide B.initial).stores B.initial.stores

let initial () : Lemma (relation (Map.initial,B.initial) (Simulator.initial,Ideal.initial)) =
  initial_hide ();
  let per_name (n:Dep.output_name) : Lemma (Store.related Map.initial (Ideal.initial n) (B.initial.stores n))
    = initial_store n;
      let per_key (h:TLS.Log.named_handle n) : Lemma
        (match Map.initial h with
         | None -> (Ideal.initial n).keys h == None
         | Some target -> (Ideal.initial n).keys h == (B.initial.stores n).keys target)
        = match Map.initial h with | None | Some _ -> () in
      FStar.Classical.forall_intro per_key in
  FStar.Classical.forall_intro per_name
