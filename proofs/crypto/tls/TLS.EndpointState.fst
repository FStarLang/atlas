module TLS.EndpointState

open TLS.Types
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Source = TLS.CoreSource
module Writes = TLS.CoreWrites
module Log = TLS.Log
module Part = TLS.OncePartitionState
module Unique = TLS.OutputUnique
module Direct = TLS.DirectLogs
module LE = TLS.LogExtension
module SE = TLS.StateExtension
module EP = TLS.EndpointPolicies
module Map = TLS.Mapping
module MC = TLS.MappingCorrespondence
module History = TLS.MappingHistory
module Sep = TLS.MappingSeparation
module H = TLS.Handles
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let invariant (limit:nat) (s:B.state) : prop =
  Part.invariant limit s /\ Unique.invariant s /\ Direct.invariant (EP.endpoint limit) s

let extensions (before after:B.state) : prop = LE.extends before after /\ SE.extends before after

let post (limit:nat) (before:B.state) (q:Core.request) (value:Core.response q) (after:B.state) : prop =
  invariant limit after /\ extensions before after /\ Source.post q value after /\ Writes.born q before after

let laws (limit:nat)
  : Lemma
      ((EP.endpoint limit).mapping PSK == Log.Once /\ Unique.policy (EP.endpoint limit) /\
        (forall n. n <> PSK /\ n <> DH ==> (EP.endpoint limit).mapping n == Log.NoMap))
  = ()

let core (p:C.primitives) (dh:Core.dh) (limit:nat) (q:Core.request) (s:B.state)
  : Lemma
      (requires invariant limit s)
      (ensures D.supported (E.run (Core.implementation dh true limit q) (B.step p (EP.endpoint limit)) s)
        (Hoare.outcome (post limit s q)))
  = laws limit;
    let policy = EP.endpoint limit in
    let d = E.run (Core.implementation dh true limit q) (B.step p policy) s in
    Part.core p policy dh true limit q s;
    Unique.core p policy dh true limit q s;
    Direct.core p policy dh true limit q s;
    let partial = fun (_:Core.response q) next -> Part.invariant limit next /\ Unique.invariant next in
    Hoare.join d (fun _ next -> Part.invariant limit next) (fun _ next -> Unique.invariant next) partial;
    Hoare.join d partial (fun _ next -> Direct.invariant policy next) (fun _ next -> invariant limit next);
    LE.core p policy dh true limit q s;
    SE.core p policy dh true limit q s;
    Hoare.join d (fun _ next -> LE.extends s next)
      (fun _ next -> TLS.StateInvariant.invariant limit next /\ SE.extends s next)
      (fun _ next -> extensions s next);
    let framed = fun (_:Core.response q) next -> invariant limit next /\ extensions s next in
    Hoare.join d (fun _ next -> invariant limit next) (fun _ next -> extensions s next) framed;
    Source.core p policy dh true limit q s;
    let sourced = fun value next -> framed value next /\ Source.post q value next in
    Hoare.join d framed (Source.post q) sourced;
    Writes.core p policy dh true limit q s;
    Hoare.join d sourced (fun _ next -> Writes.born q s next) (post limit s q)

let homomorphic (limit:nat) (m:Map.table) (s:B.state)
  : Lemma
      (requires invariant limit s /\ History.invariant m s)
      (ensures Sep.homomorphic m)
  = laws limit;
    let per_name (n:name) : Lemma (n <> PSK /\ n <> DH ==> Sep.direct m n)
      = if n <> PSK && n <> DH then (
          let per_handle (h:Log.named_handle n) (target:Log.named_handle n) : Lemma
            (m h == Some target ==> MC.translate m h == Some target)
            = if m h = Some target then
                match MC.translate m h with
                | None -> ()
                | Some translated -> Direct.query (s.stores n).log translated target in
          FStar.Classical.forall_intro (fun h -> FStar.Classical.forall_intro (per_handle h))
        ) in
    FStar.Classical.forall_intro per_name

let initial (limit:nat) : Lemma (invariant limit B.initial) =
  Part.initial limit;
  Unique.initial ();
  Direct.initial (EP.endpoint limit)
