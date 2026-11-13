module TLS.MappingDerived

module H = TLS.Handles
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Map = TLS.Mapping
module J = TLS.MappingCorrespondence
module S = TLS.StateInvariant
module P = TLS.Provenance
module U = TLS.MappingUpdate
module DS = TLS.MappingDerivedStore
module EV = TLS.MappingEvaluation
module MS = TLS.MappingSimulation
module D = SSProve.Distribution
module G = SSProve.Game
module E = SSProve.Stopped
module Simulation = SSProve.StoppedSimulation

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let joint (p:C.primitives) (source translated:H.handle) (m:Map.table) (original canonical:B.state)
  : D.dist (E.result (H.handle & B.state) & E.result (H.handle & (Map.table & B.state))) =
  match P.expected p original source with
  | None -> D.Abort
  | Some key -> DS.joint p source translated key m (EV.after p original source) (EV.after p canonical translated)

let call (p:C.primitives) (limit:nat) (source translated:H.handle)
  (m:Map.table) (original canonical:B.state)
  : Lemma
      (requires J.relation m original canonical /\ S.invariant limit original /\ S.invariant limit canonical /\
        P.invariant p canonical /\ P.derived source /\ J.translate m source == Some translated /\ H.level translated <= limit)
      (ensures G.joint_valid (EV.result p Core.real_policy original source)
        (D.bind (EV.result p Map.canonical_policy canonical translated) (MS.remember_result m source))
        (joint p source translated m original canonical) (Simulation.related MS.related))
  = J.expected p m original canonical source;
    match P.expected p original source with
    | None -> ()
    | Some key ->
      P.expected_acceptable p original source key;
      EV.frame p original source;
      EV.frame p canonical translated;
      let left = EV.after p original source in
      let right = EV.after p canonical translated in
      U.frame m original canonical left right;
      S.same_stores limit original left;
      S.same_stores limit canonical right;
      P.same_stores p canonical right;
      P.expected_same_stores p original left source;
      DS.call p limit source translated key m left right
