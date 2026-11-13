module TLS.CryptoHistory

open TLS.Types
open TLS.Secrets
module C = TLS.Crypto
module B = TLS.Components
module Core = TLS.Core
module Log = TLS.Log
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Hoare = SSProve.Hoare
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let correct (p:C.primitives) (history:C.table) : prop =
  forall input value. L.mem (input,value) history ==> value == C.evaluate p input

let separated (guard:C.kind -> bool) (history:C.table) : prop =
  forall left right value_left value_right.
    L.mem (left,value_left) history /\ L.mem (right,value_right) history /\
    guard (C.kind_of left) /\ C.kind_of left == C.kind_of right /\
    C.algorithm_of left == C.algorithm_of right /\ value_left == value_right ==> left == right

let invariant (p:C.primitives) (guard:C.kind -> bool) (s:B.state) : prop =
  correct p s.crypto /\ separated guard s.crypto

let rec collision_member (input old:C.input) (value old_value:secret) (history:C.table)
  : Lemma
      (requires L.mem (old,old_value) history /\ old <> input /\ old_value == value /\
        C.kind_of old == C.kind_of input /\ C.algorithm_of old == C.algorithm_of input)
      (ensures C.collision input value history)
  = match history with
    | [] -> ()
    | entry::rest ->
      if entry = (old,old_value) then ()
      else collision_member input old value old_value rest

let no_collision_equal (input old:C.input) (value old_value:secret) (history:C.table)
  : Lemma
      (requires not (C.collision input value history) /\ L.mem (old,old_value) history /\ old_value == value /\
        C.kind_of old == C.kind_of input /\ C.algorithm_of old == C.algorithm_of input)
      (ensures old == input)
  = if old <> input then collision_member input old value old_value history

let record_correct (p:C.primitives) (input:C.input) (history:C.table)
  : Lemma
      (requires correct p history)
      (ensures correct p (C.record input (C.evaluate p input) history))
  = if not (C.seen input history) then (
      let per_entry (other:C.input) (value:secret) : Lemma
        (L.mem (other,value) ((input,C.evaluate p input)::history) ==> value == C.evaluate p other)
        = () in
      FStar.Classical.forall_intro (fun other -> FStar.Classical.forall_intro (per_entry other))
    )

let record_separated (guard:C.kind -> bool) (input:C.input) (value:secret) (history:C.table)
  : Lemma
      (requires separated guard history /\ (guard (C.kind_of input) ==> not (C.collision input value history)))
      (ensures separated guard (C.record input value history))
  = if not (C.seen input history) then (
      let per_pair (left right:C.input) (value_left value_right:secret) : Lemma
        (L.mem (left,value_left) ((input,value)::history) /\
         L.mem (right,value_right) ((input,value)::history) /\
         guard (C.kind_of left) /\ C.kind_of left == C.kind_of right /\
         C.algorithm_of left == C.algorithm_of right /\ value_left == value_right ==> left == right)
        = if L.mem (left,value_left) ((input,value)::history) &&
             L.mem (right,value_right) ((input,value)::history) &&
             guard (C.kind_of left) && C.kind_of left = C.kind_of right &&
             C.algorithm_of left = C.algorithm_of right && value_left = value_right then (
            if (left,value_left) = (input,value) then (
              if (right,value_right) <> (input,value) then no_collision_equal input right value value_right history
            ) else if (right,value_right) = (input,value) then
              no_collision_equal input left value value_left history
          ) in
      FStar.Classical.forall_intro (fun left ->
        FStar.Classical.forall_intro (fun right ->
          FStar.Classical.forall_intro (fun value_left -> FStar.Classical.forall_intro (per_pair left right value_left))))
    )

let rec seen_witness (input:C.input) (history:C.table)
  : Lemma (C.seen input history <==> (exists value. L.mem (input,value) history))
  = match history with
    | [] -> ()
    | (old,value)::rest ->
      seen_witness input rest;
      if input = old then assert (L.mem (input,value) history)

let recorded_equal (p:C.primitives) (guard:C.kind -> bool) (history:C.table) (left right:C.input)
  : Lemma
      (requires correct p history /\ separated guard history /\ C.seen left history /\ C.seen right history /\
        guard (C.kind_of left) /\ C.kind_of left == C.kind_of right /\
        C.algorithm_of left == C.algorithm_of right /\ C.evaluate p left == C.evaluate p right)
      (ensures left == right)
  = seen_witness left history;
    seen_witness right history

let extends (before after:C.table) : prop =
  forall input value. L.mem (input,value) before ==> L.mem (input,value) after

let record_extends (input:C.input) (value:secret) (history:C.table)
  : Lemma (extends history (C.record input value history))
  = if C.seen input history then () else ()

let record_seen (input:C.input) (value:secret) (history:C.table)
  : Lemma (C.seen input (C.record input value history))
  = if C.seen input history then () else ()

let seen_extension (before after:C.table) (input:C.input)
  : Lemma
      (requires extends before after /\ C.seen input before)
      (ensures C.seen input after)
  = seen_witness input before;
    seen_witness input after

let step (p:C.primitives) (policy:B.policy) (q:B.request) (s:B.state)
  : Lemma
      (requires invariant p policy.reject_collision s)
      (ensures D.supported (B.step p policy q s)
        (Hoare.outcome #(B.response q) (fun _ (next:B.state) -> invariant p policy.reject_collision next /\ extends s.crypto next.crypto)))
  = match q with
    | B.Eval input ->
      if policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then ()
      else (
        record_correct p input s.crypto;
        record_separated policy.reject_collision input (C.evaluate p input) s.crypto;
        record_extends input (C.evaluate p input) s.crypto
      )
    | B.Set n level h honest key ->
      let d = TLS.Store.set (policy.ideal n (TLS.Handles.level h)) (policy.pattern n) (policy.mapping n)
        level h honest key (s.stores n) in
      D.supported_all d (fun x ->
        Hoare.outcome #TLS.Handles.handle
          (fun _ (next:B.state) -> invariant p policy.reject_collision next /\ extends s.crypto next.crypto) (B.lift_store s n x));
      D.supported_map d (B.lift_store s n)
        (Hoare.outcome (fun _ (next:B.state) -> invariant p policy.reject_collision next /\ extends s.crypto next.crypto));
      B.set_step p policy n level h honest key s;
      D.supported_mono (B.step p policy q s)
        (Hoare.outcome #TLS.Handles.handle
          (fun _ (next:B.state) -> invariant p policy.reject_collision next /\ extends s.crypto next.crypto))
        (Hoare.outcome #(B.response q)
          (fun _ (next:B.state) -> invariant p policy.reject_collision next /\ extends s.crypto next.crypto))
    | B.Unique n h honest value ->
      (match Log.unq (policy.pattern n) (policy.mapping n) h honest value (s.stores n).log with
       | Log.Rejected | Log.Won | Log.Logged _ _ -> ())
    | B.Get n h ->
      D.supported_all (TLS.Store.get h (s.stores n)) (fun value ->
        Hoare.outcome #(B.response q)
          (fun _ (next:B.state) -> invariant p policy.reject_collision next /\ extends s.crypto next.crypto) (E.Normal (value,s)));
      D.supported_map (TLS.Store.get h (s.stores n)) (fun value -> E.Normal (value,s))
        (Hoare.outcome (fun _ (next:B.state) -> invariant p policy.reject_collision next /\ extends s.crypto next.crypto))
    | B.QueryLog _ _ | B.ReadExponent _ | B.WriteExponent _ _ -> ()

let run (#a:Type0) (p:C.primitives) (policy:B.policy) (program:O.code B.request B.response a) (s:B.state)
  : Lemma
      (requires invariant p policy.reject_collision s)
      (ensures D.supported (E.run program (B.step p policy) s)
        (Hoare.outcome #a (fun _ next -> invariant p policy.reject_collision next)))
  = let law (q:B.request) (state:B.state{invariant p policy.reject_collision state}) : Lemma
      (D.supported (B.step p policy q state) (Hoare.outcome (fun _ next -> invariant p policy.reject_collision next)))
      = step p policy q state;
        D.supported_mono (B.step p policy q state)
          (Hoare.outcome (fun _ (next:B.state) -> invariant p policy.reject_collision next /\ extends state.crypto next.crypto))
          (Hoare.outcome (fun _ next -> invariant p policy.reject_collision next)) in
    Hoare.invariant program (B.step p policy) (invariant p policy.reject_collision) law s;
    Hoare.sound program (B.step p policy) (fun _ next -> invariant p policy.reject_collision next) s

let initialized (#a:Type0) (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (adversary:O.code Core.request Core.response a)
  : Lemma
      (D.supported (E.run (O.link adversary (Core.implementation dh randomize limit)) (B.step p policy) B.initial)
        (Hoare.outcome #a (fun _ next -> invariant p policy.reject_collision next)))
  = run p policy (O.link adversary (Core.implementation dh randomize limit)) B.initial
