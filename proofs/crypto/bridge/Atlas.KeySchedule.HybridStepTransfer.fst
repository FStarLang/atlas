module Atlas.KeySchedule.HybridStepTransfer

(* Transfer between the multi-group step at [pq] and the classical step.

   [DH.record f k pq] differs from [DH.completion f = DH.record f f.kem false]
   only in [trusted], and only on X25519 pairs (group 29):
   [trusted_classical_pair] / [trusted_kem_pair].

   What transfers ([step_classical]): at [pq = false] the multi-group step
   IS the classical step [ActiveFocusedDH.step], definitionally.  Hence
   every classical lemma stated for [ActiveFocusedDH.step] (real mode: the
   step is [Plan.checked_handler], i.e. [Core.implementation dh false 0]
   under [Core.real_policy]) applies verbatim to runs of the multi-group step
   at [pq = false], in particular to X25519 flights in the hybrid-client game
   [ActivePairHybridKeyGame] instantiated at [pq = false].

   What does NOT transfer: at [pq = true] a Combine of two X25519 shares
   stores its DH key with honest bit [Some? other && false = false]
   ([TLS.Core.combine]), and the honest bit propagates to every derived key
   and is returned to the program by [GetOutput] (Core response
   [K.tagged & bool]).  The classical leaves hand the program answers with
   honest = true ([ActivePairHandshakeKeys.answers]), and the controller's
   finished step requires it ([ActivePairControllerFinished]).  So runs of
   X25519 flights under [pq = true] are NOT identical to their classical
   runs, even in real mode; the difference is visible exactly through the
   honest bit of keys derived from an X25519 Combine.  Consequently:
   - the hybrid-client game at [pq = false] ([DH.completion f]: X25519 and
     KEM pairs trusted) covers every negotiated session, reusing the
     classical X25519 leaves unchanged;
   - at [pq = true] ([DH.pq_completion f]: KEM pairs only) the guarantee is
     for hybrid-negotiated sessions; X25519-selected sessions are untrusted
     there by design. *)

module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module K = Atlas.KeySchedule.HybridKEX
module Start = Atlas.KeySchedule.HybridStartShare
module HA = Atlas.KeySchedule.ActiveFocusedHybridDH
module FA = Atlas.KeySchedule.ActiveFocusedDH
module Core = TLS.Core
module P = TLS.Crypto

let step_classical (p:P.primitives) (f:X.functions) (parse:TLS.Check.transcript) :
  Lemma (HA.step p f false parse == FA.step p f parse) = ()

let record_classical (f:X.functions) : Lemma (Start.record f false == DH.completion f) = ()

(* The two records agree on every field except [trusted]. *)
let same_fields (f:X.functions) (k:K.functions) (pq:bool) :
  Lemma (let a = DH.record f k pq in let b = DH.record f k false in
    a.Core.group == b.Core.group /\ a.Core.origin == b.Core.origin /\
    a.Core.sample_exponent == b.Core.sample_exponent /\ a.Core.public_share == b.Core.public_share /\
    a.Core.shared == b.Core.shared) = ()

(* ... and on [trusted] off X25519 pairs. *)
let trusted_kem_pair (f:X.functions) (k:K.functions) (pq:bool) (x y:nat) :
  Lemma (requires DH.group f x <> DH.group_id)
    (ensures (DH.record f k pq).Core.trusted x y == (DH.record f k false).Core.trusted x y) = ()

(* On X25519 pairs [pq] flips the trust bit. *)
let trusted_classical_pair (f:X.functions) (k:K.functions) (pq:bool) (x y:nat) :
  Lemma (requires DH.group f x == DH.group_id)
    (ensures (DH.record f k pq).Core.trusted x y == not pq) = ()
