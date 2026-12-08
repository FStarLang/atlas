module Atlas.KeySchedule.HandshakeProgramLawOffer

(* [HandshakeProgramLaw.equivalent] for both builds. *)

open FStar.Real

module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module Program = Atlas.KeySchedule.EntropyProgram
module Canonical = Atlas.KeySchedule.HandshakeProgram
module Generic = Atlas.KeySchedule.HandshakeProgramOffer
module Law = Atlas.KeySchedule.HandshakeProgramLaw
module Handshake = Atlas.KeySchedule.HandshakeSampling
module Startup = Atlas.KeySchedule.ClientStartupSampling
module Offer = Atlas.KeySchedule.ClientStartupOffer
module D = SSProve.Distribution
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let expectation (rng:Random.source) (history:RT.trace)
  (control:Handshake.controller) (test:Handshake.outcome -> Tot real)
  : Lemma (
      D.expect (Program.run (Generic.run control) rng history) test ==
      D.expect (Handshake.run rng history control) test)
  =
  if control.start then (
    Offer.program_expectation (Canonical.after_client control) rng history test;
    FStar.Classical.forall_intro (fun start -> Law.after_client rng history control start test);
    D.expect_ext (Startup.run rng history)
      (Offer.continued (Canonical.after_client control) rng history test)
      (fun start -> D.expect (Handshake.after_client rng history control start) test);
    D.expect_bind (Startup.run rng history) (Handshake.after_client rng history control) test
  )

let equivalent (rng:Random.source) (history:RT.trace) (control:Handshake.controller)
  : Lemma (D.equivalent (Program.run (Generic.run control) rng history) (Handshake.run rng history control))
  = FStar.Classical.forall_intro (expectation rng history control)
