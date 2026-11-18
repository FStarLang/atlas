module Atlas.KeySchedule.ServerHelloSampling

module B = TLS13.Bytes
module HT = TLS13.Impl.Server.HandshakeTrace
module Prefix = Atlas.KeySchedule.ServerHelloPrefix
module Q = TLS13.Impl.ConnectionState.Queries
module RT = TLS13.Crypto.RandomTrace
module Random = Atlas.KeySchedule.RandomTrace
module CL = TLS13.ConnectionLog
module GSH = TLS13.Wire.Generated.ServerHello_body
module D = SSProve.Distribution
module Entropy = Atlas.KeySchedule.Entropy

open FStar.Real

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let decide (ready:bool) (sample:option (B.bytes_of_len 128)) : option HT.refresh_stop =
  match sample with
  | None -> Some HT.RefreshRandomFailed
  | Some material ->
    if not ready then Some HT.RefreshSelectionNotReady
    else if CL.raw_slice material 0 32 = GSH.serverHello_body_cst
    then Some HT.RefreshSentinelCollision
    else None

type outcome = {
  draw: (event:RT.event{event.width == 128});
  decision: (result:option HT.refresh_stop{exists ready. result == decide ready draw.value})
}

let observed (ready:bool) (sample:option (B.bytes_of_len 128)) : outcome =
  {decision=decide ready sample; draw={RT.width=128; RT.value=sample}}

let run (rng:Random.source) (history:RT.trace) (ready:bool) : D.dist outcome =
  D.map (observed ready) (rng history 128)

let successful_material (hello:outcome{None? hello.decision})
  : material:B.bytes_of_len 128{
      hello.draw.value == Some material /\
      CL.raw_slice material 0 32 <> GSH.serverHello_body_cst}
  = Some?.v hello.draw.value

val actual (identity secret:B.bytes)
  (first:HT.step{HT.valid identity secret first /\
    (HT.Flight? first.action \/ HT.StoppedRefresh? first.action)})
  (ready:bool{ready <==> Q.server_parameters_ready first.before})
  : GTot (result:outcome{
      HT.step_draws first.action == [result.draw] /\
      result.decision == Prefix.refresh_outcome first.action /\
      result.draw.width == 128 /\
      result == observed ready result.draw.value})

val run_refines (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace) (ready:bool)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.equivalent (run rng history ready)
        (run (Random.ideal_source policy) history ready))

val run_normalized (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace) (ready:bool)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures D.mass (run rng history ready) == 1.0R)

val partitioned_expectation (rng:Random.source) (policy:Random.failure_policy)
  (history:RT.trace) (ready:bool) (test:outcome -> Tot real)
  : Lemma
      (requires Random.per_call rng policy)
      (ensures
        (let failure = D.weight_value (policy (RT.public_history history) 128) in
         D.expect (run rng history ready) test ==
           failure *. test (observed ready None) +.
           (1.0R -. failure) *.
             D.expect (Entropy.sample 32) (fun random ->
               D.expect (Entropy.sample 32) (fun seed ->
                 D.expect (Entropy.sample 64) (fun tail ->
                   test (observed ready (Some (B.append random (B.append seed tail)))))))))
