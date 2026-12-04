module Atlas.KeySchedule.ActiveUsableParameters

// `ActivePairNativeSecurity.usable` lists two non-negativity conditions next
// to the HMAC PRF premises. They are not assumptions: every advantage bound
// in this development is a two-sided gap, so any instance of the premises
// already forces its bound to be non-negative. What remains of `usable` is
// the parameter choice `reader actions <= turns` and the HMAC PRF premises.

open FStar.Real
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module N = Atlas.KeySchedule.ActiveHandshake
module Fuel = Atlas.KeySchedule.ActivePairRoundFuel
module Label = Atlas.KeySchedule.ActiveTrafficPRF
module Mac = Atlas.KeySchedule.ActiveFinished
module Core = Atlas.KeySchedule.ActivePairControllerFinished
module DR = TLS.DPatternReduction
module RH = TLS.RealHybrid
module ER = TLS.EndpointReduction
module DH = Atlas.KeySchedule.DH
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module W = SSProve.Word

let label (h:Label.hash) (n:nat) (eps:real) : Lemma (requires Label.prf h n eps) (ensures 0.0R <=. eps) =
  let p : Label.code = O.Ret true in assert (Q.bounded p n)

let tag (f:Mac.mac) (n:nat) (eps:real) : Lemma (requires Mac.prf f n eps) (ensures 0.0R <=. eps) =
  let p : Mac.code bool = O.Ret true in assert (Q.bounded p n)

let rec point (n:nat) : Lemma (0.0R <=. W.point_mass n) =
  if n = 0 then () else point (n-1)

let core (turns:nat) (prf:Label.hash) (mac:Mac.mac) (l t:real) :
  Lemma (requires Label.prf prf 3 l /\ Mac.prf mac (turns+1) t) (ensures 0.0R <=. Core.cost turns l t) =
  label prf 3 l; tag mac (turns+1) t; point 256;
  let s = t +. Mac.point in assert (0.0R <=. s);
  assert (0.0R <=. of_int turns);
  assert (0.0R <=. of_int turns *. s)

// The DR, RH and ER premises of one reduction program bound the remaining
// summands of `Sec.cost`.
let crypto (q:Sec.parameters) (prog:Atlas.KeySchedule.Adaptive.code) :
  Lemma (requires Sec.crypto q prog)
    (ensures 0.0R <=. DR.cost q.pre +. RH.chain_cost q.m.limit q.entry q.sodh q.xtr q.xpd q.hash_cost /\
      0.0R <=. q.endpoint_hash +. (q.early +. q.outputs)) =
  let dh = DH.completion q.m.f in
  let c = RH.context q.m.pr q.m.parse dh 0 q.m.limit prog false false in
  assert (forall (i:DR.stage). 0.0R <=. q.pre i);
  assert (0.0R <=. q.pre 0 /\ 0.0R <=. q.pre 1 /\ 0.0R <=. q.pre 2 /\ 0.0R <=. q.pre 3 /\ 0.0R <=. q.pre 4);
  RH.chain c q.entry q.sodh q.xtr q.xpd q.hash_cost;
  assert (ER.assumptions c q.endpoint_hash q.early q.outputs)

// `usable` follows from the turn budget, the HMAC PRF premises and the
// cryptographic premises of any single reduction program.
let intro (q:Sec.parameters) (b:N.limits) (prog:Atlas.KeySchedule.Adaptive.code) :
  Lemma (requires Fuel.reader b.N.actions <= q.turns /\ Label.prf q.prf 3 q.label /\
      Mac.prf q.mac (q.turns+1) q.tag /\ Sec.crypto q prog)
    (ensures Sec.usable q b) =
  core q.turns q.prf q.mac q.label q.tag; crypto q prog
