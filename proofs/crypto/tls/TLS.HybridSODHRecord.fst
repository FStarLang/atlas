module TLS.HybridSODHRecord

(* A generic KEM-based Core DH record ("hybrid" KEM + classical component),
   mirroring the shape of Atlas.KeySchedule.MultiDH but without any byte-level
   dependency.

   Shares and exponents are nat encodings, interpreted through an abstract
   [codec]:
   - an initiator share  x = init_share ek cpub          (role Init)
   - a responder share   y = resp_share x ct cpub        (role Resp)
   - any other share                                      (role Other)
   - an initiator exponent  init_seed kseed cseed        (kind InitSeed)
   - a responder exponent   resp_seed coins cseed        (kind RespSeed)
   - any other exponent                                   (kind OtherSeed)

   Groups: an initiator is generated in group [init_group]; it lives in group
   [base + x]; a responder for x is generated in group [base + x] and lives
   there too, so Core's Combine check binds a ciphertext to its initiator.
   Other shares use the passthrough record [other] in groups below [base].

   The honest value of a pair (x,y) is  K ++ X  where K is the KEM key and X
   the classical shared value (see [combine_secret]); the initiator computes K
   by decapsulation, the responder by encapsulation.

   [mixed] gives the value for every other (exponent, peer) combination of a
   KEM exponent; it may only depend on the classical seed, never on KEM
   secrets (this rules out MultiDH's current fall-through to DH.shared on a
   64/96-byte seed, which mixes KEM coins into an adversarially observable
   value).

   [trusted] holds exactly for an initiator paired with a responder that
   answers it. *)

open FStar.Real
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module H = TLS.Handles
module B = TLS.Components
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type role = | Init | Resp | Other
type seed_kind = | InitSeed | RespSeed | OtherSeed

noeq type codec = {
  init_group:nat;
  base:nat;
  role:nat -> role;
  init_share:nat -> nat -> nat;        (* ek -> cpub -> x *)
  init_ek:nat -> nat;
  init_cpub:nat -> nat;
  resp_share:nat -> nat -> nat -> nat; (* x -> ct -> cpub -> y *)
  resp_init:nat -> nat;
  resp_ct:nat -> nat;
  resp_cpub:nat -> nat;
  kind:nat -> seed_kind;
  init_seed:nat -> nat -> nat;         (* kseed -> cseed -> e *)
  init_kseed:nat -> nat;
  init_cseed:nat -> nat;
  resp_seed:nat -> nat -> nat;         (* coins -> cseed -> e *)
  resp_coins:nat -> nat;
  resp_cseed:nat -> nat
}

(* Roundtrip and separation laws of the codec. *)
let codec_laws (c:codec) : prop =
  c.init_group < c.base /\
  c.role 0 == Other /\
  (forall ek cpub. {:pattern (c.init_share ek cpub)}
    c.role (c.init_share ek cpub) == Init /\
    c.init_ek (c.init_share ek cpub) == ek /\ c.init_cpub (c.init_share ek cpub) == cpub) /\
  (forall x ct cpub. {:pattern (c.resp_share x ct cpub)}
    c.role (c.resp_share x ct cpub) == Resp /\ c.resp_init (c.resp_share x ct cpub) == x /\
    c.resp_ct (c.resp_share x ct cpub) == ct /\ c.resp_cpub (c.resp_share x ct cpub) == cpub) /\
  (forall y. {:pattern (c.role y)} c.role y == Resp ==>
    y == c.resp_share (c.resp_init y) (c.resp_ct y) (c.resp_cpub y)) /\
  (forall x. {:pattern (c.role x)} c.role x == Init ==>
    x == c.init_share (c.init_ek x) (c.init_cpub x)) /\
  (forall k s. {:pattern (c.init_seed k s)}
    c.kind (c.init_seed k s) == InitSeed /\
    c.init_kseed (c.init_seed k s) == k /\ c.init_cseed (c.init_seed k s) == s) /\
  (forall k s. {:pattern (c.resp_seed k s)}
    c.kind (c.resp_seed k s) == RespSeed /\
    c.resp_coins (c.resp_seed k s) == k /\ c.resp_cseed (c.resp_seed k s) == s)

(* The classical component, simulated by reductions with their own coins. *)
noeq type classical = {
  csample:D.dist nat;
  cpublic:nat -> nat;
  cshared:nat -> nat -> secret      (* cseed -> peer cpub -> X *)
}

noeq type hybrid = {
  codec:codec;
  kem:KG.kem;
  classical:classical;
  mixed:nat -> nat -> secret;       (* cseed -> peer -> value, KEM-independent *)
  other:Core.dh                     (* passthrough for role Other / OtherSeed *)
}

let combine_secret (key x:secret) : secret = L.append key x

let responder_group (c:codec) (g:nat) : bool = g >= c.base && c.role (g - c.base) = Init

let group (h:hybrid) (s:nat) : nat =
  let c = h.codec in
  match c.role s with
  | Init -> c.base + s
  | Resp -> c.base + c.resp_init s
  | Other -> let g = h.other.group s in if g >= c.base || g = c.init_group then 0 else g

let origin (h:hybrid) (s:nat) : nat =
  let c = h.codec in
  match c.role s with
  | Init -> c.init_group
  | Resp -> c.base + c.resp_init s
  | Other -> let g = h.other.origin s in if g >= c.base || g = c.init_group then 0 else g

let init_exponent (h:hybrid) (k s:nat) : nat = h.codec.init_seed k s
let resp_exponent (h:hybrid) (k s:nat) : nat = h.codec.resp_seed k s
let init_dist (h:hybrid) (k:nat) : D.dist nat = D.map (init_exponent h k) h.classical.csample
let resp_dist (h:hybrid) (k:nat) : D.dist nat = D.map (resp_exponent h k) h.classical.csample

let sample_exponent (h:hybrid) (g:nat) : D.dist nat =
  if g = h.codec.init_group then D.bind h.kem.KG.keygen (init_dist h)
  else if responder_group h.codec g then D.bind h.kem.KG.coins (resp_dist h)
  else if g < h.codec.base then h.other.sample_exponent g
  else D.Abort

(* The ciphertext and key a responder exponent produces for initiator x. *)
let respond (h:hybrid) (x e:nat) : nat & secret =
  h.kem.KG.encaps (h.codec.init_ek x) (h.codec.resp_coins e)

let public_share (h:hybrid) (g e:nat) : nat =
  let c = h.codec in
  if g = c.init_group then
    c.init_share (h.kem.KG.encapsulation_key (c.init_kseed e)) (h.classical.cpublic (c.init_cseed e))
  else if responder_group c g then
    let x = g - c.base in
    c.resp_share x (fst (respond h x e)) (h.classical.cpublic (c.resp_cseed e))
  else
    let s = h.other.public_share g e in
    if c.role s = Other then s else 0

let shared (h:hybrid) (e peer:nat) : secret =
  let c = h.codec in
  match c.kind e, c.role peer with
  | InitSeed, Resp ->
    combine_secret (h.kem.KG.decaps (c.init_kseed e) (c.resp_ct peer))
      (h.classical.cshared (c.init_cseed e) (c.resp_cpub peer))
  | RespSeed, Init ->
    combine_secret (snd (respond h peer e))
      (h.classical.cshared (c.resp_cseed e) (c.init_cpub peer))
  | InitSeed, _ -> h.mixed (c.init_cseed e) peer
  | RespSeed, _ -> h.mixed (c.resp_cseed e) peer
  | OtherSeed, _ -> h.other.shared e peer

let paired (c:codec) (x y:nat) : bool =
  c.role x = Init && c.role y = Resp && c.resp_init y = x

let trusted (h:hybrid) (x y:nat) : bool = paired h.codec x y || paired h.codec y x

let record (h:hybrid) : Core.dh = {
  Core.group=group h;
  Core.origin=origin h;
  Core.trusted=trusted h;
  Core.sample_exponent=sample_exponent h;
  Core.public_share=public_share h;
  Core.shared=shared h
}

(* ---------------------------------------------------------------------- *)
(* Hypotheses used by the reduction.                                        *)

(* Worst-case delta-correctness: for every decapsulation seed, a random
   encapsulation to its key decapsulates correctly except with
   probability delta. *)
let decaps_fails (k:KG.kem) (kseed coins:nat) : bool =
  let ct, key = k.KG.encaps (k.KG.encapsulation_key kseed) coins in
  k.KG.decaps kseed ct <> key

let failure_probability (k:KG.kem) (kseed:nat) : real =
  D.probability k.KG.coins (decaps_fails k kseed)

let failure_probability_bounds (k:KG.kem) (kseed:nat)
  : Lemma (0.0R <=. failure_probability k kseed /\ failure_probability k kseed <=. 1.0R)
  = D.expect_bounds k.KG.coins (D.indicator (decaps_fails k kseed))

let failure_probability_eq (k:KG.kem) (kseed:nat) (event:nat -> bool)
  : Lemma (requires forall x. event x == decaps_fails k kseed x)
      (ensures D.probability k.KG.coins event == failure_probability k kseed)
  = D.expect_ext k.KG.coins (D.indicator event) (D.indicator (decaps_fails k kseed))

let delta_correct (k:KG.kem) (delta:real) : prop =
  forall kseed. {:pattern (failure_probability k kseed)} failure_probability k kseed <=. delta

(* Anti-malleability of the classical part: for a fixed classical seed,
   distinct peer public values give distinct classical shared values.
   Without it SODH is false for the record: Combine(x, y') where y' re-uses
   the honest ciphertext with a malleated encoding of the same classical
   point (e.g. a non-canonical or small-order-shifted X25519 encoding) is a
   dishonest DH entry with the same value K ++ X as the honest pair (x, y);
   ExtractHS on both and two ReadHS calls then distinguish bit=false
   (equal HS) from bit=true (independent HS) with probability ~1. *)
let classical_injective (cl:classical) : prop =
  forall (s r p':nat). cl.cshared s (cl.cpublic r) == cl.cshared s p' ==> p' == cl.cpublic r

(* Basic facts about the record. *)

let generate_init (h:hybrid) (e:nat)
  : Lemma (requires codec_laws h.codec)
      (ensures (let c = h.codec in let x = public_share h c.init_group e in
        c.role x == Init /\ origin h x == c.init_group /\ group h x == c.base + x))
  = ()

let generate_resp (h:hybrid) (x e:nat)
  : Lemma (requires codec_laws h.codec /\ h.codec.role x == Init)
      (ensures (let c = h.codec in let y = public_share h (c.base + x) e in
        c.role y == Resp /\ c.resp_init y == x /\
        origin h y == c.base + x /\ group h y == c.base + x))
  = ()

let generated_other (h:hybrid) (g e:nat)
  : Lemma (requires codec_laws h.codec /\ g <> h.codec.init_group /\ not (responder_group h.codec g))
      (ensures h.codec.role (public_share h g e) == Other)
  = ()

(* Combine succeeds only within a group: a responder share combines only with
   the initiator it answers (or another responder to the same initiator). *)
let group_resp (h:hybrid) (y z:nat)
  : Lemma (requires codec_laws h.codec /\ h.codec.role y == Resp /\ group h y == group h z)
      (ensures (h.codec.role z == Init /\ z == h.codec.resp_init y) \/
               (h.codec.role z == Resp /\ h.codec.resp_init z == h.codec.resp_init y))
  = ()

(* Agreement: when decapsulation is correct, both orders of an honest pair
   store the same value. *)
let agreement (h:hybrid) (ke ce re cr:nat) (x y:nat)
  : Lemma
      (requires (let c = h.codec in codec_laws c /\
        x == c.init_share (h.kem.KG.encapsulation_key ke) (h.classical.cpublic ce) /\
        y == c.resp_share x (fst (respond h x (c.resp_seed re cr))) (h.classical.cpublic cr) /\
        not (decaps_fails h.kem ke re) /\
        h.classical.cshared ce (h.classical.cpublic cr) ==
        h.classical.cshared cr (h.classical.cpublic ce)))
      (ensures shared h (h.codec.init_seed ke ce) y == shared h (h.codec.resp_seed re cr) x)
  = ()

let trusted_symmetric (h:hybrid) (x y:nat) : Lemma (trusted h x y == trusted h y x) = ()
