module Atlas.KeySchedule.ActiveAppRevealAddress

// Application addresses identify sessions: two agreements share their client
// (or their server) application address exactly when they are the same
// session in the sense of the native reveal oracle.

module N = Atlas.KeySchedule.ActiveHandshake
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module Sched = Atlas.KeySchedule.NoPSKExecution
module Plan = Atlas.KeySchedule.Plan
module H = TLS.Handles
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.Encoding

let dh_pair (x y x' y':nat) :
  Lemma (requires H.dh_handle x y == H.dh_handle x' y')
    (ensures (x == x' /\ y == y') \/ (x == y' /\ y == x')) = ()

let encode_injective (a b:TLS13.Bytes.bytes_of_len 32) :
  Lemma (requires DH.encode a == DH.encode b) (ensures a == b) =
  DH.roundtrip a; DH.roundtrip b

let finished_injective (a b:TLS13.Bytes.bytes) :
  Lemma (requires X.from_bytes a == X.from_bytes b) (ensures a == b) =
  X.bytes_inverse a; X.bytes_inverse b

private let shares (v:N.agreement) = DH.encode v.client_share,DH.encode v.server_share

private let master_of (v:N.agreement) =
  (Sched.make_nodes (DH.encode v.client_share) (DH.encode v.server_share) [] (X.from_bytes v.through_finished)).master

// The master node determines the DH handle, which determines the share pair
// up to order.
private let from_master (v u:N.agreement) :
  Lemma (requires Plan.address (master_of v) == Plan.address (master_of u))
    (ensures (v.client_share == u.client_share /\ v.server_share == u.server_share) \/
      (v.client_share == u.server_share /\ v.server_share == u.client_share)) =
  let x = DH.encode v.client_share in let y = DH.encode v.server_share in
  let x' = DH.encode u.client_share in let y' = DH.encode u.server_share in
  assert (H.dh_handle x y == H.dh_handle x' y');
  dh_pair x y x' y';
  if x = x' && y = y' then (encode_injective v.client_share u.client_share; encode_injective v.server_share u.server_share)
  else (encode_injective v.client_share u.server_share; encode_injective v.server_share u.client_share)

let client_address (v u:N.agreement) :
  Lemma (fst (Pick.addresses v) == fst (Pick.addresses u) <==> N.same_session v u) =
  H.dh_symmetric (DH.encode v.client_share) (DH.encode v.server_share);
  if fst (Pick.addresses v) = fst (Pick.addresses u) then (
    finished_injective v.through_finished u.through_finished; from_master v u)

let server_address (v u:N.agreement) :
  Lemma (snd (Pick.addresses v) == snd (Pick.addresses u) <==> N.same_session v u) =
  H.dh_symmetric (DH.encode v.client_share) (DH.encode v.server_share);
  if snd (Pick.addresses v) = snd (Pick.addresses u) then (
    finished_injective v.through_finished u.through_finished; from_master v u)

// Hence either both addresses coincide or both differ.
let addresses (v u:N.agreement) :
  Lemma ((Pick.addresses v == Pick.addresses u <==> N.same_session v u) /\
    (fst (Pick.addresses v) <> fst (Pick.addresses u) <==> not (N.same_session v u)) /\
    (snd (Pick.addresses v) <> snd (Pick.addresses u) <==> not (N.same_session v u))) =
  client_address v u; server_address v u
