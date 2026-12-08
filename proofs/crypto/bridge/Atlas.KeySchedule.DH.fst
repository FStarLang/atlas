module Atlas.KeySchedule.DH

module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module X = Atlas.KeySchedule.X25519

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let roundtrip bytes =
  F.roundtrip (E.from_bytes bytes);
  E.bytes_inverse bytes

let public_realizes f seed =
  roundtrip seed;
  roundtrip (f.public seed)

let honest_shared f client server =
  roundtrip client;
  roundtrip (f.public server);
  X.accepts f client server

let public_collision_consistent f original replacement peer =
  roundtrip (f.public original);
  roundtrip (f.public replacement);
  X.agrees f original peer;
  X.agrees f replacement peer

let x25519_entry f a b =
  roundtrip a;
  roundtrip b

let x25519_peer f pq seed b = roundtrip b
