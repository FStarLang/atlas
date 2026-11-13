module TLS.PreimageState

open TLS.Types
module H = TLS.Handles
module PG = TLS.PrimitiveGames
module Split = TLS.SplitState

let shared (family:PG.pi_family) (n:name) : bool =
  PG.pi_parent family n || PG.pi_child family n

let owned (family:PG.pi_family) (max_level:nat) (n:name) (h:H.raw) : bool =
  shared family n && H.level h <= max_level

let readable (family:PG.pi_family) (n:name) : bool =
  PG.pi_child family n && not (PG.pi_parent family n)

let layout (family:PG.pi_family) (max_level:nat) : Split.layout = {
  shared=shared family;
  owned=(fun n h -> owned family max_level n h);
  remote_exponents=false
}

unfold let join family max_level = Split.join (layout family max_level)

let initial_join family max_level = Split.initial_join (layout family max_level)
