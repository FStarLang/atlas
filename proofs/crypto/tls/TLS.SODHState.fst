module TLS.SODHState

open TLS.Types
module Split = TLS.SplitState

let shared (n:name) : bool = n = ESALT || n = HS || n = DH

let layout : Split.layout = {
  shared=shared;
  owned=(fun n _ -> shared n);
  remote_exponents=true
}

unfold let join = Split.join layout

let initial_join () : Lemma (join (TLS.Components.initial,TLS.Components.initial) == TLS.Components.initial)
  = Split.initial_join layout
