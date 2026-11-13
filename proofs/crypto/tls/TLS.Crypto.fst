module TLS.Crypto

open TLS.Types
open TLS.Secrets
module W = SSProve.Word
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type context = | Raw : bytes -> context | Digest : secret -> context
type kind = | Hash | Extract | Expand
type input =
  | HashInput : hash_algorithm -> bytes -> input
  | ExtractInput : hash_algorithm -> secret -> secret -> input
  | ExpandInput : hash_algorithm -> secret -> bytes -> context -> input

let kind_of (x:input) : kind =
  match x with | HashInput _ _ -> Hash | ExtractInput _ _ _ -> Extract
  | ExpandInput _ _ _ _ -> Expand

let algorithm_of (x:input) : hash_algorithm =
  match x with | HashInput a _ | ExtractInput a _ _ | ExpandInput a _ _ _ -> a

noeq type primitives = {
  hash:a:hash_algorithm -> bytes -> W.word (width a);
  extract:a:hash_algorithm -> secret -> secret -> W.word (width a);
  expand:a:hash_algorithm -> secret -> bytes -> context -> W.word (width a)
}

let evaluate (p:primitives) (x:input) : W.word (width (algorithm_of x)) =
  match x with
  | HashInput a t -> p.hash a t
  | ExtractInput a salt ikm -> p.extract a salt ikm
  | ExpandInput a key label context -> p.expand a key label context

type table = list (input & secret)

let rec seen (x:input) (history:table) : Tot bool (decreases history) =
  match history with | [] -> false | (old,_)::rest -> old = x || seen x rest

let rec collision (x:input) (value:secret) (history:table)
  : Tot bool (decreases history) =
  match history with
  | [] -> false
  | (old,v)::rest ->
    (old <> x && kind_of old = kind_of x &&
     algorithm_of old = algorithm_of x && v = value) || collision x value rest

let record (x:input) (value:secret) (history:table) : table =
  if seen x history then history else (x,value)::history

let rec collision_witness (x:input) (value:secret) (history:table)
  : Lemma
      (collision x value history ==>
       (exists old. L.mem (old,value) history /\ old <> x /\
         kind_of old == kind_of x /\ algorithm_of old == algorithm_of x))
  = match history with
    | [] -> ()
    | (old,v)::rest ->
      if old <> x && kind_of old = kind_of x &&
        algorithm_of old = algorithm_of x && v = value
      then assert (L.mem (old,value) history)
      else collision_witness x value rest

let rec prune (keep:kind -> bool) (history:table) : Tot table (decreases history) =
  match history with
  | [] -> []
  | (x,value)::rest ->
    if keep (kind_of x) then (x,value)::prune keep rest else prune keep rest

let rec prune_idempotent (keep:kind -> bool) (history:table)
  : Lemma (prune keep (prune keep history) == prune keep history)
  = match history with
    | [] -> ()
    | _::rest -> prune_idempotent keep rest

let rec prune_seen (keep:kind -> bool) (x:input) (history:table)
  : Lemma
      (requires keep (kind_of x))
      (ensures seen x (prune keep history) == seen x history)
  = match history with
    | [] -> ()
    | _::rest -> prune_seen keep x rest

let rec prune_collision (keep:kind -> bool) (x:input) (value:secret) (history:table)
  : Lemma
      (requires keep (kind_of x))
      (ensures collision x value (prune keep history) == collision x value history)
  = match history with
    | [] -> ()
    | _::rest -> prune_collision keep x value rest

let prune_record (keep:kind -> bool) (x:input) (value:secret) (history:table)
  : Lemma
      (prune keep (record x value history) ==
        (if keep (kind_of x) then record x value (prune keep history) else prune keep history))
  = if keep (kind_of x) then prune_seen keep x history
