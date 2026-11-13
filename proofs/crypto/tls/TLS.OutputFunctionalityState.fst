module TLS.OutputFunctionalityState

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Dep = TLS.Dependencies
module Log = TLS.Log
module Ideal = TLS.OutputFunctionality
module I = TLS.StoreInvariant
module Unique = TLS.OutputUnique
module NoWins = TLS.NoWins
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module Hoare = SSProve.Hoare

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let store (#n:name) (s:K.state n) : prop = I.backed s /\ Unique.log_unique s.log
let invariant (s:Ideal.state) : prop = forall n. store (s n)

let put (s:Ideal.state) (n:Dep.output_name) (next:K.state n)
  : Lemma
      (requires invariant s /\ store next)
      (ensures invariant (Ideal.put s n next))
  = let per_name (other:Dep.output_name) : Lemma (store ((Ideal.put s n next) other))
      = if other = n then () else () in
    FStar.Classical.forall_intro per_name

let issue (h:H.output_handle) (honest:bool) (value:secret) (s:Ideal.state)
  : Lemma
      (requires invariant s)
      (ensures D.supported (Ideal.issue h honest value s)
        (Hoare.outcome #unit (fun _ next -> invariant next)))
  = let key = {K.algorithm=H.algorithm h; K.value=value} in
    let d = K.set true Log.F Log.NoMap (Some (H.level h)) h honest key (s (H.name_of h)) in
    I.set_backed true Log.F Log.NoMap (Some (H.level h)) h honest key (s (H.name_of h));
    Unique.set true Log.NoMap (Some (H.level h)) h honest key (s (H.name_of h));
    Hoare.join d (fun _ next -> I.backed next) (fun _ next -> Unique.log_unique next.log) (fun _ next -> store next);
    let per_result (x:E.result (H.handle & K.state (H.name_of h)){Hoare.outcome (fun _ next -> store next) x}) : Lemma
      (Hoare.outcome #unit (fun _ next -> invariant next) (Ideal.finish s (H.name_of h) x))
      = match x with | E.Win -> () | E.Normal (_,next) -> put s (H.name_of h) next in
    FStar.Classical.forall_intro per_result;
    D.supported_mono d (Hoare.outcome (fun _ next -> store next))
      (fun x -> Hoare.outcome #unit (fun _ next -> invariant next) (Ideal.finish s (H.name_of h) x));
    D.supported_map d (Ideal.finish s (H.name_of h)) (Hoare.outcome #unit (fun _ next -> invariant next))

let step (q:Ideal.request) (s:Ideal.state)
  : Lemma
      (requires invariant s)
      (ensures D.supported (Ideal.step q s)
        (Hoare.outcome #(Ideal.response q) (fun _ next -> invariant next)))
  = (match q as request returns
      (s:Ideal.state{invariant s} -> Lemma
        (D.supported (Ideal.step request s)
          (Hoare.outcome #(Ideal.response request) (fun _ next -> invariant next)))) with
    | Ideal.Fresh h -> fun s -> (match H.algorithm h with | None -> () | Some a -> issue h true (zeros (width a)) s)
    | Ideal.Chosen h value -> fun s -> issue h false value s
    | Ideal.Read h -> fun s ->
      D.supported_all (K.get h (s (H.name_of h)))
        (fun value -> Hoare.outcome #(K.tagged & bool) (fun _ next -> invariant next) (E.Normal (value,s)));
      D.supported_map (K.get h (s (H.name_of h)))
        (fun value -> E.Normal #((K.tagged & bool) & Ideal.state) (value,s))
        (Hoare.outcome #(K.tagged & bool) (fun _ next -> invariant next))) s

let unique (s:Ideal.state) (n:Dep.output_name) (left right:H.raw) (value:secret) (honest honest':bool)
  : Lemma
      (requires invariant s /\ (s n).keys left == Some {K.value=value; K.honest=honest} /\
        (s n).keys right == Some {K.value=value; K.honest=honest'})
      (ensures left == right)
  = Unique.keys_unique (s n) left right value honest honest'

let initial () : Lemma (invariant Ideal.initial) = ()

let initialized (#a:Type0) (adversary:O.code Ideal.request Ideal.response a)
  : Lemma
      (D.supported (E.run adversary Ideal.step Ideal.initial) (Hoare.outcome #a (fun _ next -> invariant next)))
  = initial ();
    Hoare.invariant adversary Ideal.step invariant (fun q s -> step q s) Ideal.initial;
    Hoare.sound adversary Ideal.step (fun _ next -> invariant next) Ideal.initial
