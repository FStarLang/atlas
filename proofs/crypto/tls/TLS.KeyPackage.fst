module TLS.KeyPackage

open FStar.Real
open TLS.Types
module D = SSProve.Distribution
module F = SSProve.Finite
module H = SSProve.Heap
module P = SSProve.Package

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let entry = key & bool
unfold let table = H.heap nat (fun _ -> option entry)

let all_keys : list key =
  FStar.List.Tot.concatMap
    (fun algorithm -> FStar.List.Tot.map (tag algorithm) (BOT::all_names))
    [SHA256; SHA384; SHA512]

let random_key : D.dist key = F.uniform all_keys

let all_keys_cardinality () : Lemma (FStar.List.Tot.length all_keys == 60) =
  assert_norm (FStar.List.Tot.length all_keys == 60)

let random_key_normalized () : Lemma (D.mass random_key == 1.0R) =
  all_keys_cardinality ();
  F.uniform_mass all_keys

let set
  (address:handle -> nat) (unique:handle -> bool -> key -> D.dist unit)
  (randomize:bool) (h:handle) (honest:bool) (supplied:key) (state:table)
  : D.dist (handle & table) =
  match state (address h) with
  | Some _ -> D.Return (h,state)
  | None ->
    D.bind (if randomize && honest then random_key else D.Return (untag supplied))
      (fun k -> D.bind (unique h honest k)
        (fun _ -> D.Return (h,H.write state (address h) (Some (k,honest)))))

let get (address:handle -> nat) (h:handle) (state:table) : D.dist (entry & table) =
  match state (address h) with
  | None -> D.Abort
  | Some (k,honest) ->
    D.Return ((tag h.handle_algorithm k.key_name,honest),state)

type query =
  | Set : handle -> bool -> key -> query
  | Get : handle -> query

unfold let response (q:query) : Type0 =
  match q with | Set _ _ _ -> handle | Get _ -> entry

let key_package (address:handle -> nat)
  (unique:handle -> bool -> key -> D.dist unit) (randomize:bool)
  : P.package query response table =
  {
    P.initial=D.Return (fun _ -> None);
    P.step=(fun (q:query) (state:table) ->
      match q as request returns D.dist (response request & table) with
      | Set h honest k -> set address unique randomize h honest k state
      | Get h -> get address h state)
  }

let set_is_write_once (address:handle -> nat)
  (unique:handle -> bool -> key -> D.dist unit) (randomize:bool)
  (h:handle) (honest:bool) (supplied:key) (state:table)
  : Lemma
      (requires Some? (state (address h)))
      (ensures set address unique randomize h honest supplied state == D.Return (h,state))
  = ()

let lookup_after_write (address:handle -> nat) (h:handle)
  (k:key) (honest:bool) (state:table)
  : Lemma
      (get address h (H.write state (address h) (Some (k,honest))) ==
       D.Return ((tag h.handle_algorithm k.key_name,honest),
         H.write state (address h) (Some (k,honest))))
  = H.read_write_same state (address h) (Some (k,honest))

let set_frame (address:handle -> nat)
  (unique:handle -> bool -> key -> D.dist unit) (randomize:bool)
  (h:handle) (honest:bool) (supplied:key) (state:table) (other:nat{other <> address h})
  : Lemma
      (D.supported (set address unique randomize h honest supplied state)
        (fun (hs:handle & table) -> (snd hs) other == state other))
  = match state (address h) with
    | Some _ -> ()
    | None ->
      let samples = if randomize && honest then random_key else D.Return (untag supplied) in
      let per_key (k:key) : Lemma
        (D.supported (D.bind (unique h honest k)
          (fun _ -> D.Return (h,H.write state (address h) (Some (k,honest)))))
          (fun (hs:handle & table) -> (snd hs) other == state other))
        = H.read_write_other state (address h) other (Some (k,honest));
          D.supported_all (unique h honest k)
            (fun _ -> D.supported (D.Return (h,H.write state (address h) (Some (k,honest))))
              (fun (hs:handle & table) -> (snd hs) other == state other));
          D.supported_bind (unique h honest k)
            (fun _ -> D.Return (h,H.write state (address h) (Some (k,honest))))
            (fun (hs:handle & table) -> (snd hs) other == state other) in
      FStar.Classical.forall_intro per_key;
      D.supported_all samples
        (fun k -> D.supported (D.bind (unique h honest k)
          (fun _ -> D.Return (h,H.write state (address h) (Some (k,honest)))))
          (fun (hs:handle & table) -> (snd hs) other == state other));
      D.supported_bind samples
        (fun k -> D.bind (unique h honest k)
          (fun _ -> D.Return (h,H.write state (address h) (Some (k,honest)))))
        (fun (hs:handle & table) -> (snd hs) other == state other)
