module TLS.KEMGames

(* Abstract KEM over nat encodings and the multi-user, multi-challenge
   IND-CCA game, written as a stopped SSProve handler in the style of
   TLS.PrimitiveGames.

   - [NewKey] samples a decapsulation seed for key index i = [length keys]
     and returns (i, ek).
   - [Challenge i] samples coins, computes (ct, k) = encaps (ek i) coins,
     appends {ct; coins} as challenge j of user i and returns (j, (ct, k)) in
     the real world and (j, (ct, uniform key_width)) in the ideal world.
   - [Decaps i ct] returns [Some (decaps seed_i ct)], or [None] when [i] is
     not a key index or [ct] was a challenge ciphertext of [i] (refusal).

   Invalid key indices make [Challenge] fail (zero mass) identically in both
   worlds.  The game never wins, so [on_win] is irrelevant; it is kept for
   uniformity with [E.observe]. *)

open FStar.Real
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module G = SSProve.Game

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

noeq type kem = {
  key_width:nat;
  keygen:D.dist nat;                 (* decapsulation seed *)
  encapsulation_key:nat -> nat;      (* seed -> ek *)
  coins:D.dist nat;
  encaps:nat -> nat -> (nat & secret);  (* ek -> coins -> (ct, key) *)
  decaps:nat -> nat -> secret        (* seed -> ct -> key *)
}

type cca_request =
  | NewKey : cca_request
  | Challenge : nat -> cca_request
  | Decaps : nat -> nat -> cca_request

(* NewKey returns (key index, ek); Challenge i returns
   (challenge index j, (ct, key)). *)
unfold let cca_response (q:cca_request) : Type0 =
  match q with
  | NewKey -> nat & nat
  | Challenge _ -> nat & (nat & secret)
  | Decaps _ _ -> option secret

type challenge = {
  cct:nat;
  ccoins:nat
}

type user = {
  seed:nat;
  challenges:list challenge   (* oldest first; index j = position *)
}

type cca_state = list user    (* oldest first; index i = position *)

let cca_initial : cca_state = []

(* Total positional access. *)
let rec get (#a:Type0) (l:list a) (i:nat) : Tot (option a) (decreases l) =
  match l with
  | [] -> None
  | x::rest -> if i = 0 then Some x else get rest (i-1)

let rec get_snoc (#a:Type0) (l:list a) (x:a) (i:nat)
  : Lemma (ensures get (L.append l [x]) i ==
      (if i < L.length l then get l i else if i = L.length l then Some x else None))
      (decreases l)
  = match l with
    | [] -> ()
    | _::rest -> if i = 0 then () else get_snoc rest x (i-1)

let rec get_some (#a:Type0) (l:list a) (i:nat)
  : Lemma (ensures Some? (get l i) <==> i < L.length l) (decreases l)
  = match l with
    | [] -> ()
    | _::rest -> if i = 0 then () else get_some rest (i-1)

let rec update (#a:Type0) (l:list a) (i:nat) (x:a) : Tot (list a) (decreases l) =
  match l with
  | [] -> []
  | y::rest -> if i = 0 then x::rest else y::update rest (i-1) x

let rec get_update (#a:Type0) (l:list a) (i:nat) (x:a) (j:nat)
  : Lemma (ensures get (update l i x) j ==
      (if j = i && Some? (get l i) then Some x else get l j))
      (decreases l)
  = match l with
    | [] -> ()
    | _::rest -> if i = 0 || j = 0 then () else get_update rest (i-1) x (j-1)

let rec refused_ct (ct:nat) (chs:list challenge) : bool =
  match chs with
  | [] -> false
  | c::rest -> c.cct = ct || refused_ct ct rest

let rec refused_ct_snoc (ct:nat) (chs:list challenge) (c:challenge)
  : Lemma (refused_ct ct (L.append chs [c]) == (refused_ct ct chs || c.cct = ct))
  = match chs with
    | [] -> ()
    | _::rest -> refused_ct_snoc ct rest c

let add_challenge (users:cca_state) (i:nat) (u:user) (c:challenge) : cca_state =
  update users i {u with challenges=L.append u.challenges [c]}

let challenge_key (k:kem) (bit:bool) (real:secret) : D.dist secret =
  if bit then uniform k.key_width else D.Return real

(* bit = false: real; bit = true: ideal (uniform challenge keys). *)
let cca_step (k:kem) (bit:bool) : E.handler cca_request cca_response cca_state =
  fun (q:cca_request) (users:cca_state) ->
  match q as q' returns D.dist (E.result (cca_response q' & cca_state)) with
  | NewKey ->
    D.bind k.keygen (fun seed ->
      D.Return (E.Normal ((L.length users, k.encapsulation_key seed),
        L.append users [{seed=seed; challenges=[]}])))
  | Challenge i ->
    (match get users i with
     | Some u ->
       D.bind k.coins (fun coins ->
         let ct, real = k.encaps (k.encapsulation_key u.seed) coins in
         D.bind (challenge_key k bit real) (fun key ->
           D.Return (E.Normal ((L.length u.challenges, (ct,key)),
             add_challenge users i u {cct=ct; ccoins=coins}))))
     | None -> D.Abort)
  | Decaps i ct ->
    (match get users i with
     | Some u ->
       if refused_ct ct u.challenges then D.Return (E.Normal (None,users))
       else D.Return (E.Normal (Some (k.decaps u.seed ct),users))
     | None -> D.Return (E.Normal (None,users)))

(* Analysis-only variant of the real game: a challenge whose ciphertext
   does not decapsulate to its key aborts.  Dominated by [cca_step k false],
   losing at most the decryption-failure probability per challenge. *)
let cca_checked (k:kem) : E.handler cca_request cca_response cca_state =
  fun (q:cca_request) (users:cca_state) ->
  match q as q' returns D.dist (E.result (cca_response q' & cca_state)) with
  | Challenge i ->
    (match get users i with
     | Some u ->
       D.bind k.coins (fun coins ->
         let ct, real = k.encaps (k.encapsulation_key u.seed) coins in
         if k.decaps u.seed ct <> real then D.Abort
         else D.Return (E.Normal ((L.length u.challenges, (ct,real)),
           add_challenge users i u {cct=ct; ccoins=coins})))
     | None -> D.Abort)
  | _ -> cca_step k false q users

let cca_observe (k:kem) (bit:bool) (adversary:O.code cca_request cca_response bool)
  (on_win:bool) : D.dist bool =
  E.observe adversary (cca_step k bit) (D.Return cca_initial) on_win

(* The IND-CCA premise for an adversary, in the style consumed by the rest
   of Core. *)
unfold let cca_secure (k:kem) (adversary:O.code cca_request cca_response bool)
  (epsilon:real) : prop =
  G.indistinguishable (cca_observe k false adversary false)
    (cca_observe k true adversary false) (fun b -> b) epsilon

(* Sanity: the two worlds differ only in the challenge key. *)
let cca_step_nonchallenge (k:kem) (q:cca_request{not (Challenge? q)}) (users:cca_state)
  : Lemma (cca_step k false q users == cca_step k true q users)
  = ()

let challenge_key_mass (k:kem) (bit:bool) (real:secret)
  : Lemma (D.mass (challenge_key k bit real) == 1.0R)
  = if bit then uniform_mass k.key_width else ()
