module TLS.Structure

open TLS.Types
module Dep = TLS.Dependencies
module Check = TLS.Check
module PG = TLS.PrimitiveGames

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let edge (parent child:name) : bool =
  parent <> BOT &&
  (fst (Dep.parents child) = parent || snd (Dep.parents child) = parent)

type path : name -> name -> Type0 =
  | Done : n:name -> path n n
  | Step : source:name -> next:name{edge source next} -> last:name ->
      path next last -> path source last

let rec crosses (#start #finish:name) (p:path start finish)
  : Tot bool (decreases p) =
  match p with
  | Done _ -> false
  | Step _ next _ rest -> Check.separation next || crosses rest

let positive (#start #finish:name) (p:path start finish) : bool =
  match p with | Done _ -> false | Step _ _ _ _ -> true

let psk_unprotected (n:name) : bool =
  match n with | PSK | ES | ESALT | HS | HSALT | AS -> true | _ -> false

let dh_unprotected (n:name) : bool =
  match n with | DH | HS | HSALT | AS -> true | _ -> false

let psk_edge (parent child:name)
  : Lemma
      (requires psk_unprotected parent /\ edge parent child /\ not (Check.separation child))
      (ensures psk_unprotected child /\ child <> PSK)
  = match child with
    | BOT | ES | EEM | CET | BIND | BINDER | HS | SHT | CHT | HSALT
    | AS | RM | CAT | SAT | EAM | PSK | ZERO_SALT | ESALT | DH | ZERO_IKM -> ()

let dh_edge (parent child:name)
  : Lemma
      (requires dh_unprotected parent /\ edge parent child /\ not (Check.separation child))
      (ensures dh_unprotected child)
  = match child with
    | BOT | ES | EEM | CET | BIND | BINDER | HS | SHT | CHT | HSALT
    | AS | RM | CAT | SAT | EAM | PSK | ZERO_SALT | ESALT | DH | ZERO_IKM -> ()

let rec psk_unprotected_path (#start #finish:name) (p:path start finish)
  : Lemma
      (requires psk_unprotected start /\ not (crosses p))
      (ensures psk_unprotected finish /\ (positive p ==> finish <> PSK))
      (decreases p)
  = match p with
    | Done _ -> ()
    | Step source next _ rest ->
      psk_edge source next;
      psk_unprotected_path rest;
      (match rest with | Done _ | Step _ _ _ _ -> ())

let rec dh_unprotected_path (#start #finish:name) (p:path start finish)
  : Lemma
      (requires dh_unprotected start /\ not (crosses p))
      (ensures dh_unprotected finish)
      (decreases p)
  = match p with
    | Done _ -> ()
    | Step source next _ rest ->
      dh_edge source next;
      dh_unprotected_path rest

let outputs_protected (n:name)
  : Lemma
      (Dep.is_output n ==> not (psk_unprotected n) /\ not (dh_unprotected n))
  = match n with
    | BOT | ES | EEM | CET | BIND | BINDER | HS | SHT | CHT | HSALT
    | AS | RM | CAT | SAT | EAM | PSK | ZERO_SALT | ESALT | DH | ZERO_IKM -> ()

let separation_covers_psk (#finish:name) (p:path PSK finish)
  : Lemma
      (requires positive p /\ (Dep.is_output finish \/ finish == PSK))
      (ensures crosses p)
  = if not (crosses p) then (psk_unprotected_path p; outputs_protected finish)

let separation_covers_dh (#finish:name) (p:path DH finish)
  : Lemma
      (requires Dep.is_output finish \/ finish == PSK)
      (ensures crosses p)
  = if not (crosses p) then (dh_unprotected_path p; outputs_protected finish)

let representative (n:PG.expand_name) : PG.expand_name =
  match n with
  | EEM | CET | BIND | ESALT -> ESALT
  | BINDER -> BINDER
  | SHT | CHT | HSALT -> HSALT
  | RM | CAT | SAT | EAM -> RM
  | PSK -> PSK

let is_representative (n:name) : bool =
  match n with | ESALT | BINDER | HSALT | RM | PSK -> true | _ -> false

let representative_correct (n:PG.expand_name)
  : Lemma
      (is_representative (representative n) /\ PG.child (representative n) n)
  = match n with
    | EEM | CET | BIND | ESALT | BINDER | SHT | CHT | HSALT | RM | CAT | SAT | EAM | PSK -> ()

let representative_unique (n:PG.expand_name) (r:name)
  : Lemma
      (requires is_representative r /\ fst (Dep.parents r) == fst (Dep.parents n))
      (ensures r == representative n)
  = match n with
    | EEM | CET | BIND | ESALT | BINDER | SHT | CHT | HSALT | RM | CAT | SAT | EAM | PSK -> ()
