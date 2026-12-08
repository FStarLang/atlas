module TLS.HybridSODHSim

(* The IND-CCA reduction for the hybrid SODH game: a simulator for the
   Checked SODH game (TLS.HybridSODHCorrectness) that uses a multi-user,
   multi-challenge CCA oracle (TLS.KEMGames) instead of the KEM secrets.

   Local state: a Core state [lst] (whose exponent table is unused) and a
   symbolic exponent table [ltable] (newest first):
   - [KPlain e]              exponent e known to the simulator
   - [KInit i ek cs]         initiator with CCA key index i, ek, classical seed
   - [KResp i j ct key cs]   responder answering CCA key i with challenge j

   [project] maps (local, CCA state) to the Core state of the Checked game by
   resolving symbolic exponents with the CCA seeds and coins; [inv] is the
   coupling invariant. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module F = SSProve.Function
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module R = TLS.HybridSODHRecord
module HC = TLS.HybridSODHCorrectness
module PJ = TLS.HybridSODHProjection

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

type kexp =
  | KPlain : e:nat -> kexp
  | KInit : i:nat -> ek:nat -> cs:nat -> kexp
  | KResp : i:nat -> j:nat -> ct:nat -> key:secret -> cs:nat -> kexp

type ktable = list (nat & kexp)

noeq type local = {
  lst:B.state;
  ltable:ktable
}

let local_initial : local = {lst=B.initial; ltable=[]}

let rec lookup (x:nat) (t:ktable) : option kexp =
  match t with
  | [] -> None
  | (y,ke)::rest -> if y = x then Some ke else lookup x rest

let rec find_challenge (i ct:nat) (t:ktable) : option secret =
  match t with
  | [] -> None
  | (_,KResp i' _ ct' key _)::rest ->
    if i' = i && ct' = ct then Some key else find_challenge i ct rest
  | _::rest -> find_challenge i ct rest

let add (l:local) (x:nat) (ke:kexp) : local = {l with ltable=(x,ke)::l.ltable}

(* ---------------------------------------------------------------------- *)
(* The simulator.                                                           *)

type cca_code (a:Type0) = O.code KG.cca_request KG.cca_response a

let lift (#a:Type0) (t:ktable) (x:E.result (a & B.state)) : E.result (a & local) =
  match x with
  | E.Win -> E.Win
  | E.Normal (v,st) -> E.Normal (v,{lst=st; ltable=t})

(* Run exponent-free Core code on the local Core state. *)
let local_run (#a:Type0) (p:C.primitives) (code:O.code B.request B.response a) (l:local)
  : cca_code (E.result (a & local)) =
  O.sample (D.map (lift l.ltable) (E.run code (HC.core_step p) l.lst))

let honest_target (h:R.hybrid) (g:nat) (t:ktable) : option nat =
  if R.responder_group h.R.codec g then
    match lookup (HC.target h g) t with
    | Some (KInit i _ _) -> Some i
    | _ -> None
  else None

let init_step (h:R.hybrid) (l:local) (i ek:nat) (cs:nat) : E.result (nat & local) =
  let x = h.R.codec.R.init_share ek (h.R.classical.R.cpublic cs) in
  E.Normal (x,add l x (KInit i ek cs))

let resp_step (h:R.hybrid) (g:nat) (l:local) (i j ct:nat) (key:secret) (cs:nat)
  : E.result (nat & local) =
  let y = h.R.codec.R.resp_share (HC.target h g) ct (h.R.classical.R.cpublic cs) in
  E.Normal (y,add l y (KResp i j ct key cs))

let plain_step (h:R.hybrid) (g:nat) (l:local) (e:nat) : cca_code (E.result (nat & local)) =
  let y = (R.record h).Core.public_share g e in
  if (R.record h).Core.origin y <> g then O.Fail
  else O.Ret (E.Normal (y,add l y (KPlain e)))

let init_cont (h:R.hybrid) (l:local) (iek:nat & nat) : cca_code (E.result (nat & local)) =
  O.bind #KG.cca_request #KG.cca_response #nat #(E.result (nat & local))
    (O.sample h.R.classical.R.csample) (fun cs -> O.Ret (init_step h l (fst iek) (snd iek) cs))

let resp_cont (h:R.hybrid) (g:nat) (l:local) (i:nat) (jk:nat & (nat & secret))
  : cca_code (E.result (nat & local)) =
  O.bind #KG.cca_request #KG.cca_response #nat #(E.result (nat & local))
    (O.sample h.R.classical.R.csample)
    (fun cs -> O.Ret (resp_step h g l i (fst jk) (fst (snd jk)) (snd (snd jk)) cs))

let sim_generate (h:R.hybrid) (g:nat) (l:local) : cca_code (E.result (nat & local)) =
  if g = h.R.codec.R.init_group then
    O.Call KG.NewKey (init_cont h l)
  else match honest_target h g l.ltable with
    | Some i -> O.Call (KG.Challenge i) (resp_cont h g l i)
    | None ->
      O.bind #KG.cca_request #KG.cca_response #nat #(E.result (nat & local))
        (O.sample ((R.record h).Core.sample_exponent g)) (plain_step h g l)

let decaps_cont (xv:secret) (r:option secret) : cca_code (option secret) =
  match r with
  | None -> O.Ret None
  | Some k -> O.Ret (Some (R.combine_secret k xv))

(* The DH value of (exponent ke, peer y). *)
let sim_value (h:R.hybrid) (ke:kexp) (y:nat) (t:ktable) : cca_code (option secret) =
  let c = h.R.codec in
  match ke with
  | KPlain e -> O.Ret (Some (R.shared h e y))
  | KInit i _ cs ->
    if c.R.role y = R.Resp then
      let xv = h.R.classical.R.cshared cs (c.R.resp_cpub y) in
      match find_challenge i (c.R.resp_ct y) t with
      | Some k -> O.Ret (Some (R.combine_secret k xv))
      | None -> O.Call (KG.Decaps i (c.R.resp_ct y)) (decaps_cont xv)
    else O.Ret (Some (h.R.mixed cs y))
  | KResp _ _ _ key cs ->
    if c.R.role y = R.Init
    then O.Ret (Some (R.combine_secret key (h.R.classical.R.cshared cs (c.R.init_cpub y))))
    else O.Ret (Some (h.R.mixed cs y))

let set_dh (h:R.hybrid) (x y:nat) (t:ktable) (value:secret) : O.code B.request B.response H.handle =
  O.invoke #B.request #B.response
    (B.Set DH None (H.dh_handle x y) (Some? (lookup y t) && R.trusted h x y)
      {K.algorithm=None; K.value=value})

let combine_cont (p:C.primitives) (h:R.hybrid) (x y:nat) (l:local) (v:option secret)
  : cca_code (E.result (H.handle & local)) =
  match v with
  | None -> O.Fail
  | Some value -> local_run p (set_dh h x y l.ltable value) l

let sim_combine (p:C.primitives) (h:R.hybrid) (x y:nat) (l:local)
  : cca_code (E.result (H.handle & local)) =
  if R.group h x <> R.group h y then O.Fail
  else match lookup x l.ltable with
    | None -> O.Fail
    | Some ke ->
      O.bind #KG.cca_request #KG.cca_response #(option secret) #(E.result (H.handle & local))
        (sim_value h ke y l.ltable) (combine_cont p h x y l)

let sim (p:C.primitives) (h:R.hybrid) (max_level:nat) (bit:bool)
  (q:PG.sodh_request) (l:local) : cca_code (E.result (PG.sodh_response q & local)) =
  match q as q' returns cca_code (E.result (PG.sodh_response q' & local)) with
  | PG.GenerateDH g -> sim_generate h g l
  | PG.CombineDH x y -> sim_combine p h x y l
  | PG.RegisterSalt _ _ _ | PG.ExtractHS _ _ | PG.ReadHS _ ->
    local_run p (PG.sodh_implementation (R.record h) max_level bit q) l

(* ---------------------------------------------------------------------- *)
(* Projection and invariant.                                                *)

let seed_of (users:KG.cca_state) (i:nat) : nat =
  match KG.get users i with Some u -> u.KG.seed | None -> 0

let coins_of (users:KG.cca_state) (i j:nat) : nat =
  match KG.get users i with
  | Some u -> (match KG.get u.KG.challenges j with Some ch -> ch.KG.ccoins | None -> 0)
  | None -> 0

let real (h:R.hybrid) (users:KG.cca_state) (ke:kexp) : nat =
  match ke with
  | KPlain e -> e
  | KInit i _ cs -> h.R.codec.R.init_seed (seed_of users i) cs
  | KResp i j _ _ cs -> h.R.codec.R.resp_seed (coins_of users i j) cs

let exps (h:R.hybrid) (users:KG.cca_state) (t:ktable) (o:nat) : option nat =
  match lookup o t with
  | None -> None
  | Some ke -> Some (real h users ke)

let project (h:R.hybrid) (y:local & KG.cca_state) : B.state =
  PJ.set_exp (exps h (snd y) (fst y).ltable) (fst y).lst

let entry_ok (h:R.hybrid) (users:KG.cca_state) (x:nat) (ke:kexp) : prop =
  let c = h.R.codec in
  let k = h.R.kem in
  match ke with
  | KPlain _ -> c.R.role x <> R.Init
  | KInit i ek _ ->
    (match KG.get users i with
     | Some u -> ek == k.KG.encapsulation_key u.KG.seed /\ c.R.role x == R.Init /\ c.R.init_ek x == ek
     | None -> False)
  | KResp i j ct key _ ->
    (match KG.get users i with
     | Some u ->
       (match KG.get u.KG.challenges j with
        | Some ch ->
          ch.KG.cct == ct /\
          k.KG.encaps (k.KG.encapsulation_key u.KG.seed) ch.KG.ccoins == (ct,key) /\
          k.KG.decaps u.KG.seed ct == key /\
          c.R.role x == R.Resp /\ c.R.init_ek (c.R.resp_init x) == k.KG.encapsulation_key u.KG.seed
        | None -> False)
     | None -> False)

let rec table_ok (h:R.hybrid) (users:KG.cca_state) (t:ktable) : prop =
  match t with
  | [] -> True
  | (x,ke)::rest -> entry_ok h users x ke /\ table_ok h users rest

let refused (users:KG.cca_state) (i ct:nat) : bool =
  match KG.get users i with
  | Some u -> KG.refused_ct ct u.KG.challenges
  | None -> false

let found_ok (users:KG.cca_state) (t:ktable) : prop =
  forall (i ct:nat). {:pattern (refused users i ct)}
    refused users i ct ==> Some? (find_challenge i ct t)

let inv (h:R.hybrid) (y:local & KG.cca_state) : prop =
  R.codec_laws h.R.codec /\ table_ok h (snd y) (fst y).ltable /\ found_ok (snd y) (fst y).ltable

(* ---------------------------------------------------------------------- *)
(* Structural lemmas.                                                       *)

let rec lookup_ok (h:R.hybrid) (users:KG.cca_state) (t:ktable) (o:nat)
  : Lemma (requires table_ok h users t)
      (ensures (match lookup o t with Some ke -> entry_ok h users o ke | None -> True))
  = match t with
    | [] -> ()
    | (_,_)::rest -> lookup_ok h users rest o

let rec find_challenge_ok (h:R.hybrid) (users:KG.cca_state) (t:ktable) (i ct:nat)
  : Lemma (requires table_ok h users t)
      (ensures (match find_challenge i ct t with
        | Some key ->
          (match KG.get users i with
           | Some u -> h.R.kem.KG.decaps u.KG.seed ct == key
           | None -> False)
        | None -> True))
  = match t with
    | [] -> ()
    | (_,_)::rest -> find_challenge_ok h users rest i ct

(* Extension of CCA states (new users, new challenges). *)
let extends (users users':KG.cca_state) : prop =
  forall (i:nat). {:pattern (KG.get users' i)}
    (match KG.get users i with
     | None -> True
     | Some u ->
       (match KG.get users' i with
        | Some u' -> u'.KG.seed == u.KG.seed /\
          (forall (j:nat). {:pattern (KG.get u'.KG.challenges j)}
            (match KG.get u.KG.challenges j with
             | None -> True
             | Some ch -> KG.get u'.KG.challenges j == Some ch))
        | None -> False))

let entry_extends (h:R.hybrid) (users users':KG.cca_state) (x:nat) (ke:kexp)
  : Lemma (requires extends users users' /\ entry_ok h users x ke)
      (ensures entry_ok h users' x ke /\ real h users' ke == real h users ke)
  = match ke with
    | KPlain _ -> ()
    | KInit i _ _ -> assert (Some? (KG.get users' i))
    | KResp i j _ _ _ ->
      assert (Some? (KG.get users' i));
      let Some u' = KG.get users' i in
      assert (Some? (KG.get u'.KG.challenges j))

let rec table_extends (h:R.hybrid) (users users':KG.cca_state) (t:ktable)
  : Lemma (requires extends users users' /\ table_ok h users t)
      (ensures table_ok h users' t)
  = match t with
    | [] -> ()
    | (x,ke)::rest -> entry_extends h users users' x ke; table_extends h users users' rest

let exps_extends (h:R.hybrid) (users users':KG.cca_state) (t:ktable) (o:nat)
  : Lemma (requires extends users users' /\ table_ok h users t)
      (ensures exps h users' t o == exps h users t o)
  = lookup_ok h users t o;
    match lookup o t with
    | None -> ()
    | Some ke -> entry_extends h users users' o ke

let extends_refl (users:KG.cca_state) : Lemma (extends users users) = ()

let extends_snoc (users:KG.cca_state) (u:KG.user)
  : Lemma (extends users (L.append users [u]))
  = let aux (i:nat) : Lemma
      (match KG.get users i with
       | None -> True
       | Some v -> KG.get (L.append users [u]) i == Some v)
      = KG.get_snoc users u i; KG.get_some users i in
    FStar.Classical.forall_intro aux

let extends_challenge (users:KG.cca_state) (i:nat) (u:KG.user) (ch:KG.challenge)
  : Lemma (requires KG.get users i == Some u)
      (ensures extends users (KG.add_challenge users i u ch))
  = let u' = {u with KG.challenges=L.append u.KG.challenges [ch]} in
    let aux (k:nat) : Lemma
      (match KG.get users k with
       | None -> True
       | Some v ->
         (match KG.get (KG.add_challenge users i u ch) k with
          | Some v' -> v'.KG.seed == v.KG.seed /\
            (forall (j:nat). {:pattern (KG.get v'.KG.challenges j)}
              (match KG.get v.KG.challenges j with
               | None -> True
               | Some c -> KG.get v'.KG.challenges j == Some c))
          | None -> False))
      = KG.get_update users i u' k;
        if k = i then begin
          let aux2 (j:nat) : Lemma
            (match KG.get u.KG.challenges j with
             | None -> True
             | Some c -> KG.get u'.KG.challenges j == Some c)
            = KG.get_snoc u.KG.challenges ch j; KG.get_some u.KG.challenges j in
          FStar.Classical.forall_intro aux2
        end in
    FStar.Classical.forall_intro aux

let refused_snoc (users:KG.cca_state) (u:KG.user) (i ct:nat)
  : Lemma (requires u.KG.challenges == [])
      (ensures refused (L.append users [u]) i ct == refused users i ct)
  = KG.get_snoc users u i; KG.get_some users i

let refused_challenge (users:KG.cca_state) (i:nat) (u:KG.user) (ch:KG.challenge) (k ct:nat)
  : Lemma (requires KG.get users i == Some u)
      (ensures refused (KG.add_challenge users i u ch) k ct ==
        (refused users k ct || (k = i && ch.KG.cct = ct)))
  = let u' = {u with KG.challenges=L.append u.KG.challenges [ch]} in
    KG.get_update users i u' k;
    if k = i then KG.refused_ct_snoc ct u.KG.challenges ch

let find_cons (e:nat & kexp) (t:ktable) (i ct:nat)
  : Lemma (requires Some? (find_challenge i ct t))
      (ensures Some? (find_challenge i ct (e::t)))
  = ()

(* Writing one exponent. *)
let write_fn (s:B.state) (x e:nat) (other:nat) : option nat =
  if other = x then Some e else s.B.exponents other

let write (s:B.state) (x e:nat) : B.state = {s with B.exponents=write_fn s x e}

let write_step (p:C.primitives) (policy:B.policy) (x e:nat) (s:B.state)
  : Lemma (B.step p policy (B.WriteExponent x e) s == D.Return (E.Normal ((),write s x e)))
  = assert (B.step p policy (B.WriteExponent x e) s == D.Return (E.Normal ((),write s x e)))
      by (FStar.Tactics.norm [delta_only [`%B.step; `%write; `%write_fn]; iota; zeta];
          FStar.Tactics.trefl ())

let exps_add (h:R.hybrid) (l:local) (users users':KG.cca_state) (x:nat) (ke:kexp)
  : Lemma (requires extends users users' /\ table_ok h users l.ltable)
      (ensures exps h users' (add l x ke).ltable ==
        write_fn (project h (l,users)) x (real h users' ke))
  = let aux (o:nat) : Lemma (exps h users' (add l x ke).ltable o ==
        write_fn (project h (l,users)) x (real h users' ke) o)
      = if o = x then () else exps_extends h users users' l.ltable o in
    FStar.Classical.forall_intro aux;
    F.abstract_ext #nat #(fun _ -> option nat) (exps h users' (add l x ke).ltable)
      (write_fn (project h (l,users)) x (real h users' ke));
    assert (exps h users' (add l x ke).ltable == (fun (o:nat) -> exps h users' (add l x ke).ltable o))
      by (FStar.Tactics.trefl ());
    assert (write_fn (project h (l,users)) x (real h users' ke) ==
      (fun (o:nat) -> write_fn (project h (l,users)) x (real h users' ke) o))
      by (FStar.Tactics.trefl ())

let project_add (h:R.hybrid) (l:local) (users users':KG.cca_state) (x:nat) (ke:kexp)
  : Lemma (requires extends users users' /\ table_ok h users l.ltable)
      (ensures project h (add l x ke, users') ==
        write (project h (l,users)) x (real h users' ke))
  = exps_add h l users users' x ke;
    assert (project h (add l x ke, users') == PJ.set_exp (exps h users' (add l x ke).ltable) l.lst);
    assert (write (project h (l,users)) x (real h users' ke) ==
      PJ.set_exp (write_fn (project h (l,users)) x (real h users' ke)) l.lst)
