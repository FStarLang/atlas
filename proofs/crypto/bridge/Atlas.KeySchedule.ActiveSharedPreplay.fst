module Atlas.KeySchedule.ActiveSharedPreplay

open FStar.Real
module D = SSProve.Distribution
module E = SSProve.Stopped
module Core = TLS.Core
module H = TLS.Handles
module B = TLS.Components
module Log = TLS.Log
module L = FStar.List.Tot
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module Exec = Atlas.KeySchedule.DHExecution
module A = Atlas.KeySchedule.Plan
module Ent = Atlas.KeySchedule.Entropy
module S = Atlas.KeySchedule.ActiveSharedSchedule

// Sample the new share *after* fixing the entire current shared store.
// Include both orientations: DH handles sort their public endpoints.
let rec shares (es:list (Log.entry TLS.Types.DH)) : Tot (list nat) (decreases es) =
  match es with | [] -> [] | e::tl ->
    match e.source with | H.DiffieHellman a b -> a::b::shares tl | _ -> shares tl

let rec absent (es:list (Log.entry TLS.Types.DH)) (x y:nat) :
  Lemma (requires not (L.mem y (shares es)))
    (ensures Log.lookup (H.dh_handle x y) es == None) (decreases es) =
  match es with | [] -> () | e::tl ->
    (match e.source with | H.DiffieHellman a b -> if x <= y then () else () | _ -> ());
    absent tl x y

let prior (s:B.state) = shares (s.stores TLS.Types.DH).log.entries
let event (z:E.result (nat & B.state)) =
  match z with | E.Win -> false | E.Normal (y,next) -> L.mem y (prior next)

let fresh (z:E.result (nat & B.state)) (x:nat) :
  Lemma (requires not (event z))
    (ensures (match z with | E.Win -> True | E.Normal (y,next) -> None? (S.target next (H.dh_handle x y)))) =
  match z with | E.Win -> () | E.Normal (y,next) -> absent (next.stores TLS.Types.DH).log.entries x y

let hits (#a:Type0) (public:a -> nat) (xs:list nat) (v:a) = L.mem (public v) xs
let point (#a:Type0) (public:a -> nat) (x:nat) (v:a) = public v = x

let rec charge (#a:Type0) (d:D.dist a) (public:a -> nat) (xs:list nat) : Tot real (decreases xs) =
  match xs with | [] -> 0.0R | x::tl -> D.probability d (point public x) +. charge d public tl

private let rec miss (#a:Type0) (d:D.dist a) (public:a -> nat) :
  Lemma (D.probability d (hits public []) == 0.0R) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> miss l public; miss r public | _ -> ()

let rec bound (#a:Type0) (d:D.dist a) (public:a -> nat) (xs:list nat) :
  Lemma (D.probability d (hits public xs) <=. charge d public xs) (decreases xs) =
  match xs as ys returns squash (D.probability d (hits public ys) <=. charge d public ys) with
  | [] -> assert (charge d public [] == 0.0R); miss d public
  | x::tl ->
    assert (charge d public (x::tl) == D.probability d (point public x) +. charge d public tl)
      by (FStar.Tactics.trefl ());
    D.supported_all d (fun v -> D.indicator (hits public (x::tl)) v <=.
      D.indicator (point public x) v +. D.indicator (hits public tl) v);
    D.expect_mono d (D.indicator (hits public (x::tl)))
      (fun v -> D.indicator (point public x) v +. D.indicator (hits public tl) v);
    D.expect_add d (D.indicator (point public x)) (D.indicator (hits public tl)); bound d public tl

let public (f:X.functions) (v:TLS13.Crypto.Spec.x25519_private) = DH.encode (f.public v)
let generated (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions) (s:B.state) : D.dist (E.result (nat & B.state)) =
  A.checked_handler p parse (DH.completion f) (Core.Generate DH.group_id) s
let observe (z:E.result (nat & B.state)) = D.indicator event z
let score (f:X.functions) (s:B.state) (v:TLS13.Crypto.Spec.x25519_private) =
  observe (E.Normal (DH.encode (f.public v),Exec.written f v s))

private let law (p:TLS.Crypto.primitives) (f:X.functions) (s:B.state) :
  Lemma (D.expect (E.run (Core.generate (DH.completion f) DH.group_id) (B.step p Core.real_policy) s) observe ==
    D.expect #TLS13.Crypto.Spec.x25519_private (Ent.sample 32) (score f s)) =
  assert (D.expect (E.run (Core.generate (DH.completion f) DH.group_id) (B.step p Core.real_policy) s) observe ==
    D.expect #TLS13.Crypto.Spec.x25519_private (Ent.sample 32) (score f s)) by
    (FStar.Tactics.norm [delta_only [`%score]];
     FStar.Tactics.apply_lemma (quote (Exec.generate p Core.real_policy f s observe)))

let exposure (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions) (s:B.state) :
  Lemma (D.probability (generated p parse f s) event ==
           D.probability #TLS13.Crypto.Spec.x25519_private (Ent.sample 32) (hits (public f) (prior s)) /\
         D.probability (generated p parse f s) event <=. charge #TLS13.Crypto.Spec.x25519_private (Ent.sample 32) (public f) (prior s)) =
  E.run_invoke (Core.Generate DH.group_id) (A.handler p (DH.completion f)) s;
  assert (generated p parse f s == E.run (Core.generate (DH.completion f) DH.group_id) (B.step p Core.real_policy) s);
  law p f s;
  D.expect_ext (generated p parse f s) observe (D.indicator event);
  D.expect_ext #TLS13.Crypto.Spec.x25519_private (Ent.sample 32) (score f s) (D.indicator (hits (public f) (prior s)));
  bound #TLS13.Crypto.Spec.x25519_private (Ent.sample 32) (public f) (prior s)

module O = SSProve.Oracle
let issue (#a:Type0) (_:a) : O.code Core.request Core.response nat = O.invoke (Core.Generate DH.group_id)
let cost (#a:Type0) (f:X.functions) (z:E.result (a & B.state)) =
  match z with | E.Win -> 0.0R | E.Normal (_,s) ->
    charge #TLS13.Crypto.Spec.x25519_private (Ent.sample 32) (public f) (prior s)

// Average over the *actual* pre-generation state, including aborting or
// stopped prefixes. No independence of the prefix and a later nomination.
let after_prefix (#a:Type0) (p:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (s:B.state) (prefix:O.code Core.request Core.response a) :
  Lemma (let step = A.checked_handler p parse (DH.completion f) in
    D.probability (E.run (O.bind prefix issue) step s) event <=.
      D.expect (E.run prefix step s) (cost f)) =
  let step = A.checked_handler p parse (DH.completion f) in
  let dist = E.run prefix step s in let k (v:a & B.state) = E.run (issue (fst v)) step (snd v) in
  let row z = match z with | E.Win -> observe E.Win | E.Normal v -> D.expect (k v) observe in
  let one (z:E.result (a & B.state)) : Lemma (row z <=. cost f z) =
    match z with | E.Win -> () | E.Normal (value,db) ->
      E.run_invoke (Core.Generate DH.group_id) step db;
      assert (k (value,db) == generated p parse f db);
      D.expect_ext (generated p parse f db) observe (D.indicator event);
      exposure p parse f db in
  FStar.Classical.forall_intro one; D.supported_all dist (fun z -> row z <=. cost f z);
  D.expect_mono dist row (cost f);
  E.run_bind prefix issue step s observe;
  E.expect_bind dist k observe;
  D.expect_ext (E.run (O.bind prefix issue) step s) observe (D.indicator event)
