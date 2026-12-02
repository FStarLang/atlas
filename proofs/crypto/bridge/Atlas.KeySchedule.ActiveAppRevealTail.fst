module Atlas.KeySchedule.ActiveAppRevealTail

// The Core challenge tail with reveals. After the prefix names a nominee
// pair (c,s) and a list of tickets (other sessions with their application
// addresses), the tail reads every ticket's two addresses and the nominee's
// two addresses, rebuilds the native reveal function from the ticket keys,
// and runs the distinguisher on the nominee pair (or a uniform pair). Any
// absent, dishonest or malformed answer scores zero. The tail's value from
// any store whose reads do not change it is exactly the sealed-reveal score.

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module A = Atlas.KeySchedule.Adaptive
module K = TLS.Store
module Core = TLS.Core
module H = TLS.Handles
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module Q = SSProve.QueryBound
module X = Atlas.KeySchedule.Encoding
module C = TLS13.Crypto.Spec
module U = Atlas.KeySchedule.Entropy
module Pair = Atlas.KeySchedule.ActiveAppFreshPair
module SS = Atlas.KeySchedule.ActiveAppSealedSecrecy
module SR = Atlas.KeySchedule.ActiveAppSealedReveal
module Inst = Atlas.KeySchedule.ActiveAppInstall
module Filter = Atlas.KeySchedule.TerminalFilter
module FE = FStar.FunctionalExtensionality
module L = FStar.List.Tot

type ticket = N.sid & Pair.client & Pair.server
type target = N.history & N.sid & Pair.client & Pair.server & list ticket

let value (x:A.answer) : option C.secret =
  if snd x && L.length (fst x).K.value = 256 then Some (X.decode (fst x).K.value) else None

let opt_value (o:option A.answer) : option C.secret = match o with Some x -> value x | None -> None

let rec flat (rs:list ticket) : list Inst.app_handle =
  match rs with [] -> [] | (_,c,s)::t -> c::s::flat t

let rec pairs (rs:list ticket) (ws:list (option C.secret)) : Tot (option (list (N.sid & N.app_keys))) (decreases rs) =
  match rs,ws with
  | [],[] -> Some []
  | (j,_,_)::t,Some a::Some b::w -> (match pairs t w with
    | Some l -> Some ((j,{N.client_app=a;N.server_app=b})::l) | None -> None)
  | _ -> None

let rec find (l:list (N.sid & N.app_keys)) (j:N.sid) : option N.app_keys =
  match l with [] -> None | (k,ks)::t -> if k = j then Some ks else find t j

let rebuild (l:list (N.sid & N.app_keys)) : N.reveals = FE.on_dom N.sid (find l)

let wf (cap:nat) (c:Pair.client) (s:Pair.server) (rs:list ticket) : bool =
  L.length rs <= cap && L.for_all (SR.apart c s) (flat rs)

let zero : Pair.test = fun _ -> 0.0R

let rtest (a:N.adversary) (h:N.history) (i:N.sid) (rs:list ticket) : SR.rtest =
  fun ws -> match pairs rs ws with Some l -> Pair.observe a h i (rebuild l) | None -> zero

// The Core program.
let respond (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (rs:list ticket)
  (vs:list A.answer) (x y:A.answer) : D.dist bool =
  match value x,value y,pairs rs (L.map value vs) with
  | Some ck,Some sk,Some l -> let rv = rebuild l in
    if random then N.random_pair a.distinguish h i rv
    else a.distinguish h i rv (Some {N.client_app=ck;N.server_app=sk})
  | _ -> D.Abort

let last (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (rs:list ticket) (vs:list A.answer) (x:A.answer)
  (y:A.answer) : A.code = O.sample (respond a random h i rs vs x y)

let second (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (s:Pair.server) (rs:list ticket)
  (vs:list A.answer) (x:A.answer) : A.code = O.Call (Core.GetOutput s) (last a random h i rs vs x)

let finale (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (c:Pair.client) (s:Pair.server)
  (rs:list ticket) (vs:list A.answer) : A.code = O.Call (Core.GetOutput c) (second a random h i s rs vs)

let cons_k (k:list A.answer -> A.code) (x:A.answer) (xs:list A.answer) : A.code = k (x::xs)

let rec reads (os:list Inst.app_handle) (k:list A.answer -> A.code) : Tot A.code (decreases os) =
  match os with
  | [] -> k []
  | o::t -> O.Call (Core.GetOutput o) (fun (x:A.answer) -> reads t (cons_k k x))

let tail (a:N.adversary) (cap:nat) (random:bool) (v:option target) : A.code =
  match v with
  | None -> O.Ret false
  | Some (h,i,c,s,rs) -> if wf cap c s rs then reads (flat rs) (finale a random h i c s rs) else O.Ret false

// Query budget.
let rec flat_length (rs:list ticket) : Lemma (L.length (flat rs) == 2 * L.length rs) =
  match rs with [] -> () | _::t -> flat_length t

let rec reads_bounded (os:list Inst.app_handle) (k:list A.answer -> A.code) (n:nat) :
  Lemma (requires forall xs. Q.bounded (k xs) n) (ensures Q.bounded (reads os k) (L.length os + n)) (decreases os) =
  match os with
  | [] -> ()
  | o::t ->
    let each (x:A.answer) : Lemma (Q.bounded (reads t (cons_k k x)) (L.length t + n)) = reads_bounded t (cons_k k x) n in
    FStar.Classical.forall_intro each;
    Q.call #Core.request #bool #Core.response (Core.GetOutput o) (fun (x:A.answer) -> reads t (cons_k k x)) (L.length t + n)

let finale_bounded (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (c:Pair.client) (s:Pair.server)
  (rs:list ticket) (vs:list A.answer) : Lemma (Q.bounded (finale a random h i c s rs vs) 2) =
  FStar.Classical.forall_intro_2 (fun x y -> Atlas.KeySchedule.ActiveTrafficFinished.no_calls
    #Core.request #Core.response (respond a random h i rs vs x y));
  FStar.Classical.forall_intro (fun x -> Q.call #Core.request #bool #Core.response (Core.GetOutput s) (last a random h i rs vs x) 0);
  Q.call #Core.request #bool #Core.response (Core.GetOutput c) (second a random h i s rs vs) 1

let tail_bounded (a:N.adversary) (cap:nat) (random:bool) (v:option target) :
  Lemma (Q.bounded (tail a cap random v) (2 + 2 * cap)) =
  match v with
  | None -> ()
  | Some (h,i,c,s,rs) -> if wf cap c s rs then (
    FStar.Classical.forall_intro (finale_bounded a random h i c s rs);
    reads_bounded (flat rs) (finale a random h i c s rs) 2; flat_length rs;
    Q.monotone (reads (flat rs) (finale a random h i c s rs)) (L.length (flat rs) + 2) (2 + 2 * cap))

// Running against a store whose reads either abort or answer in place.
let read_spec (#t:Type0) (step:E.handler Core.request Core.response t) (st:t) (o:H.output_handle) (r:option A.answer) : prop =
  match r with
  | None -> step (Core.GetOutput o) st == D.Abort
  | Some v -> step (Core.GetOutput o) st == D.Return (E.Normal (v,st))

let vread (rd:H.output_handle -> option A.answer) (o:H.output_handle) : option C.secret = opt_value (rd o)

let rec all (l:list (option A.answer)) : option (list A.answer) =
  match l with [] -> Some [] | None::_ -> None
  | Some x::t -> (match all t with Some xs -> Some (x::xs) | None -> None)

let prob (#t:Type0) (code:A.code) (step:E.handler Core.request Core.response t) (st:t) =
  D.probability (E.run code step st) (E.resolve false)

private let run_call (#t:Type0) (step:E.handler Core.request Core.response t) (st:t) (h:H.output_handle)
  (k:A.answer -> A.code) :
  Lemma (E.run (O.Call (Core.GetOutput h) k) step st ==
    E.bind (step (Core.GetOutput h) st) (fun vs -> E.run (k (fst vs)) step (snd vs))) =
  assert (E.run (O.Call (Core.GetOutput h) k) step st ==
    E.bind (step (Core.GetOutput h) st) (fun vs -> E.run (k (fst vs)) step (snd vs))) by (FStar.Tactics.trefl ())

let read_one (#t:Type0) (step:E.handler Core.request Core.response t) (st:t) (o:H.output_handle)
  (r:option A.answer{read_spec step st o r}) (k:A.answer -> A.code) :
  Lemma (prob (O.Call (Core.GetOutput o) k) step st == (match r with Some v -> prob (k v) step st | None -> 0.0R)) =
  run_call step st o k

let rec run_reads (#t:Type0) (step:E.handler Core.request Core.response t) (st:t) (os:list Inst.app_handle)
  (k:list A.answer -> A.code) (rd:H.output_handle -> option A.answer) :
  Lemma (requires forall o. L.mem o os ==> read_spec step st o (rd o))
    (ensures prob (reads os k) step st == (match all (L.map rd os) with Some xs -> prob (k xs) step st | None -> 0.0R))
    (decreases os) =
  match os with
  | [] -> ()
  | o::rest ->
    read_one step st o (rd o) (fun (x:A.answer) -> reads rest (cons_k k x));
    match rd o with
    | None -> ()
    | Some v -> run_reads step st rest (cons_k k v) rd

let rec all_values (os:list Inst.app_handle) (rd:H.output_handle -> option A.answer) (vs:list A.answer) :
  Lemma (requires all (L.map rd os) == Some vs)
    (ensures L.map value vs == L.map (vread rd) os) (decreases os) =
  match os with
  | [] -> ()
  | o::t -> (match rd o with Some x -> let Some xs = all (L.map rd t) in all_values t rd xs)

let rec missing (os:list Inst.app_handle) (rd:H.output_handle -> option A.answer) :
  Lemma (requires all (L.map rd os) == None) (ensures L.mem None (L.map (vread rd) os)) (decreases os) =
  match os with
  | [] -> ()
  | o::t -> (match rd o with None -> () | Some _ -> missing t rd)

let rec pairs_total (rs:list ticket) (ws:list (option C.secret)) :
  Lemma (requires L.mem None ws) (ensures pairs rs ws == None) (decreases rs) =
  match rs,ws with
  | (j,_,_)::t,Some a::Some b::w -> pairs_total t w
  | _ -> ()

let uniform_zero () : Lemma (Pair.uniform zero == 0.0R) =
  let inner (ck:C.secret) : Lemma (Pair.outer zero ck == 0.0R) =
    D.expect_scale (U.sample 32) 0.0R (fun _ -> 1.0R);
    D.expect_ext (U.sample 32) (Pair.right zero ck) (fun x -> 0.0R *. (fun _ -> 1.0R) x) in
  FStar.Classical.forall_intro inner;
  D.expect_scale (U.sample 32) 0.0R (fun _ -> 1.0R);
  D.expect_ext (U.sample 32) (Pair.outer zero) (fun x -> 0.0R *. (fun _ -> 1.0R) x)

let rcore (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (rs:list ticket) (ws:list (option C.secret))
  (vc vs:option C.secret) : real =
  SS.sobs random (rtest a h i rs ws) vc vs

private let respond_value (a:N.adversary) (random:bool) (h:N.history) (i:N.sid) (rs:list ticket)
  (vs:list A.answer) (x y:A.answer) :
  Lemma (Filter.win (respond a random h i rs vs x y) == rcore a random h i rs (L.map value vs) (value x) (value y)) =
  match value x,value y,pairs rs (L.map value vs) with
  | Some ck,Some sk,Some l -> if random then Pair.random_test a h i (rebuild l)
  | Some _,Some _,None -> uniform_zero ()
  | _ -> ()

private let sampled (#t:Type0) (d:D.dist bool) (step:E.handler Core.request Core.response t) (st:t) :
  Lemma (prob (O.sample d) step st == Filter.win d) =
  E.run_sample d step st (D.indicator (E.resolve false));
  D.expect_ext d (fun b -> D.indicator (E.resolve false) (E.Normal (b,st))) (D.indicator Filter.accepts)

// The tail's value. Each read handle answers per `rd`, without changing
// the state; the value is the sealed-reveal score of the decoded answers.
let scored (#t:Type0) (step:E.handler Core.request Core.response t) (st:t) (rd:H.output_handle -> option A.answer)
  (a:N.adversary) (cap:nat) (random:bool) (h:N.history) (i:N.sid) (c:Pair.client) (s:Pair.server) (rs:list ticket) :
  Lemma (requires forall o. (o == c \/ o == s \/ L.mem o (flat rs)) ==> read_spec step st o (rd o))
    (ensures prob (tail a cap random (Some (h,i,c,s,rs))) step st ==
      (if wf cap c s rs then rcore a random h i rs (L.map (vread rd) (flat rs)) (opt_value (rd c)) (opt_value (rd s))
       else 0.0R)) =
  if wf cap c s rs then (
    let os = flat rs in let ws = L.map (vread rd) os in
    run_reads step st os (finale a random h i c s rs) rd;
    match all (L.map rd os) with
    | None -> missing os rd; pairs_total rs ws; uniform_zero ()
    | Some vs ->
      all_values os rd vs;
      read_one step st c (rd c) (second a random h i s rs vs);
      match rd c with
      | None -> ()
      | Some x ->
        read_one step st s (rd s) (last a random h i rs vs x);
        match rd s with
        | None -> ()
        | Some y -> sampled (respond a random h i rs vs x y) step st; respond_value a random h i rs vs x y)

// Under the well-formedness check, stripping the nominee's addresses is
// the identity.
let rec strip_apart (c:Pair.client) (s:Pair.server) (os:list Inst.app_handle) :
  Lemma (requires L.for_all (SR.apart c s) os) (ensures SR.strip c s os == os) =
  match os with [] -> () | _::t -> strip_apart c s t
