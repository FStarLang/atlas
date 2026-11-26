module Atlas.KeySchedule.ActiveAppHiddenPair

module A = Atlas.KeySchedule.ActiveAppFreshPair
module S = Atlas.KeySchedule.ActiveOutputSlots
module H = TLS.Handles
module F = TLS.OutputFunctionality
module K = TLS.Store
module Sec = TLS.Secrets
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module W = SSProve.Word

type pair = { c:A.client; s:A.server; ck:W.word 256; sk:W.word 256 }
let fill (p:pair) (s:S.slots) = S.put (S.put s p.c true p.ck) p.s true p.sk
let allowed (p:pair) (q:F.request) = match q with | F.Read h -> h <> p.c /\ h <> p.s | _ -> True

// Both slots are already occupied in the reference execution. Reissuing a
// protected handle is allowed and does not replace its originally drawn key.
let occupied (p:pair) (s:S.slots) = Some? (s p.c) /\ Some? (s p.s)
let related (p:pair) (s t:S.slots) =
  occupied p s /\ (forall h. t h == fill p s h)
let compare (#a:Type0) (p:pair) (f g:S.test a S.slots) =
  f E.Win == g E.Win /\ (forall x s t. related p s t ==> f (E.Normal (x,s)) == g (E.Normal (x,t)))

private let put_other (p:pair) (s:S.slots) (t:S.slots{related p s t})
  (h:H.output_handle{h <> p.c /\ h <> p.s}) (hon:bool) (v:Sec.secret) :
  Lemma (related p (S.put s h hon v) (S.put t h hon v)) = ()

private let add (p:pair) (s:S.slots) (t:S.slots{related p s t}) (h:H.output_handle) (hon:bool) (v:Sec.secret)
  (f:S.test unit S.slots) (g:S.test unit S.slots{compare p f g}) :
  Lemma (D.expect (S.add h hon v s) f == D.expect (S.add h hon v t) g) =
  if not (K.acceptable h {K.algorithm=H.algorithm h;value=v}) || Some? (s h) then ()
  else if hon then (
    let d = Sec.uniform (FStar.List.Tot.length v) in
    let score k = g (E.Normal ((),S.put t h true k)) in
    let one k : Lemma (f (E.Normal ((),S.put s h true k)) == score k) = put_other p s t h true k in
    FStar.Classical.forall_intro one;
    D.expect_map_as d (fun k -> E.Normal ((),S.put s h true k)) f score;
    D.expect_map_as d (fun k -> E.Normal ((),S.put t h true k)) g score)
  else put_other p s t h false v

let single (p:pair) (s:S.slots) (t:S.slots{related p s t}) (q:F.request{allowed p q})
  (f:S.test (F.response q) S.slots) (g:S.test (F.response q) S.slots{compare p f g}) :
  Lemma (D.expect (S.step q s) f == D.expect (S.step q t) g) =
  match q with
  | F.Read h -> (match s h with | None | Some _ -> ())
  | F.Chosen h v -> add p s t h false v f g
  | F.Fresh h -> (match H.algorithm h with | None -> () | Some a -> add p s t h true (Sec.zeros (Sec.width a)) f g)

type program (a:Type0) = O.code F.request F.response a
let rec unread (#a:Type0) (p:pair) (code:program a) : Tot prop (decreases code) =
  match code with | O.Ret _ | O.Fail -> True
  | O.Flip l r | O.Choose _ l r -> unread p l /\ unread p r
  | O.Call q k -> allowed p q /\ (forall v. unread p (k v))

let rec run (#a:Type0) (p:pair) (code:program a{unread p code}) (s:S.slots) (t:S.slots{related p s t})
  (f:S.test a S.slots) (g:S.test a S.slots{compare p f g}) :
  Lemma (D.expect (E.run code S.step s) f == D.expect (E.run code S.step t) g) (decreases code) =
  match code with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> run p l s t f g; run p r s t f g
  | O.Call q k ->
    assert (unread p (O.Call q k) == (allowed p q /\ (forall v. unread p (k v)))) by (FStar.Tactics.trefl ());
    let left = S.tail_score S.step q k f in let right = S.tail_score S.step q k g in
    let one (v:F.response q) (s:S.slots) (t:S.slots{related p s t}) :
      Lemma (left (E.Normal (v,s)) == right (E.Normal (v,t))) = run p (k v) s t f g in
    FStar.Classical.forall_intro (fun v -> FStar.Classical.forall_intro (fun s -> FStar.Classical.forall_intro (one v s)));
    S.call S.step q k f s; S.call S.step q k g t; single p s t q left right

module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.Encoding
module N = Atlas.KeySchedule.ActiveHandshake
module U = Atlas.KeySchedule.Entropy
module Swap = Atlas.KeySchedule.EntropyFactor
open FStar.Real

let keys (c:A.client) (s:A.server) (ck sk:C.secret) : pair =
  {c=c;s=s;ck=X.encode ck;sk=X.encode sk}

let score (#a:Type0) (test:a -> A.test) (ck sk:C.secret) (v:E.result (a & S.slots)) =
  match v with | E.Win -> 0.0R | E.Normal (x,_) -> test x {N.client_app=ck;server_app=sk}

let actual (#a:Type0) (test:a -> A.test) (c:A.client) (s:A.server) (v:E.result (a & S.slots)) =
  match v with | E.Win -> 0.0R | E.Normal (x,slots) ->
  match slots c,slots s with | Some client,Some server ->
    if client.K.honest && server.K.honest && FStar.List.Tot.length client.K.value = 256 && FStar.List.Tot.length server.K.value = 256
    then test x {N.client_app=X.decode client.K.value;server_app=X.decode server.K.value} else 0.0R
  | _ -> 0.0R

let fixed_related (#a:Type0) (c:A.client) (s:A.server) (ck sk:C.secret) (code:program a{unread (keys c s ck sk) code})
  (slots:S.slots) (t:S.slots{related (keys c s ck sk) slots t}) (test:a -> A.test) :
  Lemma (D.expect (E.run code S.step t) (actual test c s) == D.expect (E.run code S.step slots) (score test ck sk)) =
  let p = keys c s ck sk in X.decode_encode ck; X.decode_encode sk;
  let one (x:a) (st:S.slots) (t:S.slots{related p st t}) :
    Lemma (score test ck sk (E.Normal (x,st)) == actual test c s (E.Normal (x,t))) =
    assert (t c == Some {K.value=p.ck;honest=true} /\ t s == Some {K.value=p.sk;honest=true}) in
  FStar.Classical.forall_intro (fun x -> FStar.Classical.forall_intro (fun st -> FStar.Classical.forall_intro (one x st)));
  run p code slots t (score test ck sk) (actual test c s)

let fixed (#a:Type0) (c:A.client) (s:A.server) (ck sk:C.secret) (code:program a{unread (keys c s ck sk) code})
  (slots:S.slots{Some? (slots c) /\ Some? (slots s)}) (test:a -> A.test) :
  Lemma (let p = keys c s ck sk in
    D.expect (E.run code S.step (fill p slots)) (actual test c s) == D.expect (E.run code S.step slots) (score test ck sk)) =
  fixed_related c s ck sk code slots (fill (keys c s ck sk) slots) test

let later (#a:Type0) (test:a -> A.test) (v:E.result (a & S.slots)) =
  match v with | E.Win -> 0.0R | E.Normal (x,_) -> A.uniform (test x)

let earlier (#a:Type0) (code:program a) (slots:S.slots) (c:A.client) (s:A.server) (test:a -> A.test) (ck sk:C.secret) =
  D.expect (E.run code S.step (fill (keys c s ck sk) slots)) (actual test c s)

let issued (#a:Type0) (code:program a) (slots:S.slots) (c:A.client) (s:A.server) (test:a -> A.test) (ck:C.secret) =
  D.expect (U.sample 32) (earlier code slots c s test ck)

private let swap_as (#a #b:Type0) (d:D.dist a) (e:D.dist b) (f:a -> b -> Tot real) (l:a -> Tot real) (r:b -> Tot real) :
  Lemma (requires (forall x. l x == D.expect e (f x)) /\ (forall y. r y == D.expect d (fun x -> f x y)))
    (ensures D.expect d l == D.expect e r) =
  D.expect_ext d l (fun x -> D.expect e (f x));
  Swap.exchange d e f;
  D.expect_ext e (fun y -> D.expect d (fun x -> f x y)) r

let inner (#a:Type0) (test:a -> A.test) (ck:C.secret) (v:E.result (a & S.slots)) =
  D.expect (U.sample 32) (fun sk -> score test ck sk v)

let deferred (#a:Type0) (c:A.client) (s:A.server) (code:program a{forall ck sk. unread (keys c s ck sk) code})
  (slots:S.slots{Some? (slots c) /\ Some? (slots s)}) (test:a -> A.test) :
  Lemma (let d = U.sample 32 in
    D.expect d (issued code slots c s test) ==
    D.expect (E.run code S.step slots) (later test)) =
  let d = U.sample 32 in let trace = E.run code S.step slots in
  let one ck : Lemma (D.expect d (earlier code slots c s test ck) == D.expect trace (inner test ck)) =
    FStar.Classical.forall_intro (fun sk -> fixed c s ck sk code slots test);
    swap_as d trace (score test ck) (earlier code slots c s test ck) (inner test ck) in
  let last (v:E.result (a & S.slots)) : Lemma (D.expect d (fun ck -> inner test ck v) == later test v) =
    match v with | E.Win ->
      Swap.constant d 0.0R;
      let zero ck : Lemma (inner test ck v == 0.0R) =
        D.expect_ext d (fun sk -> score test ck sk v) (fun _ -> 0.0R) in
      FStar.Classical.forall_intro zero;
      D.expect_ext d (fun ck -> inner test ck v) (fun _ -> 0.0R)
    | E.Normal (x,_) ->
      let each ck : Lemma (inner test ck v == A.outer (test x) ck) =
        D.expect_ext d (fun sk -> score test ck sk v) (A.right (test x) ck) in
      FStar.Classical.forall_intro each; D.expect_ext d (fun ck -> inner test ck v) (A.outer (test x)) in
  FStar.Classical.forall_intro one; FStar.Classical.forall_intro last;
  swap_as d trace (inner test) (issued code slots c s test) (later test)
