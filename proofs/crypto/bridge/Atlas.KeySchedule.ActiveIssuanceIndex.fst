module Atlas.KeySchedule.ActiveIssuanceIndex

open FStar.Real
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Cut = Atlas.KeySchedule.ActiveFirstIssuance
module F = TLS.OutputFunctionality
module I = Atlas.KeySchedule.ActiveFinishedInstall
module H = TLS.Handles
module L = TLS.Log

// Zero based, counting output-store calls, not coins or scheduler quanta.
// The handle and continuation at the chosen index may depend on all earlier replies.
noeq type boundary (a:Type0) =
  | End : a -> boundary a
  | At : q:F.request -> (F.response q -> Cut.program a) -> boundary a

private let pred (i:nat) : nat = if i = 0 then 0 else i-1

let rec before (#a:Type0) (i:nat) (p:Cut.program a) (s:F.state)
  : Tot (D.dist (E.result (boundary a & F.state))) (decreases p) =
  match p with
  | O.Ret v -> D.Return (E.Normal (End v,s))
  | O.Fail -> D.Abort
  | O.Flip l r -> D.Choice (before i l s) (before i r s)
  | O.Choose w l r -> D.Weighted w (before i l s) (before i r s)
  | O.Call q k -> if i = 0 then D.Return (E.Normal (At q k,s))
    else E.bind (F.step q s) (fun rs -> before (pred i) (k (fst rs)) (snd rs))

let continue_ (#a:Type0) (b:boundary a) : Cut.program a =
  match b with | End v -> O.Ret v | At q k -> O.Call q k

let after (#a:Type0) (test:E.result (a & F.state) -> Tot real) (v:E.result (boundary a & F.state)) =
  match v with | E.Win -> test E.Win | E.Normal (b,s) -> D.expect (E.run (continue_ b) F.step s) test

let observe_call (#a:Type0) (q:F.request) (k:F.response q -> Cut.program a)
  (test:E.result (a & F.state) -> Tot real) (v:E.result (F.response q & F.state)) =
  match v with | E.Win -> test E.Win | E.Normal (r,s) -> D.expect (E.run (k r) F.step s) test

let call (#a:Type0) (q:F.request) (k:F.response q -> Cut.program a) (s:F.state)
  (test:E.result (a & F.state) -> Tot real) (p:Cut.program a{p == O.Call q k})
  : Lemma (D.expect (E.run p F.step s) test == D.expect (F.step q s) (observe_call q k test)) =
  let next (rs:F.response q & F.state) = E.run (k (fst rs)) F.step (snd rs) in
  assert (E.run (O.Call q k) F.step s == E.bind (F.step q s)
    (fun rs -> E.run (k (fst rs)) F.step (snd rs))) by (FStar.Tactics.trefl ());
  E.expect_bind (F.step q s) next test;
  D.expect_ext (F.step q s) (fun v -> match v with | E.Win -> test E.Win | E.Normal rs -> D.expect (next rs) test)
    (observe_call q k test)

let rec exact (#a:Type0) (p:Cut.program a) (i:nat) (s:F.state) (test:E.result (a & F.state) -> Tot real)
  : Lemma (D.expect (E.run p F.step s) test == D.expect (before i p s) (after test)) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> exact l i s test; exact r i s test
  | O.Call q k ->
    assert (before i (O.Call q k) s == (if i = 0 then D.Return (E.Normal (At q k,s))
      else E.bind (F.step q s) (fun rs -> before (pred i) (k (fst rs)) (snd rs)))) by (FStar.Tactics.trefl ());
    if i = 0 then () else (
      let next (rs:F.response q & F.state) = before (pred i) (k (fst rs)) (snd rs) in
      let obs (v:E.result (F.response q & F.state)) =
        match v with | E.Win -> test E.Win | E.Normal rs -> D.expect (next rs) (after test) in
      let one (v:E.result (F.response q & F.state)) : Lemma (observe_call q k test v == obs v) =
        match v with | E.Win -> () | E.Normal (r,st) -> exact (k r) (pred i) st test in
      FStar.Classical.forall_intro one;
      call q k s test p;
      D.expect_ext (F.step q s) (observe_call q k test) obs;
      E.expect_bind (F.step q s) next (after test);
      D.expect_ext (F.step q s) obs (fun v -> match v with
        | E.Win -> after test E.Win | E.Normal rs -> D.expect (next rs) (after test)))

let fresh (h:H.output_handle) (s:F.state) =
  H.name_of h = TLS.Types.SHT && H.algorithm h = Some TLS.Types.SHA256 && H.level h = 0 &&
  None? (L.query h (s (H.name_of h)).log)

module T = Atlas.KeySchedule.ActiveTrafficFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module M = Atlas.KeySchedule.ActiveFinished
module Q = SSProve.QueryBound
module C = TLS13.Crypto.Spec

type router (a:Type0) (alg:C.aead_alg) (q:nat) = h:I.handle -> (unit -> Cut.program a) -> F.state ->
  ctx:T.context alg{forall key iv. Q.bounded (ctx key iv) q}

let charge (#a:Type0) (#alg:C.aead_alg) (#q:nat) (x:T.expand alg) (mac:M.mac) (route:router a alg q)
  (v:E.result (boundary a & F.state)) =
  match v with
  | E.Normal (At (F.Fresh h) k,s) -> if fresh h s then I.generate h (I.success x mac (route h k s)) s else 0.0R
  | _ -> 0.0R

let per_index (#a:Type0) (alg:C.aead_alg) (p:Cut.program a) (i:nat) (s:F.state)
  (x:T.expand alg{forall k l. x k l == T.native alg k l}) (prf:P.hash{P.realizes prf}) (mac:M.mac{M.realizes mac})
  (q:nat) (route:router a alg q) (eps_label eps_mac:real{0.0R <=. eps_label /\ 0.0R <=. eps_mac})
  : Lemma (requires P.prf prf 3 eps_label /\ M.prf mac (q+1) eps_mac)
    (ensures D.expect (before i p s) (charge x mac route) <=.
      eps_label +. of_int q *. (eps_mac +. M.point)) =
  let cost = eps_label +. of_int q *. (eps_mac +. M.point) in
  SSProve.Word.point_mass_bounds 256;
  let d = before i p s in
  let one (v:E.result (boundary a & F.state)) : Lemma (charge x mac route v <=. cost) =
    match v with
    | E.Normal (At (F.Fresh h) k,st) ->
      if fresh h st then I.security alg h st x prf mac q (route h k st) eps_label eps_mac
    | _ -> () in
  FStar.Classical.forall_intro one;
  D.supported_all d (fun v -> charge x mac route v <=. cost);
  D.expect_mono d (charge x mac route) (fun _ -> cost);
  Atlas.KeySchedule.ActivePrefixFinished.upper d cost

type ordinal (n:nat) = i:nat{i < n}
type report (n:nat) = option (ordinal n & I.handle)

let hit (#n:nat) (i:nat) (v:E.result (report n & F.state)) =
  match v with | E.Normal (Some (j,_),_) -> i = j | _ -> false

let below (#n:nat) (i:nat) (v:E.result (report n & F.state)) =
  match v with | E.Normal (Some (j,_),_) -> j < i | _ -> false

// Routing is a local comparison on reached prefix states. It must also
// exclude reports attributed to a repeated or chosen issuance at that index.
let routed (#n #q:nat) (#alg:C.aead_alg) (p:Cut.program (report n)) (s:F.state)
  (x:T.expand alg) (mac:M.mac) (route:nat -> router (report n) alg q) (i:nat) =
  D.supported (before i p s) (fun v -> after (D.indicator (hit #n i)) v <=. charge x mac (route i) v)

#push-options "--fuel 1 --ifuel 1"
private let rec bound (#n:nat) (d:D.dist (E.result (report n & F.state))) (c:real) (j:nat{j <= n})
  (each:(i:ordinal n -> Lemma (D.probability d (hit i) <=. c)))
  : Lemma (D.probability d (below j) <=. of_int j *. c) (decreases j) =
    if j = 0 then (
      let zero (v:E.result (report n & F.state)) : Lemma (D.indicator (below j) v <=. 0.0R) =
        match v with | E.Normal (Some (k,_),_) -> assert (k >= 0)
        | E.Normal (None,_) | E.Win -> () in
      FStar.Classical.forall_intro zero;
      D.supported_all d (fun v -> D.indicator (below j) v <=. 0.0R);
      D.expect_mono d (D.indicator (below j)) (fun _ -> 0.0R);
      Atlas.KeySchedule.ActivePrefixFinished.upper d 0.0R)
    else (
      let i = j-1 in
      bound d c i each;
      let b = D.indicator (below #n i) in let h = D.indicator (hit #n i) in
      let law (v:E.result (report n & F.state)) : Lemma (D.indicator (below j) v == b v +. h v) =
        match v with | E.Normal (Some (k,_),_) -> if k = i then () else ()
        | E.Win | E.Normal (None,_) -> () in
      FStar.Classical.forall_intro law;
      D.expect_ext d (D.indicator (below j)) (fun v -> b v +. h v);
      D.expect_add d b h;
      each i;
      assert (of_int j == of_int i +. 1.0R))

let security (#n:nat) (alg:C.aead_alg) (p:Cut.program (report n)) (s:F.state)
  (x:T.expand alg{forall k l. x k l == T.native alg k l}) (prf:P.hash{P.realizes prf}) (mac:M.mac{M.realizes mac})
  (q:nat) (route:nat -> router (report n) alg q)
  (eps_label eps_mac:real{0.0R <=. eps_label /\ 0.0R <=. eps_mac})
  : Lemma (requires P.prf prf 3 eps_label /\ M.prf mac (q+1) eps_mac /\
      (forall (i:ordinal n). routed p s x mac route i))
    (ensures D.probability (E.run p F.step s) (below n) <=.
      of_int n *. (eps_label +. of_int q *. (eps_mac +. M.point))) =
  let d = E.run p F.step s in
  let c = eps_label +. of_int q *. (eps_mac +. M.point) in
  let each (i:ordinal n) : Lemma (D.probability d (hit i) <=. c) =
    exact p i s (D.indicator (hit #n i));
    assert (routed p s x mac route i);
    D.expect_mono (before i p s) (after (D.indicator (hit #n i))) (charge x mac (route i));
    per_index alg p i s x prf mac q (route i) eps_label eps_mac in
  bound d c n each
#pop-options
