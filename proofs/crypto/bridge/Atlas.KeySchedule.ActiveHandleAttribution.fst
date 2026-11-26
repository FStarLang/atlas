module Atlas.KeySchedule.ActiveHandleAttribution

module A = Atlas.KeySchedule.ActiveIssuanceIndex
module Cut = Atlas.KeySchedule.ActiveFirstIssuance
module I = Atlas.KeySchedule.ActiveFinishedInstall
module H = TLS.Handles
module F = TLS.OutputFunctionality
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Q = SSProve.QueryBound
module C = TLS13.Crypto.Spec
module T = Atlas.KeySchedule.ActiveTrafficFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module M = Atlas.KeySchedule.ActiveFinished
open FStar.Real

type origin (n:nat) = | Missing | Honest : A.ordinal n -> origin n | Supplied : A.ordinal n -> origin n
type book (n:nat) = H.output_handle -> origin n
type receipt (n:nat) = option (I.handle & origin n)

let empty (#n:nat) : book n = fun _ -> Missing

let update (#n:nat) (i:A.ordinal n) (b:book n) (q:F.request) (h:H.output_handle) : origin n =
  match b h with
  | Missing -> (match q with | F.Fresh t -> if t = h then Honest i else Missing
    | F.Chosen t _ -> if t = h then Supplied i else Missing | F.Read _ -> Missing)
  | previous -> previous

let answer (#n:nat) (b:book n) (v:option I.handle) : receipt n =
  match v with | None -> None | Some h -> Some (h,b h)

let erase (#n:nat) (v:receipt n) = match v with | None -> None | Some (h,_) -> Some h
let honest (#n:nat) (v:receipt n) : A.report n =
  match v with | Some (h,Honest i) -> Some (i,h) | _ -> None

// Pure observer: the originating store program sees exactly its original
// responses. No helper call to Read, including on an unissued handle.
let rec audit (#n:nat) (i:nat{i <= n}) (b:book n)
  (p:Cut.program (option I.handle){Q.bounded p (n-i)})
  : Tot (Cut.program (receipt n)) (decreases p) =
  match p with
  | O.Ret v -> O.Ret (answer b v)
  | O.Fail -> O.Fail
  | O.Flip l r -> O.Flip (audit i b l) (audit i b r)
  | O.Choose w l r -> O.Choose w (audit i b l) (audit i b r)
  | O.Call q k -> O.Call q (fun v -> audit (i+1) (update i b q) (k v))

let unmark (#n:nat) (v:E.result (receipt n & F.state)) : E.result (option I.handle & F.state) =
  match v with | E.Win -> E.Win | E.Normal (a,s) -> E.Normal (erase a,s)

private let at_call (#n:nat) (i:A.ordinal n) (b:book n) (q:F.request)
  (k:F.response q -> Cut.program (option I.handle))
  (s:F.state) (test:E.result (receipt n & F.state) -> Tot real)
  : Lemma (requires Q.bounded (O.Call q k) (n-i))
    (ensures D.expect (E.run (audit i b (O.Call q k)) F.step s) test ==
      D.expect (F.step q s) (A.observe_call q (fun v -> audit (i+1) (update i b q) (k v)) test)) =
  A.call q (fun v -> audit (i+1) (update i b q) (k v)) s test
    (O.Call q (fun v -> audit (i+1) (update i b q) (k v)));
  assert (audit i b (O.Call q k) == O.Call q (fun v -> audit (i+1) (update i b q) (k v)))
    by (FStar.Tactics.trefl ())

let rec transparent (#n:nat) (i:nat{i <= n}) (b:book n)
  (p:Cut.program (option I.handle){Q.bounded p (n-i)}) (s:F.state)
  (test:E.result (option I.handle & F.state) -> Tot real)
  : Lemma (D.expect (E.run (audit i b p) F.step s) (fun v -> test (unmark v)) ==
    D.expect (E.run p F.step s) test) (decreases p) =
  match p with
  | O.Ret None | O.Ret (Some _) | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> transparent i b l s test; transparent i b r s test
  | O.Call q k ->
    let observe (v:E.result (receipt n & F.state)) = test (unmark v) in
    let next (v:F.response q) = audit (i+1) (update i b q) (k v) in
    assert (audit i b (O.Call q k) == O.Call q (fun v -> audit (i+1) (update i b q) (k v)))
      by (FStar.Tactics.trefl ());
    assert (audit i b p == O.Call q (fun v -> audit (i+1) (update i b q) (k v)));
    A.call q k s test p;
    at_call i b q k s observe;
    let one (v:E.result (F.response q & F.state)) : Lemma
      (A.observe_call q next observe v == A.observe_call q k test v) =
      match v with | E.Win -> () | E.Normal (r,st) -> transparent (i+1) (update i b q) (k r) st test in
    FStar.Classical.forall_intro one;
    D.expect_ext (F.step q s) (A.observe_call q next observe) (A.observe_call q k test)

let reported (v:E.result (option I.handle & F.state)) =
  match v with | E.Normal (Some _,_) -> true | _ -> false

let other (#n:nat) (v:E.result (receipt n & F.state)) =
  match v with | E.Normal (Some (_,Missing),_) | E.Normal (Some (_,Supplied _),_) -> true | _ -> false

let project (#n:nat) (r:receipt n) : Cut.program (A.report n) = O.Ret (honest r)

let attributed (n:nat) (p:Cut.program (option I.handle){Q.bounded p n}) =
  O.bind (audit #n 0 empty p) project

let honest_event (#n:nat) (v:E.result (receipt n & F.state)) =
  match v with | E.Normal (Some (_,Honest _),_) -> true | _ -> false

let partition (n:nat) (p:Cut.program (option I.handle){Q.bounded p n}) (s:F.state)
  : Lemma (D.probability (E.run p F.step s) reported ==
    D.probability (E.run (attributed n p) F.step s) (A.below n) +.
    D.probability (E.run (audit #n 0 empty p) F.step s) other) =
  let program = audit #n 0 empty p in let d = E.run program F.step s in
  let h = D.indicator (honest_event #n) in let o = D.indicator (other #n) in
  let t = D.indicator (A.below #n n) in
  let cont (rs:receipt n & F.state) = E.run (project (fst rs)) F.step (snd rs) in
  let value (v:E.result (receipt n & F.state)) =
    match v with | E.Win -> t E.Win | E.Normal rs -> D.expect (cont rs) t in
  let law (v:E.result (receipt n & F.state)) : Lemma
    (D.indicator reported (unmark v) == h v +. o v /\ value v == h v) =
    match v with | E.Normal (Some (_,Honest j),_) -> assert (j < n)
    | E.Normal (Some (_,Supplied _),_) | E.Normal (Some (_,Missing),_)
    | E.Normal (None,_) | E.Win -> () in
  FStar.Classical.forall_intro law;
  transparent #n 0 empty p s (D.indicator reported);
  D.expect_ext d (fun v -> D.indicator reported (unmark v)) (fun v -> h v +. o v);
  D.expect_add d h o;
  E.run_bind program project F.step s t;
  E.expect_bind d cont t;
  D.expect_ext d (fun v -> match v with | E.Win -> t E.Win | E.Normal rs -> D.expect (cont rs) t) h

let security (n:nat) (p:Cut.program (option I.handle){Q.bounded p n}) (s:F.state)
  (alg:C.aead_alg) (x:T.expand alg{forall k l. x k l == T.native alg k l})
  (prf:P.hash{P.realizes prf}) (mac:M.mac{M.realizes mac}) (q:nat)
  (route:nat -> A.router (A.report n) alg q)
  (eps_label eps_mac:real{0.0R <=. eps_label /\ 0.0R <=. eps_mac})
  : Lemma (requires P.prf prf 3 eps_label /\ M.prf mac (q+1) eps_mac /\
      (forall (i:A.ordinal n). A.routed (attributed n p) s x mac route i))
    (ensures D.probability (E.run p F.step s) reported <=.
      D.probability (E.run (audit #n 0 empty p) F.step s) other +.
      of_int n *. (eps_label +. of_int q *. (eps_mac +. M.point))) =
  partition n p s;
  A.security alg (attributed n p) s x prf mac q route eps_label eps_mac
