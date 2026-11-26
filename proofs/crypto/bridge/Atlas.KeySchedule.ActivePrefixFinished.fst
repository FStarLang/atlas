module Atlas.KeySchedule.ActivePrefixFinished

open FStar.Real
module Cut = Atlas.KeySchedule.ActiveFirstIssuance
module I = Atlas.KeySchedule.ActiveFinishedInstall
module T = Atlas.KeySchedule.ActiveTrafficFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module F = Atlas.KeySchedule.ActiveFinished
module C = TLS13.Crypto.Spec
module Store = TLS.OutputFunctionality
module E = SSProve.Stopped
module D = SSProve.Distribution
module HR = SSProve.Hoare
module Q = SSProve.QueryBound

type route (a:Type0) (alg:C.aead_alg) (q:nat) =
  (unit -> Cut.program a) -> Store.state -> ctx:T.context alg{forall k iv. Q.bounded (ctx k iv) q}

// Only the honest first issuance contributes to this branch's probability.
// In particular a chosen issuance is not a fresh uniform key.
let score (#a:Type0) (#alg:C.aead_alg) (#q:nat) (h:I.handle)
  (x:T.expand alg) (mac:F.mac) (choose:route a alg q)
  (v:E.result (Cut.cut a & Store.state)) =
  match v with
  | E.Normal (Cut.Honest k,st) -> I.generate h (I.success x mac (choose k st)) st
  | _ -> 0.0R

let rec upper (#a:Type0) (d:D.dist a) (c:real{0.0R <=. c})
  : Lemma (D.expect d (fun _ -> c) <=. c) (decreases d) =
  match d with | D.Abort | D.Return _ -> ()
  | D.Choice l r | D.Weighted _ l r -> upper l c; upper r c

let security (#a:Type0) (alg:C.aead_alg) (h:I.handle) (p:Cut.program a)
  (st:Store.state{Cut.absent h st}) (x:T.expand alg{forall s l. x s l == T.native alg s l})
  (prf:P.hash{P.realizes prf}) (mac:F.mac{F.realizes mac}) (q:nat) (choose:route a alg q)
  (eps_label eps_mac:real{0.0R <=. eps_label /\ 0.0R <=. eps_mac})
  : Lemma (requires P.prf prf 3 eps_label /\ F.prf mac (q+1) eps_mac)
    (ensures D.expect (E.run (Cut.prefix h p) Store.step st) (score h x mac choose) <=.
      eps_label +. of_int q *. (eps_mac +. F.point)) =
  let d = E.run (Cut.prefix h p) Store.step st in
  let c = eps_label +. of_int q *. (eps_mac +. F.point) in
  SSProve.Word.point_mass_bounds 256;
  assert (0.0R <=. c);
  let ok = HR.outcome #(Cut.cut a) (fun _ next -> Cut.absent h next) in
  Cut.fresh_at_cut h p st;
  let one (v:E.result (Cut.cut a & Store.state){ok v}) : Lemma (score h x mac choose v <=. c) =
    match v with
    | E.Normal (Cut.Honest k,next) -> I.security alg h next x prf mac q (choose k next) eps_label eps_mac
    | _ -> () in
  FStar.Classical.forall_intro one;
  D.supported_mono d ok (fun v -> score h x mac choose v <=. c);
  D.expect_mono d (score h x mac choose) (fun _ -> c);
  upper d c
