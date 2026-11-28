module Atlas.KeySchedule.ActiveAppApart

// A turn that no dispatcher couples exactly can always be run apart: the
// native step and the Core command are sampled independently and the turn
// is charged in full (probability 1 of divergence). This turns a missing
// exact coupling into an explicit cost instead of an assumption.

open FStar.Real
module W = Atlas.KeySchedule.ActiveAppOriginWalk
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module Back = Atlas.KeySchedule.ActiveAppBackedController
module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module S = Atlas.KeySchedule.ActiveAppDiverged
module Sch = Atlas.KeySchedule.ActiveAppScheduler
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module DB = TLS.Components
module D = SSProve.Distribution
module E = SSProve.Stopped

private let full (#a:Type0) (d:N.law a) : Lemma (D.mass d == 1.0R) = ()

private let second (#a #b:Type0) (l:D.dist a{D.mass l == 1.0R}) (r:D.dist b) (g:b -> Tot real) :
  Lemma (D.expect (S.cross l r) (fun z -> g (snd z)) == D.expect r g) =
  S.right l r g

private let pairs_ok (#a #b:Type0) (r:D.dist b) (p:b -> prop) (x:a) :
  Lemma (requires D.supported r p) (ensures D.supported (S.pairs r x) (fun z -> p (snd z))) =
  D.supported_mono r p (fun y -> p (snd #a #b (x,y)));
  assert (D.supported (S.pairs r x) (fun z -> p (snd z))) by (
    FStar.Tactics.norm [delta_only [`%S.pairs]]; FStar.Tactics.apply_lemma (`D.supported_map);
    FStar.Tactics.smt ())

private let cross_ok (#a #b:Type0) (l:D.dist a) (r:D.dist b) (p:b -> prop) :
  Lemma (requires D.supported r p) (ensures D.supported (S.cross l r) (fun z -> p (snd z))) =
  FStar.Classical.forall_intro (FStar.Classical.move_requires (pairs_ok #a #b r p));
  D.supported_all l (fun x -> D.supported (S.pairs r x) (fun z -> p (snd z)));
  D.supported_bind l (S.pairs r) (fun z -> p (snd z))

let apart (e:C.setup) (go:CW.drive e) (norm:Back.normalized e go) (z:W.state e)
  (a:N.action{CW.enabled e (F.control e z) a}) : Tot (d:D.dist (W.branch e){G.coupled e go z a 1.0R d}) =
  let st,db = fst z in let pc = F.control e z in Fin.synchronized_backed e z; norm pc a db;
  [@@FStar.Attributes.inline_let_vc] let l = T.step e.limits e.kernel st a in
  [@@FStar.Attributes.inline_let_vc] let r = E.run (go pc a) (C.step e) db in
  [@@FStar.Attributes.inline_let_vc] let pair = S.cross #(T.state Ep.local) #(E.result (F.state & DB.state)) l r in
  full #(T.state Ep.local) l;
  assert (Back.normal e (go pc a) db); assert (CW.normal e (go pc a) db);
  [@@FStar.Attributes.inline_let_vc] let live = Sch.live (CW.inv e) in
  assert (D.mass #(E.result (F.state & DB.state)) r == 1.0R /\ D.supported r live);
  [@@FStar.Attributes.inline_let_vc] let ok (x:T.state Ep.local & E.result (F.state & DB.state)) : prop = live (snd x) in
  cross_ok l r live;
  [@@FStar.Attributes.inline_let_vc] let pack (x:T.state Ep.local & E.result (F.state & DB.state){ok x}) : W.branch e = Inr x in
  let d = C.supported_map ok pack pair in
  let left (f:T.state Ep.local -> Tot real) : Lemma (D.expect d (fun b -> f (fst (W.boundary e b))) == D.expect l f) =
    C.projected ok pack pair (fun b -> f (fst (W.boundary e b))) (fun x -> f (fst x));
    S.left l r f in
  let right (g:E.result (F.state & DB.state) -> Tot real) : Lemma (D.expect d (fun b -> g (snd (W.boundary e b))) == D.expect r g) =
    C.projected ok pack pair (fun b -> g (snd (W.boundary e b))) (fun x -> g (snd x));
    second l r g in
  FStar.Classical.forall_intro left; FStar.Classical.forall_intro right;
  C.projected ok pack pair (D.indicator Inr?) (fun _ -> 1.0R);
  S.full_product #(T.state Ep.local) #(E.result (F.state & DB.state)) l r;
  d
