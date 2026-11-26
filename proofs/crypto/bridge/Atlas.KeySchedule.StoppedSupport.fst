module Atlas.KeySchedule.StoppedSupport

module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module H = SSProve.Hoare

private let rec split (#a #b:Type0) (d:D.dist a) (k:a -> D.dist b) (p:b -> prop) :
  Lemma (requires D.supported (D.bind d k) p)
    (ensures D.supported d (fun v -> D.supported (k v) p)) (decreases d) =
  match d with | D.Choice x y | D.Weighted _ x y -> split x k p; split y k p | _ -> ()

let rec complete (#q #a #s:Type0) (#r:q -> Type0) (p:O.code q r a) (step:E.handler q r s)
  (post:a -> s -> prop) (st:s) :
  Lemma (requires D.supported (E.run p step st) (H.outcome post))
    (ensures H.wp p step post st) (decreases p) =
  match p with
  | O.Fail | O.Ret _ -> ()
  | O.Choose _ x y | O.Flip x y -> complete x step post st; complete y step post st
  | O.Call req k ->
    let d = step req st in let next (vs:r req & s) = E.run (k (fst vs)) step (snd vs) in
    assert (E.run (O.Call req k) step st == D.bind (step req st)
      (E.finish (fun vs -> E.run (k (fst vs)) step (snd vs)))) by (FStar.Tactics.trefl ());
    split d (E.finish next) (H.outcome post);
    let ok z = D.supported (E.finish next z) (H.outcome post) in
    let wp = H.outcome (fun v s -> H.wp (k v) step post s) in
    let one (z:E.result (r req & s)) : Lemma (ok z ==> wp z) =
      match z with | E.Win -> () | E.Normal (v,s) -> if ok z then complete (k v) step post s in
    FStar.Classical.forall_intro one; D.supported_mono d ok wp; H.wp_call req k step post st

module CT = SSProve.Context

let nested (#a #l #s:Type0) (post:a -> (l & s) -> prop) (v:E.result (a & l)) (st:s) =
  match v with | E.Win -> True | E.Normal (x,t) -> post x (t,st)

private let rec unbind (#q #a #b #s:Type0) (#r:q -> Type0) (p:O.code q r a) (k:a -> O.code q r b)
  (step:E.handler q r s) (post:b -> s -> prop) (st:s) :
  Lemma (requires H.wp (O.bind p k) step post st)
    (ensures H.wp p step (fun v next -> H.wp (k v) step post next) st) (decreases p) =
  match p with | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> unbind l k step post st; unbind r k step post st
  | O.Call req j ->
    [@@FStar.Attributes.inline_let_vc] let after (v:r req) = O.bind (j v) k in
    let pre = H.outcome (fun v u -> H.wp (after v) step post u) in
    let target = fun v next -> H.wp (k v) step post next in
    let out = H.outcome (fun v u -> H.wp (j v) step target u) in
    assert (O.bind (O.Call req j) k == O.Call req (fun v -> O.bind (j v) k)) by (FStar.Tactics.trefl ());
    H.wp_call req after step post st;
    let one (z:E.result (r req & s)) : Lemma (pre z ==> out z) =
      match z with | E.Win -> () | E.Normal (v,u) -> if pre z then unbind (j v) k step post u in
    FStar.Classical.forall_intro one; D.supported_mono (step req st) pre out;
    H.wp_call req j step target st

// Equality of expectations is not enough here: supported includes the
// zero-weight arm of a weighted choice. Follow the actual calls and binds.
let rec interpreted (#q #q' #a #l #s:Type0) (#r:q -> Type0) (#r':q' -> Type0)
  (p:O.code q r a) (impl:(x:q -> l -> O.code q' r' (E.result (r x & l))))
  (step:E.handler q' r' s) (post:a -> (l & s) -> prop) (t:l) (st:s) :
  Lemma (requires H.wp (CT.reduce p impl t) step (nested post) st)
    (ensures H.wp p (CT.interpret impl step) post (t,st)) (decreases p) =
  match p with | O.Ret _ | O.Fail -> ()
  | O.Choose _ x y | O.Flip x y -> interpreted x impl step post t st; interpreted y impl step post t st
  | O.Call req k ->
    [@@FStar.Attributes.inline_let_vc] let j (z:E.result (r req & l)) : O.code q' r' (E.result (a & l)) =
      match z with | E.Win -> O.Ret E.Win | E.Normal (v,u) -> CT.reduce (k v) impl u in
    [@@FStar.Attributes.inline_let_vc] let op = impl req t in
    assert (CT.reduce (O.Call req k) impl t == O.bind (impl req t) (fun z ->
      match z with | E.Win -> O.Ret E.Win | E.Normal (v,u) -> CT.reduce (k v) impl u)) by (FStar.Tactics.trefl ());
    unbind op j step (nested post) st;
    let before v db = H.wp (j v) step (nested post) db in
    H.sound op step before st;
    let after = H.outcome (fun v state -> H.wp (k v) (CT.interpret impl step) post state) in
    let each (z:E.result (E.result (r req & l) & s)) : Lemma (H.outcome before z ==> after (CT.merge z)) =
      match z with | E.Win | E.Normal (E.Win,_) -> ()
      | E.Normal (E.Normal (v,u),db) -> if before (E.Normal (v,u)) db then interpreted (k v) impl step post u db in
    FStar.Classical.forall_intro each;
    let d = E.run op step st in
    D.supported_mono d (H.outcome before) (fun z -> after (CT.merge z));
    D.supported_map d CT.merge after;
    H.wp_call req k (CT.interpret impl step) post (t,st)

let lift (#q #q' #a #l #s:Type0) (#r:q -> Type0) (#r':q' -> Type0)
  (p:O.code q r a) (impl:(x:q -> l -> O.code q' r' (E.result (r x & l))))
  (step:E.handler q' r' s) (pre:E.result (a & l) -> s -> prop) (post:a -> (l & s) -> prop) (t:l) (st:s)
  (_:squash (D.supported (E.run (CT.reduce p impl t) step st) (H.outcome pre))) :
  Lemma (requires (forall v u. pre v u ==> nested post v u))
    (ensures H.wp p (CT.interpret impl step) post (t,st)) =
  let code = CT.reduce p impl t in complete code step pre st;
  H.consequence code step pre (nested post) st; interpreted p impl step post t st
