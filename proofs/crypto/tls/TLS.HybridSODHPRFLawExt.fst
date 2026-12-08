module TLS.HybridSODHPRFLawExt

(* The dual-PRF simulator S2 (real check game) against S1 (ideal CCA game):
   ExtractHS, RegisterSalt and ReadHS. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module X = SSProve.Context
module P = SSProve.Projection
module A = SSProve.Access
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module PG = TLS.PrimitiveGames
module KG = TLS.KEMGames
module DP = TLS.DualPRFGames
module DPC = TLS.DualPRFCheckGames
module R = TLS.HybridSODHRecord
module HC = TLS.HybridSODHCorrectness
module PJ = TLS.HybridSODHProjection
module S = TLS.HybridSODHSim
module Rep = TLS.HybridSODHRep
module Fr = TLS.HybridSODHPRFFrame
open TLS.HybridSODHPRFSim
open TLS.HybridSODHPRFInv
open TLS.HybridSODHPRFLawGen
open TLS.HybridSODHPRFLawComb

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* The final Set HS.                                                        *)

let hs_code (hd:H.handle) (a:hash_algorithm) (hon:bool) (key:secret)
  : O.code B.request B.response H.handle =
  O.invoke #B.request #B.response (B.Set HS (Some (H.level hd)) hd hon {K.algorithm=Some a; K.value=key})

let tab (p:C.primitives) (l:plocal) (ps:DP.prf_state) : S.ktable = (fst (project p (l,ps))).S.ltable

let hs_point (p:C.primitives) (h:R.hybrid) (l:plocal) (ps:DP.prf_state) (raw:list C.input)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (S.local & KG.cca_state)) -> Tot real)
  (x:E.result (H.handle & B.state))
  : Lemma (requires pinv_h h (l,ps) /\ raw_ok (L.length ps.DP.keys) raw /\
        PJ.agrees (pinv_h h) (project p) big test /\ Fr.post (Fr.replace_dh (l.lst.B.stores DH)) x)
      (ensures rl big ps l raw x ==
        ll test l.users (tab p l ps) (P.result (Rep.proj (Rep.rho ps.DP.keys) (ctable p ps.DP.keys raw)) x))
  = match x with
    | E.Win -> assert (PJ.post_inv (pinv_h h) (E.Win #(H.handle & (plocal & DP.prf_state))))
    | E.Normal (v,st) ->
      let l' = {l with lst=st; raw=raw} in
      assert (pinv_h h (l',ps));
      assert (PJ.post_inv (pinv_h h) (E.Normal #(H.handle & (plocal & DP.prf_state)) (v,(l',ps))))

let hs_final (p:C.primitives) (h:R.hybrid) (hd:H.handle) (a:hash_algorithm) (hon:bool)
  (l:plocal) (ps:DP.prf_state) (raw:list C.input) (key:secret)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires pinv_h h (l,ps) /\ raw_ok (L.length ps.DP.keys) raw /\
        PJ.agrees (pinv_h h) (project p) big test)
      (ensures D.expect (E.run (pset_hs p hd a hon l raw key) (cr p h) ps) (mr big) ==
        D.expect (E.run (hs_code hd a hon key) (HC.core_step p)
          (Rep.proj (Rep.rho ps.DP.keys) (ctable p ps.DP.keys raw) l.lst)) (ll test l.users (tab p l ps)))
  = let keys = ps.DP.keys in
    let f = Rep.rho keys in
    let c = ctable p keys raw in
    let code = hs_code hd a hon key in
    assert (pset_hs p hd a hon l raw key == plocal_run p code l raw);
    right_local p h code l raw ps big;
    Fr.proj_run p f c code l.lst (ll test l.users (tab p l ps));
    Fr.other_run_dh p code l.lst;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (hs_point p h l ps raw big test));
    D.supported_mono (E.run code (HC.core_step p) l.lst) (Fr.post (Fr.replace_dh (l.lst.B.stores DH)))
      (fun z -> rl big ps l raw z == ll test l.users (tab p l ps) (P.result (Rep.proj f c) z));
    D.expect_supported_ext (E.run code (HC.core_step p) l.lst) (rl big ps l raw)
      (fun z -> ll test l.users (tab p l ps) (P.result (Rep.proj f c) z))

(* ---------------------------------------------------------------------- *)
(* The body of Core.extract with named continuations.                      *)

let lk3 (r:bool) (a:hash_algorithm) (hd:H.handle) (stored1 stored2:K.tagged & bool) (computed:secret)
  : O.code B.request B.response H.handle =
  O.bind #B.request #B.response #secret #H.handle
    (O.sample (if r && snd stored2 then uniform (width a) else D.Return computed))
    (hs_code hd a (snd stored1 || snd stored2))

let lk2 (r:bool) (a:hash_algorithm) (hd:H.handle) (stored1 stored2:K.tagged & bool)
  : O.code B.request B.response H.handle =
  O.Call #B.request #B.response (B.Eval (C.ExtractInput a (fst stored1).K.value (fst stored2).K.value))
    (lk3 r a hd stored1 stored2)

let lk1 (r:bool) (a:hash_algorithm) (hd right:H.handle) (stored1:K.tagged & bool)
  : O.code B.request B.response H.handle =
  O.Call #B.request #B.response (B.Get (H.name_of right) right) (lk2 r a hd stored1)

let lbody (r:bool) (a:hash_algorithm) (hd left right:H.handle)
  : O.code B.request B.response H.handle =
  O.Call #B.request #B.response (B.Get (H.name_of left) left) (lk1 r a hd right)

let lbody_eq (r:bool) (a:hash_algorithm) (hd left right:H.handle)
  : Lemma (Core.extract_body_with_randomization r HS a hd left right == lbody r a hd left right)
  = assert (Core.extract_body_with_randomization r HS a hd left right == lbody r a hd left right)
      by (FStar.Tactics.norm [delta_only [`%Core.extract_body_with_randomization; `%lbody; `%lk1;
            `%lk2; `%lk3; `%hs_code]];
          FStar.Tactics.trefl ())

(* ---------------------------------------------------------------------- *)
(* Both sides up to the final Set HS.                                       *)

let kdist (p:C.primitives) (bit:bool) (a:hash_algorithm) (salt:secret) (hon2:bool) (v:secret)
  : D.dist secret =
  if bit && hon2 then uniform (width a) else D.Return (p.C.extract a salt v <: secret)

let tagged_of (hd:H.handle) (v:secret) (hon:bool) : K.tagged & bool =
  ({K.algorithm=H.algorithm hd; K.value=v}, hon)

let lkf (p:C.primitives) (hd:H.handle) (a:hash_algorithm) (hon:bool) (s:B.state)
  (g:E.result (H.handle & B.state) -> Tot real) (key:secret) : real =
  D.expect (E.run (hs_code hd a hon key) (HC.core_step p) s) g

let rkf (p:C.primitives) (h:R.hybrid) (hd:H.handle) (a:hash_algorithm) (hon:bool) (l:plocal)
  (ps:DP.prf_state) (raw:list C.input) (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (key:secret) : real =
  D.expect (E.run (pset_hs p hd a hon l raw key) (cr p h) ps) (mr big)

let ext_left (p:C.primitives) (f:secret -> secret) (c:C.table) (r:bool) (a:hash_algorithm)
  (hd left right:H.handle) (s:B.state) (k1 k2:K.stored) (g:E.result (H.handle & B.state) -> Tot real)
  : Lemma (requires H.name_of left <> DH /\ H.name_of right == DH /\
        (s.B.stores (H.name_of left)).K.keys left == Some k1 /\
        (s.B.stores (H.name_of right)).K.keys right == Some k2)
      (ensures (let x' = C.ExtractInput a k1.K.value (f k2.K.value) in
        D.expect (E.run (lbody r a hd left right) (HC.core_step p) (Rep.proj f c s)) g ==
        D.expect (kdist p r a k1.K.value k2.K.honest (f k2.K.value))
          (lkf p hd a (k1.K.honest || k2.K.honest) (Rep.proj f (C.record x' (C.evaluate p x') c) s) g)))
  = let s0 = Rep.proj f c s in
    let stored1 = tagged_of left k1.K.value k1.K.honest in
    let stored2 = tagged_of right (f k2.K.value) k2.K.honest in
    Fr.proj_stores f c s (H.name_of left);
    assert (HC.core_step p (B.Get (H.name_of left) left) s0 == D.Return (E.Normal (stored1,s0)));
    E.call_normal #B.request #H.handle #B.state #B.response
      (B.Get (H.name_of left) left) (lk1 r a hd right) (HC.core_step p) s0 s0 stored1;
    assert (HC.core_step p (B.Get (H.name_of right) right) s0 == D.Return (E.Normal (stored2,s0)));
    E.call_normal #B.request #H.handle #B.state #B.response
      (B.Get (H.name_of right) right) (lk2 r a hd stored1) (HC.core_step p) s0 s0 stored2;
    let x' = C.ExtractInput a k1.K.value (f k2.K.value) in
    let v : secret = C.evaluate p x' in
    let s' = {s0 with B.crypto = C.record x' v s0.B.crypto} in
    assert (HC.core_step p (B.Eval x') s0 == D.Return (E.Normal (v,s')));
    E.call_normal #B.request #H.handle #B.state #B.response
      (B.Eval x') (lk3 r a hd stored1 stored2) (HC.core_step p) s0 s' v;
    assert (s' == Rep.proj f (C.record x' v c) s);
    let kd = if r && snd stored2 then uniform (width a) else D.Return v in
    assert (kd == kdist p r a k1.K.value k2.K.honest (f k2.K.value));
    E.run_sample_bind kd (hs_code hd a (k1.K.honest || k2.K.honest)) (HC.core_step p) s' g;
    D.expect_ext kd
      (fun key -> D.expect (E.run (hs_code hd a (k1.K.honest || k2.K.honest) key) (HC.core_step p) s') g)
      (lkf p hd a (k1.K.honest || k2.K.honest) s' g)

let rkey (p:C.primitives) (h:R.hybrid) (bit:bool) (hd:H.handle) (a:hash_algorithm) (l:plocal)
  (ps:DP.prf_state) (stored1 stored2:K.tagged & bool)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  : Lemma (requires pinv_h h (l,ps) /\ rep_ok (L.length ps.DP.keys) (fst stored2).K.value)
      (ensures (let salt = (fst stored1).K.value in
        let raw = C.ExtractInput a salt (fst stored2).K.value :: l.raw in
        D.expect (E.run (pextract_2 p bit hd a l stored1 stored2) (cr p h) ps) (mr big) ==
        D.expect (kdist p bit a salt (snd stored2) (Rep.rho ps.DP.keys (fst stored2).K.value))
          (rkf p h hd a (snd stored1 || snd stored2) l ps raw big)))
  = let salt = (fst stored1).K.value in
    let raw = C.ExtractInput a salt (fst stored2).K.value :: l.raw in
    let hon = snd stored1 || snd stored2 in
    let k = pset_hs p hd a hon l raw in
    if bit && snd stored2 then begin
      assert (pkey p bit a salt stored2 == O.sample (uniform (width a)));
      E.run_sample_bind (uniform (width a)) k (cr p h) ps (mr big);
      D.expect_ext (uniform (width a)) (fun key -> D.expect (E.run (k key) (cr p h) ps) (mr big))
        (rkf p h hd a hon l ps raw big)
    end else match Rep.decode (fst stored2).K.value with
      | Rep.Conc w -> ()
      | Rep.Sym c x ->
        let keys = ps.DP.keys in
        let q = DPC.CEval c a salt x in
        let v : secret = p.C.extract a salt (L.append (L.index keys c) x) in
        assert (pkey p bit a salt stored2 == O.invoke #DPC.check_request #DPC.check_response q);
        E.run_bind (O.invoke #DPC.check_request #DPC.check_response q) k (cr p h) ps (mr big);
        E.run_invoke #DPC.check_request #DP.prf_state #DPC.check_response q (cr p h) ps;
        assert (cr p h q ps == D.Return (E.Normal (v,ps)))

let ext_some (p:C.primitives) (h:R.hybrid) (bit:bool) (a:hash_algorithm) (left right:H.handle)
  (l:plocal) (ps:DP.prf_state) (k1 k2:K.stored)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test /\
        H.valid (H.Extract HS left right) /\
        H.name_of left <> DH /\ H.name_of right == DH /\
        (l.lst.B.stores (H.name_of left)).K.keys left == Some k1 /\
        (l.lst.B.stores (H.name_of right)).K.keys right == Some k2)
      (ensures (let hd = H.Extract HS left right in
        D.expect (E.run (pextract_1 p bit hd right a l (tagged_of left k1.K.value k1.K.honest)) (cr p h) ps)
          (mr big) ==
        D.expect (E.run (lbody bit a hd left right) (HC.core_step p) (fst (project p (l,ps))).S.lst)
          (ll test l.users (tab p l ps))))
  = let hd = H.Extract HS left right in
    let keys = ps.DP.keys in
    let f = Rep.rho keys in
    let c = ctable p keys l.raw in
    let stored1 = tagged_of left k1.K.value k1.K.honest in
    let stored2 = tagged_of right k2.K.value k2.K.honest in
    let hon = k1.K.honest || k2.K.honest in
    let salt = k1.K.value in
    let raw' = C.ExtractInput a salt k2.K.value :: l.raw in
    let x' = C.ExtractInput a salt (f k2.K.value) in
    let g = ll test l.users (tab p l ps) in
    assert (K.get right (l.lst.B.stores (H.name_of right)) == D.Return stored2);
    E.run_sample_bind (K.get right (l.lst.B.stores (H.name_of right))) (pextract_2 p bit hd a l stored1)
      (cr p h) ps (mr big);
    assert (rep_ok (L.length keys) k2.K.value);
    rkey p h bit hd a l ps stored1 stored2 big;
    ext_left p f c bit a hd left right l.lst k1 k2 g;
    assert (ctable p keys raw' == C.record x' (C.evaluate p x') c);
    let per (key:secret)
      : Lemma (rkf p h hd a hon l ps raw' big key ==
          lkf p hd a hon (Rep.proj f (C.record x' (C.evaluate p x') c) l.lst) g key)
      = hs_final p h hd a hon l ps raw' key big test in
    FStar.Classical.forall_intro per;
    D.expect_ext (kdist p bit a salt k2.K.honest (f k2.K.value)) (rkf p h hd a hon l ps raw' big)
      (lkf p hd a hon (Rep.proj f (C.record x' (C.evaluate p x') c) l.lst) g)

let call_abort (#q #a #s:Type0) (#r:q -> Type0) (x:q) (k:r x -> O.code q r a)
  (step:E.handler q r s) (st:s) (g:E.result (a & s) -> Tot real)
  : Lemma (requires step x st == D.Abort)
      (ensures D.expect (E.run (O.Call x k) step st) g == 0.0R)
  = call_run x k step st g

let ext_none2 (p:C.primitives) (f:secret -> secret) (c:C.table) (r:bool) (a:hash_algorithm)
  (hd left right:H.handle) (s:B.state) (k1:K.stored) (g:E.result (H.handle & B.state) -> Tot real)
  : Lemma (requires H.name_of left <> DH /\ H.name_of right == DH /\
        (s.B.stores (H.name_of left)).K.keys left == Some k1 /\
        (s.B.stores (H.name_of right)).K.keys right == None)
      (ensures D.expect (E.run (lbody r a hd left right) (HC.core_step p) (Rep.proj f c s)) g == 0.0R)
  = let s0 = Rep.proj f c s in
    let stored1 = tagged_of left k1.K.value k1.K.honest in
    Fr.proj_stores f c s (H.name_of left);
    assert (HC.core_step p (B.Get (H.name_of left) left) s0 == D.Return (E.Normal (stored1,s0)));
    E.call_normal #B.request #H.handle #B.state #B.response
      (B.Get (H.name_of left) left) (lk1 r a hd right) (HC.core_step p) s0 s0 stored1;
    assert (HC.core_step p (B.Get (H.name_of right) right) s0 == D.Abort);
    call_abort #B.request #H.handle #B.state #B.response
      (B.Get (H.name_of right) right) (lk2 r a hd stored1) (HC.core_step p) s0 g

let ext_none1 (p:C.primitives) (f:secret -> secret) (c:C.table) (r:bool) (a:hash_algorithm)
  (hd left right:H.handle) (s:B.state) (g:E.result (H.handle & B.state) -> Tot real)
  : Lemma (requires H.name_of left <> DH /\
        (s.B.stores (H.name_of left)).K.keys left == None)
      (ensures D.expect (E.run (lbody r a hd left right) (HC.core_step p) (Rep.proj f c s)) g == 0.0R)
  = let s0 = Rep.proj f c s in
    Fr.proj_stores f c s (H.name_of left);
    assert (HC.core_step p (B.Get (H.name_of left) left) s0 == D.Abort);
    call_abort #B.request #H.handle #B.state #B.response
      (B.Get (H.name_of left) left) (lk1 r a hd right) (HC.core_step p) s0 g

let extract_law (p:C.primitives) (h:R.hybrid) (ml:nat) (bit:bool) (left right:H.handle)
  (l:plocal) (ps:DP.prf_state)
  (big:E.result (H.handle & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (H.handle & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires pinv_h h (l,ps) /\ PJ.agrees (pinv_h h) (project p) big test)
      (ensures law_at p h (pextract p bit ml left right l)
        (S.local_run p (Core.extract bit ml HS left right) (fst (project p (l,ps)))) (l,ps) big test)
  = let l1 = fst (project p (l,ps)) in
    let users = l.users in
    assert (snd (project p (l,ps)) == users);
    let keys = ps.DP.keys in
    let f = Rep.rho keys in
    let c = ctable p keys l.raw in
    assert (l1.S.lst == Rep.proj f c l.lst);
    let g = ll test users (tab p l ps) in
    left_local p h (Core.extract bit ml HS left right) l1 users test;
    let hd = H.Extract HS left right in
    if not (H.valid hd) || H.level hd > ml then ()
    else match H.algorithm hd with
      | None -> ()
      | Some a ->
        assert (Core.extract bit ml HS left right ==
          Core.extract_body_with_randomization (bit && HS = HS) HS a hd left right);
        assert ((bit && HS = HS) == bit);
        lbody_eq bit a hd left right;
        assert (H.name_of left == ESALT /\ H.name_of right == DH);
        E.run_sample_bind (K.get left (l.lst.B.stores (H.name_of left))) (pextract_1 p bit hd right a l)
          (cr p h) ps (mr big);
        match (l.lst.B.stores (H.name_of left)).K.keys left with
        | None -> ext_none1 p f c bit a hd left right l.lst g
        | Some k1 ->
          assert (K.get left (l.lst.B.stores (H.name_of left)) ==
            D.Return (tagged_of left k1.K.value k1.K.honest));
          match (l.lst.B.stores (H.name_of right)).K.keys right with
          | None ->
            E.run_sample_bind (K.get right (l.lst.B.stores (H.name_of right)))
              (pextract_2 p bit hd a l (tagged_of left k1.K.value k1.K.honest)) (cr p h) ps (mr big);
            ext_none2 p f c bit a hd left right l.lst k1 g
          | Some k2 -> ext_some p h bit a left right l ps k1 k2 big test

(* ---------------------------------------------------------------------- *)
(* RegisterSalt and ReadHS.                                                 *)

let other_point (#a:Type0) (p:C.primitives) (h:R.hybrid) (l:plocal) (ps:DP.prf_state)
  (big:E.result (a & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (a & (S.local & KG.cca_state)) -> Tot real)
  (x:E.result (a & B.state))
  : Lemma (requires pinv_h h (l,ps) /\
        PJ.agrees (pinv_h h) (project p) big test /\ Fr.post (Fr.replace_dh (l.lst.B.stores DH)) x)
      (ensures rl big ps l l.raw x ==
        ll test l.users (tab p l ps) (P.result (Rep.proj (Rep.rho ps.DP.keys) (ctable p ps.DP.keys l.raw)) x))
  = match x with
    | E.Win -> assert (PJ.post_inv (pinv_h h) (E.Win #(a & (plocal & DP.prf_state))))
    | E.Normal (v,st) ->
      let l' = {l with lst=st; raw=l.raw} in
      assert (pinv_h h (l',ps));
      assert (PJ.post_inv (pinv_h h) (E.Normal #(a & (plocal & DP.prf_state)) (v,(l',ps))))

let other_local (#a:Type0) (p:C.primitives) (h:R.hybrid) (code:O.code B.request B.response a)
  (l:plocal) (ps:DP.prf_state)
  (big:E.result (a & (plocal & DP.prf_state)) -> Tot real)
  (test:E.result (a & (S.local & KG.cca_state)) -> Tot real)
  : Lemma (requires A.uses code Fr.other_allowed /\ pinv_h h (l,ps) /\
        PJ.agrees (pinv_h h) (project p) big test)
      (ensures law_at p h (plocal_run p code l l.raw) (S.local_run p code (fst (project p (l,ps))))
        (l,ps) big test)
  = let keys = ps.DP.keys in
    let f = Rep.rho keys in
    let c = ctable p keys l.raw in
    let l1 = fst (project p (l,ps)) in
    assert (snd (project p (l,ps)) == l.users);
    right_local p h code l l.raw ps big;
    left_local p h code l1 l.users test;
    Fr.proj_run p f c code l.lst (ll test l.users (tab p l ps));
    Fr.other_run_dh p code l.lst;
    FStar.Classical.forall_intro (FStar.Classical.move_requires (other_point p h l ps big test));
    D.supported_mono (E.run code (HC.core_step p) l.lst) (Fr.post (Fr.replace_dh (l.lst.B.stores DH)))
      (fun z -> rl big ps l l.raw z == ll test l.users (tab p l ps) (P.result (Rep.proj f c) z));
    D.expect_supported_ext (E.run code (HC.core_step p) l.lst) (rl big ps l l.raw)
      (fun z -> ll test l.users (tab p l ps) (P.result (Rep.proj f c) z))
