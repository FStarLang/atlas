module Atlas.KeySchedule.ActivePairOfferTicket

#set-options "--z3rlimit_factor 4"

open FStar.Real
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module J = Atlas.KeySchedule.ActivePairOfferJournal
module W = Atlas.KeySchedule.ActivePairOfferWait
module Reach = Atlas.KeySchedule.ActivePairOfferReach
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module P = Atlas.KeySchedule.ActiveTraceProjection
module Gate = Atlas.KeySchedule.ActivePairGate
module Pos = Atlas.KeySchedule.ActivePairPositions
module G = Atlas.KeySchedule.ActiveGhostScore
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

let holds (i:nat) (wire:B.bytes) (st:T.state E.local) =
  i < L.length st.past /\ Pos.ticket i (P.trace E.project st.past) == Some wire

let step (i:nat) (wire:B.bytes) (b:N.limits) (k:N.kernel E.local)
  (st:T.state E.local{holds i wire st}) (act:N.action) :
  Lemma (D.supported (T.step b k st act) (holds i wire)) =
  Gate.suffix_step b k st act;
  let sub (u:T.state E.local) : Lemma (Gate.extends st.past u ==> holds i wire u) =
    if Gate.extends st.past u then eliminate exists later. u.past == L.append later st.past with (
      LP.map_append (P.tick E.project) later st.past; LP.append_length later st.past;
      P.logs E.project st.past; Gate.fixed (P.trace E.project later) (P.trace E.project st.past) i;
      Gate.ticket_eq (P.trace E.project u.past) (P.trace E.project st.past) i) in
  FStar.Classical.forall_intro sub;
  D.supported_mono (T.step b k st act) (Gate.extends st.past) (holds i wire)

private let rec equal (#s:Type0) (d:D.dist s) (f g:s -> GTot real) :
  Lemma (requires D.supported d (fun x -> f x == g x)) (ensures G.expect d f == G.expect d g) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> equal l f g; equal r f g | _ -> ()

private let next client b k a p (test:U.private_test) (x:W.local)
  (v:W.local{W.rank v.progress < W.rank x.progress}) g r u =
  U.fold client b k a p test v g r u

private let expand client b k a p test x skip fuel st :
  Lemma (U.fold client b k a p test x skip fuel st == G.expect (J.until client b k a skip fuel st)
    (U.visit client b k p x test (next client b k a p test x))) =
  assert (U.fold client b k a p test x skip fuel st == G.expect (J.until client b k a skip fuel st)
    (U.visit client b k p x test (next client b k a p test x))) by
    (FStar.Tactics.norm [delta_only [`%next];delta_once [`%U.fold];iota;zeta]; FStar.Tactics.trefl ())

// Leaf comparisons may use the original share, even after arbitrarily many
// intervening actions. The witness is not part of the strategy's view.
let rec fold (client:N.sid) (i:nat) (wire:B.bytes) (b:N.limits) (k:N.kernel E.local)
  (a:N.strategy) (p:U.profile) (left right:U.private_test) (x:W.local) (skip fuel:nat)
  (st:T.state E.local{holds i wire st}) :
  Lemma (requires forall v z. holds i wire (J.state_at z) ==> left v z == right v z)
    (ensures U.fold client b k a p left x skip fuel st == U.fold client b k a p right x skip fuel st)
    (decreases W.rank x.progress) =
  let d = J.until client b k a skip fuel st in
  let ok z = holds i wire (J.state_at z) in
  introduce forall (u:T.state E.local) act. holds i wire u ==> D.supported (T.step b k u act) (holds i wire)
    with (if holds i wire u then step i wire b k u act);
  Reach.cuts client b k a (holds i wire) skip fuel st;
  let visit test = U.visit client b k p x test (next client b k a p test x) in
  let one (z:J.boundary E.local) : Lemma (ok z ==> visit left z == visit right z) =
    if ok z then match z with | J.Guess _ _ _ | J.Ended _ -> ()
    | J.Drive u offered cap gap rest -> (match u.world.at client with | None -> () | Some c ->
      let input = B.take (min offered (B.length c.pending)) c.pending in
      match W.turn p.cfg p.ser (FStar.SizeT.v p.network) cap p.width p.clear input x with | None -> ()
      | Some (v,_) ->
        let act = N.Drive client offered cap in let ds = T.step b k u act in
        let nl = next client b k a p left x v gap rest in let nr = next client b k a p right x v gap rest in
        let sub (t:T.state E.local) : Lemma (holds i wire t ==> nl t == nr t) =
          if holds i wire t then fold client i wire b k a p left right v gap rest t in
        FStar.Classical.forall_intro sub; step i wire b k u act;
        D.supported_mono ds (holds i wire) (fun t -> nl t == nr t); equal ds nl nr) in
  FStar.Classical.forall_intro one;
  D.supported_mono d ok (fun z -> visit left z == visit right z); equal d (visit left) (visit right);
  expand client b k a p left x skip fuel st; expand client b k a p right x skip fuel st
