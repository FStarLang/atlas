module Atlas.KeySchedule.ActivePairFlightCommit

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module M = Atlas.KeySchedule.ActiveMixedRefresh
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module G = Atlas.KeySchedule.ActivePairHelloGame
module P = Atlas.KeySchedule.ActiveTraceProjection
module B = TLS13.Bytes
module L = FStar.List.Tot
module R = Atlas.KeySchedule.ActiveRefreshProgram
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module A = Atlas.KeySchedule.Adaptive
module D = SSProve.Distribution
module O = SSProve.Oracle
module Keys = Atlas.KeySchedule.ActivePairHandshakeKeys
module S = SSProve.Stopped
module Core = TLS.Core
module Q = SSProve.QueryBound
open FStar.Real

let project (#s #t:Type0) (p:N.sid -> s -> t) (w:N.world s) : N.world t =
  {at=(fun i -> match w.at i with | None -> None | Some c -> Some (P.cell (p i) c));
   next=w.next; input_left=w.input_left; output_left=w.output_left; work_left=w.work_left;
   public_log=w.public_log; rng=w.rng; signatures=w.signatures; events=w.events; first_keys=w.first_keys;
   eligible=w.eligible; server_accepts=w.server_accepts; bad=w.bad; exposed=w.exposed}

// Only the replacement local state is private. Neither it nor the receipt
// is an argument to the network strategy.
let commit (#s:Type0) (w:N.world s) (i:N.sid) (c:N.cell s) (offered:nat)
  (cap:nat{cap <= w.output_left}) (work:nat{work <= w.work_left})
  (local:s) (draw_ok:bool) (reply:N.reply{N.Output? reply}) =
  let N.Output wire status = reply in
  N.put {w with output_left=w.output_left-cap; work_left=w.work_left-work;
      rng=L.append w.rng [(128,draw_ok)]; public_log=(N.Drive i offered cap,reply)::w.public_log}
    i {c with pending=B.drop 0 c.pending; local; live=(status = N.Running)}

let exact (#s:Type0) (p:N.sid -> E.local -> s) (b:N.limits) (k:N.kernel E.local)
  (st:T.state E.local) (i offered:nat) (cap:nat{cap <= st.world.output_left})
  (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel)
  (c:N.cell E.local{st.world.at i == Some c /\ c.live /\ c.side == N.Server /\ c.local == ep})
  (d:R.draw) :
  Lemma (requires not (BH.uses_hybrid_flight ep.conn))
    (ensures (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
      let q = M.issue src fuel ep n cap d in let out = G.native src fuel ep n cap d in
      let u = project p (T.driven k st i c n cap work (N.Drive i offered cap) q).world in
      let v = commit (project p st.world) i (P.cell (p i) c) offered cap work (p i q.local') (Some? d) out.reply in
      {u with at=v.at} == v /\ (forall j. u.at j == v.at j))) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let q = M.issue src fuel ep n cap d in let w = st.world in let act = N.Drive i offered cap in
  let u = (T.driven k st i c n cap work act q).world in let out = G.native src fuel ep n cap d in
  let v = commit (project p w) i (P.cell (p i) c) offered cap work (p i q.local') (Some? d) out.reply in
  (match c.intended with | None | Some _ -> ());
  FStar.List.Tot.Properties.append_l_nil w.signatures;
  let one (j:N.sid) : Lemma ((project p u).at j == v.at j) =
    if i <> j then match w.at j with | None | Some _ -> () in
  FStar.Classical.forall_intro one

type following = G.receipt -> A.answer -> A.answer -> option N.action -> A.code

let schedule (a:N.strategy) (h:N.history) (go:option N.action -> A.code) : A.code =
  O.bind (O.sample (a h)) go

let resume (a:N.strategy) (prior:N.history) (act:N.action) (follow:following) : Keys.resume =
  fun out kc ks -> schedule a ((act,out.reply)::prior) (follow out kc ks)

let resumes (a:N.strategy) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local) (i offered:nat)
  (cap:nat{cap <= st.world.output_left}) (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel)
  (c:N.cell E.local{st.world.at i == Some c /\ c.live /\ c.side == N.Server /\ c.local == ep})
  (d:R.draw) (kc ks:A.answer) (follow:following) :
  Lemma (requires not (BH.uses_hybrid_flight ep.conn))
    (ensures (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
    let q = M.issue src fuel ep n cap d in let out = G.native src fuel ep n cap d in let act = N.Drive i offered cap in
    let u = T.driven k st i c n cap work act q in
    resume a st.world.public_log act follow out kc ks ==
      schedule a u.world.public_log (follow out kc ks))) =
  let n = min offered (B.length c.pending) in let out = G.native src fuel ep n cap d in
  let act = N.Drive i offered cap in
  let q = M.issue src fuel ep n cap d in
  let u = T.driven k st i c n cap (min b.per_drive st.world.work_left) act q in
  exact (fun _ _ -> ()) b k st i offered cap src fuel ep c d;
  assert (u.world.public_log == (act,out.reply)::st.world.public_log);
  assert (resume a st.world.public_log act follow out kc ks ==
    schedule a ((act,out.reply)::st.world.public_log) (follow out kc ks)) by (FStar.Tactics.trefl ())

let bounded (a:N.strategy) (prior:N.history) (act:N.action) (follow:following) (n:nat) :
  Lemma (requires forall out kc ks choice. Q.bounded (follow out kc ks choice) n)
    (ensures forall out kc ks. Q.bounded (resume a prior act follow out kc ks) n) =
  let one out kc ks : Lemma (Q.bounded (resume a prior act follow out kc ks) n) =
    let d = a ((act,out.G.reply)::prior) in
    Atlas.KeySchedule.ActiveTrafficFinished.no_calls #Core.request #Core.response d;
    Q.bind (O.sample d) (follow out kc ks) 0 n in
  FStar.Classical.forall_intro_3 one
