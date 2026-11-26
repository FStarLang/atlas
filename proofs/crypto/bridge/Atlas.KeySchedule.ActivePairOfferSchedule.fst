module Atlas.KeySchedule.ActivePairOfferSchedule

open FStar.Real
module W = Atlas.KeySchedule.ActivePairOfferWait
module Wait = Atlas.KeySchedule.ActivePairRefreshWait
module J = Atlas.KeySchedule.ActivePairOfferJournal
module N = Atlas.KeySchedule.ActiveHandshake
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairStartupCommit
module P = Atlas.KeySchedule.ActivePairOfferSteps
module O = Atlas.KeySchedule.ActivePairOfferCursor
module T = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module G = Atlas.KeySchedule.ActiveGhostScore
module CS = TLS13.Spec.StateMachine
module Ser = Atlas.KeySchedule.HelloSerializer
module Rd = Atlas.KeySchedule.ActiveClientRecord
module B = TLS13.Bytes
module SZ = FStar.SizeT

#set-options "--z3rlimit 10"

let branch (#s:Type0) (client:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (cfg:CS.connection_config) (ser:Ser.client_serializer) (net:nat) (width:nat -> nat) (f:Rd.opener)
  (x:W.local) (z:Wait.boundary s) =
  W.on_cut client blank b cfg ser net width f x (fun v g r w -> W.until client blank b k a cfg ser net width f v g r w) z

private let projected (#s #v:Type0) (client:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (skip fuel:nat) (st:T.state s) (u:N.world s{I.agrees (Mask.mask client) (Mon.erase st.world) u})
  (at:Wait.boundary s -> D.dist v) (test:v -> GTot real) :
  Lemma (G.expect (D.bind (Wait.until client b k a skip fuel u) (fun z -> at (Wait.visible client blank z))) test ==
    G.expect (J.until client b k a skip fuel st) (fun z -> G.expect (at (Wait.visible client blank (J.project z))) test)) =
  let d = Wait.until client b k a skip fuel u in
  let see (z:Wait.boundary s) = G.expect (at (Wait.visible client blank z)) test in
  let rec project (js:D.dist (J.boundary s)) :
    Lemma (G.expect (D.map J.project js) see == G.expect js (fun z -> G.expect (at (Wait.visible client blank (J.project z))) test))
    (decreases js) = match js with | D.Weighted _ l r | D.Choice l r -> project l; project r | _ -> () in
  G.bind d (fun z -> at (Wait.visible client blank z)) test;
  Wait.observed client blank b k a skip fuel st.world u (fun z -> G.expect (at z) test);
  J.exact client b k a skip fuel st; project (J.until client b k a skip fuel st)

let round (#s:Type0) (client:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (cfg:CS.connection_config) (ser:Ser.client_serializer) (net:nat) (width:nat -> nat) (f:Rd.opener)
  (x:W.local) (skip fuel:nat) (st:T.state s) (u:N.world s{I.agrees (Mask.mask client) (Mon.erase st.world) u})
  (test:(W.local & Wait.boundary s) -> GTot real) :
  Lemma (G.expect (W.until client blank b k a cfg ser net width f x skip fuel u) test ==
    G.expect (J.until client b k a skip fuel st) (fun z ->
      G.expect (branch client blank b k a cfg ser net width f x (Wait.visible client blank (J.project z))) test)) =
  assert (W.until client blank b k a cfg ser net width f x skip fuel u ==
    D.bind (Wait.until client b k a skip fuel u) (fun z -> branch client blank b k a cfg ser net width f x (Wait.visible client blank z))) by
    (FStar.Tactics.norm [delta_once [`%W.until;`%branch];iota;zeta]; FStar.Tactics.trefl ());
  projected client blank b k a skip fuel st u (branch client blank b k a cfg ser net width f x) test

module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module In = Atlas.KeySchedule.ActiveClientIngress
module Rec = TLS13.Record.Spec
module Frag = Atlas.KeySchedule.ActiveFragment
module RT = TLS13.Crypto.RandomTrace

let shadow (client:N.sid) (blank:E.local) (w:N.world E.local) =
  Pair.table client client blank (Mon.erase w)

let masked (client:N.sid) (blank:E.local) (w:N.world E.local) :
  Lemma (I.agrees (Mask.mask client) (Mon.erase w) (shadow client blank w)) =
  let u = shadow client blank w in
  let one (i:N.sid) : Lemma (I.slot (Mask.mask client i) (w.at i) (u.at i)) =
    match w.at i with | Some _ | None -> () in
  FStar.Classical.forall_intro one

private let enabled (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (cfg:CS.connection_config) (ser:Ser.client_serializer) (len:nat) (width:nat -> nat) (f:Rd.opener)
  (x:W.local{W.Prefix? x.progress}) (u:N.world E.local{u.work_left > 0})
  (cell:N.cell E.local{u.at client == Some cell /\ cell.side == N.Client /\ cell.live})
  (offered:nat) (cap:nat{cap <= u.output_left}) (gap rest:nat) :
  Lemma (match W.turn cfg ser len cap width f (B.take (min offered (B.length cell.pending)) cell.pending) x with
    | None -> True | Some (v,op) ->
    branch client blank b k a cfg ser len width f x (Wait.ClientDrive u offered cap gap rest) ==
      W.until client blank b k a cfg ser len width f v gap rest (W.commit b client blank u cell offered cap op)) =
  W.enabled_cut client blank b cfg ser len width f x
    (fun v g r w -> W.until client blank b k a cfg ser len width f v g r w) u cell offered cap gap rest

let driven (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (cfg:CS.connection_config{cfg.config_role == CS.ClientEndpoint}) (ser:Ser.client_serializer{Ser.client_agrees cfg ser})
  (network:SZ.t) (width:nat -> nat) (parser:Frag.parser{Frag.parses 16640 parser})
  (f:Rd.opener{Rd.opens In.capacity Rec.initial_direction_state f})
  (st:T.state E.local{st.world.work_left > 0}) (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (phase:O.phase) (ticks:pos) (offer:CS.handshake_start{P.aligned cfg (SZ.v network) (P.live phase ticks offer c.local) c.local})
  (h:RT.trace) (other:SZ.t{SZ.v other > 0}) (net app:B.bytes) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (gap rest:nat) :
  Lemma (let x = P.live phase ticks offer c.local in let n = min offered (B.length c.pending) in
    let input = B.take n c.pending in let q = P.native cfg ser network phase ticks offer c.local parser f h input cap width other net app in
    let after = T.driven k st client c n cap (min b.per_drive st.world.work_left) (N.Drive client offered cap) q in
    let z = Wait.visible client blank (J.project (J.Drive st offered cap gap rest)) in
    match W.turn cfg ser (SZ.v network) cap width f input x with | None -> False | Some (v,op) ->
      P.aligned cfg (SZ.v network) v q.local' /\ Some? ((shadow client blank st.world).at client) /\
      (let u = shadow client blank st.world in let cell = Some?.v (u.at client) in cell.pending == c.pending /\
       (let post = W.commit b client blank u cell offered cap op in
        I.agrees (Mask.mask client) (Mon.erase after.world) post /\
        branch client blank b k a cfg ser (SZ.v network) width f x z ==
          W.until client blank b k a cfg ser (SZ.v network) width f v gap rest post))) =
  let u = shadow client blank st.world in masked client blank st.world;
  assert (I.slot true (Some c) (u.at client));
  let x = P.live phase ticks offer c.local in let len = SZ.v network in
  let input = B.take (min offered (B.length c.pending)) c.pending in
  let q = P.native cfg ser network phase ticks offer c.local parser f h input cap width other net app in
  let Some (v,op) = W.turn cfg ser len cap width f input x in
  P.committed client blank b k st u c offered cap op q;
  let cell = Some?.v (u.at client) in
  let z = Wait.visible client blank (J.project (J.Drive st offered cap gap rest)) in
  assert (z == Wait.ClientDrive u offered cap gap rest);
  assert (cell.pending == c.pending /\ cell.live /\ cell.side == N.Client);
  enabled client blank b k a cfg ser len width f x u cell offered cap gap rest;
  assert (W.turn cfg ser len cap width f (B.take (min offered (B.length cell.pending)) cell.pending) x == Some (v,op))
