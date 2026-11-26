module Atlas.KeySchedule.ActivePairFlightSuffix

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module Commit = Atlas.KeySchedule.ActivePairFlightCommit
module G = Atlas.KeySchedule.ActivePairHelloGame
module Keys = Atlas.KeySchedule.ActivePairHandshakeKeys
module A = Atlas.KeySchedule.Adaptive
module T = Atlas.KeySchedule.ActiveChronology
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module R = Atlas.KeySchedule.ActiveRefreshProgram
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module M = Atlas.KeySchedule.ActiveMixedRefresh
module P = Atlas.KeySchedule.ActiveTraceProjection
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module B = TLS13.Bytes
module Ghost = Atlas.KeySchedule.ActiveGhostScore
module Ext = FStar.FunctionalExtensionality
module Core = TLS.Core
module O = SSProve.Oracle
module S = SSProve.Stopped
module Q = SSProve.QueryBound
module D = SSProve.Distribution

let pair (client server i:N.sid) = i = client || i = server
let hide (#s:Type0) (mask:N.sid -> bool) (blank:s) (i:N.sid) (local:s) = if mask i then blank else local

// The private reduction carries the redacted world, not the client or
// server connection model containing its selected exponent.
let shadow (#s:Type0) (client server:N.sid) (blank:s) (w:N.world s) =
  Commit.project (hide (pair client server) blank) w

let table (#s:Type0) (client server:N.sid) (blank:s) (w:N.world s) =
  let v = shadow client server blank w in
  {v with at=Ext.on_domain N.sid v.at; first_keys=Ext.on_domain N.sid v.first_keys}

let table_equal (#s:Type0) (client server:N.sid) (blank:s) (w u:N.world s) :
  Lemma (requires I.agrees (pair client server) w u)
    (ensures table client server blank w == table client server blank u) =
  let x = shadow client server blank w in let y = shadow client server blank u in
  let one (i:N.sid) : Lemma (x.at i == y.at i) =
    assert (I.slot (pair client server i) (w.at i) (u.at i));
    match w.at i,u.at i with | Some c,Some d ->
      (if pair client server i then assert ({c with N.local=d.N.local} == d) else assert (c == d))
    | _,_ -> () in
  FStar.Classical.forall_intro one;
  Ext.extensionality N.sid (fun _ -> option (N.cell s)) x.at y.at;
  Ext.extensionality N.sid (fun _ -> option N.app_keys) x.first_keys y.first_keys

let redact (#s:Type0) (client server:N.sid) (blank:s) (cut:I.boundary s) =
  match cut with | I.Ended w -> I.Ended (table client server blank w)
  | I.DriveAt w i o c f -> I.DriveAt (table client server blank w) i o c f

let same (#s:Type0) (client server:N.sid) (blank:s) (x y:I.boundary s) :
  Lemma (requires I.aligned (pair client server) x y)
    (ensures redact client server blank x == redact client server blank y) =
  match x,y with | I.Ended w,I.Ended u | I.DriveAt w _ _ _ _,I.DriveAt u _ _ _ _ -> table_equal client server blank w u
  | _ -> false_elim ()

let next (#s:Type0) (client server:N.sid) (blank:s) (go:I.boundary s -> A.code) (z:I.boundary s) =
  go (redact client server blank z)

let run (#s:Type0) (client server:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (fuel:nat) (w:N.world s) (go:I.boundary s -> A.code) : A.code =
  O.bind (O.sample (I.until (pair client server) b k a fuel w)) go

let at_receipt (#s:Type0) (client server:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (remaining:nat) (w:N.world s) (c:N.cell s) (offered:nat) (cap:nat{cap <= w.output_left})
  (work:nat{work <= w.work_left}) (blank:s) (miss:A.code)
  (go:G.receipt -> A.answer -> A.answer -> I.boundary s -> A.code) : Keys.resume =
  fun out kc ks -> match out.issued,out.reply with
  | Some _,N.Output _ _ ->
    let u = Commit.commit w server c offered cap work blank true out.reply in
    run client server b k a remaining u (next client server blank (go out kc ks))
  | _ -> miss

let issued (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local)
  (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel) (offered:nat) (cap:nat{cap <= st.world.output_left})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server /\ c.local == ep})
  (blank:E.local) (d:R.draw) :
  Lemma (requires not (BH.uses_hybrid_flight ep.conn) /\
    Some? (G.native src fuel ep (min offered (B.length c.pending)) cap d).issued)
    (ensures (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
      let q = M.issue src fuel ep n cap d in let out = G.native src fuel ep n cap d in
      let real = T.driven k st server c n cap work (N.Drive server offered cap) q in
      let p = hide (pair client server) blank in let w = shadow client server blank st.world in
      let u = Commit.commit w server (P.cell (p server) c) offered cap work blank true out.reply in
      Some? d /\ I.agrees (pair client server) real.world u)) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let q = M.issue src fuel ep n cap d in let out = G.native src fuel ep n cap d in
  let real = (T.driven k st server c n cap work (N.Drive server offered cap) q).world in
  let mask = pair client server in let p = hide mask blank in let w = shadow client server blank st.world in
  let u = Commit.commit w server (P.cell (p server) c) offered cap work blank true out.reply in
  (match d with | Some _ -> () | None ->
    TLS13.ConnectionState.ServerHelloSelectionLink.lemma_consistent_server_hello_none_pre_send ep.conn;
    assert (q.local'.conn == ep.conn); false_elim ());
  Commit.exact p b k st server offered cap src fuel ep c d;
  let one (i:N.sid) : Lemma (I.slot (mask i) (real.at i) (u.at i)) =
    match real.at i with | Some cell -> (if mask i then () else assert (p i cell.local == cell.local)) | None -> () in
  FStar.Classical.forall_intro one

let bounded (#s:Type0) (client server:N.sid) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (remaining:nat) (w:N.world s) (c:N.cell s) (offered:nat) (cap:nat{cap <= w.output_left})
  (work:nat{work <= w.work_left}) (blank:s) (miss:A.code)
  (go:G.receipt -> A.answer -> A.answer -> I.boundary s -> A.code) (n:nat) :
  Lemma (requires Q.bounded miss n /\ (forall o kc ks z. Q.bounded (go o kc ks z) n))
    (ensures forall o kc ks. Q.bounded (at_receipt client server b k a remaining w c offered cap work blank miss go o kc ks) n) =
  let each (o:G.receipt) (kc ks:A.answer) : Lemma
    (Q.bounded (at_receipt client server b k a remaining w c offered cap work blank miss go o kc ks) n) =
    match o.issued,o.reply with
    | Some _,N.Output _ _ ->
      let u = Commit.commit w server c offered cap work blank true o.reply in
      let law = I.until (pair client server) b k a remaining u in
      Atlas.KeySchedule.ActiveTrafficFinished.no_calls #Core.request #Core.response law;
      Q.bind (O.sample law) (next client server blank (go o kc ks)) 0 n
    | _ -> () in
  FStar.Classical.forall_intro_3 each

let score (#s:Type0) (go:I.boundary s -> A.code)
  (step:S.handler Core.request Core.response TLS.Components.state) (state:TLS.Components.state)
  (test:S.result (bool & TLS.Components.state) -> Tot real) (z:I.boundary s) =
  D.expect (S.run (go z) step state) test

let replay (#s:Type0) (client server:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (remaining:nat) (native erased:N.world s) (go:I.boundary s -> A.code)
  (step:S.handler Core.request Core.response TLS.Components.state) (state:TLS.Components.state)
  (test:S.result (bool & TLS.Components.state) -> Tot real) :
  Lemma (requires I.agrees (pair client server) native erased)
    (ensures (let f = next client server blank go in
      D.expect (S.run (run client server b k a remaining erased f) step state) test ==
        Ghost.expect (I.until (pair client server) b k a remaining native) (score f step state test))) =
  let mask = pair client server in let f = next client server blank go in let value = score f step state test in
  let one (x y:I.boundary s) : Lemma (I.aligned mask x y ==> value x == value y) =
    if I.aligned mask x y then same client server blank x y in
  FStar.Classical.forall_intro_2 one;
  I.masked mask b k a remaining native erased value value;
  let law = I.until mask b k a remaining erased in
  D.supported_all law (fun z -> value z == value z); Ghost.agrees law value value;
  S.run_sample_bind law f step state test;
  D.expect_ext law (fun z -> D.expect (S.run (f z) step state) test) value

let after_issue (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (a:N.strategy) (remaining:nat)
  (st:T.state E.local) (src:Auth.source) (fuel:pos) (ep:M.endpoint src fuel)
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (c:N.cell E.local{st.world.at server == Some c /\ c.live /\ c.side == N.Server /\ c.local == ep})
  (blank:E.local) (d:R.draw) (kc ks:A.answer) (miss:A.code)
  (go:G.receipt -> A.answer -> A.answer -> I.boundary E.local -> A.code)
  (step:S.handler Core.request Core.response TLS.Components.state) (state:TLS.Components.state)
  (test:S.result (bool & TLS.Components.state) -> Tot real) :
  Lemma (requires not (BH.uses_hybrid_flight ep.conn) /\
    Some? (G.native src fuel ep (min offered (B.length c.pending)) cap d).issued)
    (ensures (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
      let q = M.issue src fuel ep n cap d in let out = G.native src fuel ep n cap d in
      let u = (T.driven k st server c n cap work (N.Drive server offered cap) q).world in
      let p = hide (pair client server) blank in let w = shadow client server blank st.world in
      let cont = at_receipt client server b k a remaining w (P.cell (p server) c) offered cap work blank miss go in
      D.expect (S.run (cont out kc ks) step state) test ==
        Ghost.expect (I.until (pair client server) b k a remaining u)
          (score (next client server blank (go out kc ks)) step state test))) =
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let q = M.issue src fuel ep n cap d in let out = G.native src fuel ep n cap d in
  let u = (T.driven k st server c n cap work (N.Drive server offered cap) q).world in
  let mask = pair client server in let w = shadow client server blank st.world in
  let cell = P.cell (hide mask blank server) c in let erased = Commit.commit w server cell offered cap work blank true out.reply in
  issued client server b k st src fuel ep offered cap c blank d;
  replay client server blank b k a remaining u erased (go out kc ks) step state test;
  match out.issued,out.reply with | Some _,N.Output _ _ -> () | _ -> false_elim ()
