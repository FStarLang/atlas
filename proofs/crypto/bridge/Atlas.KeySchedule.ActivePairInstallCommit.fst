module Atlas.KeySchedule.ActivePairInstallCommit

module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module F = Atlas.KeySchedule.ActivePairFlightSuffix
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module Step = Atlas.KeySchedule.ActiveServerInstallStep
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module T = Atlas.KeySchedule.ActiveChronology

let reply (ticks:pos) = N.Output B.empty (if ticks = 1 then N.Failure else N.Running)

// Each installation uses a separate public drive, even with an empty
// input prefix and zero output cap. It requests no randomness.
let output (#s:Type0) (w:N.world s) (server:N.sid) (c:N.cell s) (offered:nat)
  (cap:nat{cap <= w.output_left}) (work:nat{work <= w.work_left}) (r:N.reply{N.Output? r}) (blank:s) =
  let act = N.Drive server offered cap in
  let N.Output _ status = r in
  N.put {w with output_left=w.output_left-cap; work_left=w.work_left-work;
    public_log=(act,r)::w.public_log} server
    {c with pending=B.drop 0 c.pending; local=blank; live=status = N.Running}

let commit (#s:Type0) (w:N.world s) (server:N.sid) (c:N.cell s) (offered:nat)
  (cap:nat{cap <= w.output_left}) (work:nat{work <= w.work_left}) (ticks:pos) (blank:s) =
  output w server c offered cap work (reply ticks) blank

private let quiet (#s:Type0) (w:N.world s) (i:N.sid) (c:N.cell s{c.side == N.Server})
  (n:nat{n <= B.length c.pending}) (offered:nat) (cap:nat{cap <= w.output_left})
  (work:nat{work <= w.work_left}) (q:N.quantum s N.Server n cap) :
  Lemma (requires q.consumed == 0 /\ q.attempts == [] /\ q.milestones == [] /\ q.draws == [])
    (ensures (let z = N.finish_drive w i c n cap work q in
      let r = N.Output q.emitted q.outcome in let v = output w i c offered cap work r q.local' in
      {z with at=v.at; public_log=(N.Drive i offered cap,r)::z.public_log} == v /\
      (forall j. z.at j == v.at j))) =
  FStar.List.Tot.Properties.append_l_nil w.rng;
  FStar.List.Tot.Properties.append_l_nil w.signatures;
  match c.intended with | None | Some _ -> ()

private let status (st:CS.connection_state{st.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent})
  (ticks:pos) : Lemma (E.status (E.Server (K.boundary (ticks-1) st)) ==
    (if ticks = 1 then N.Failure else N.Running)) = if ticks = 1 then () else ()

let emitted (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local)
  (u:N.world E.local{I.agrees (F.pair client server) st.world u}) (blank:E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (q:N.quantum E.local N.Server (min offered (B.length c.pending)) cap) :
  Lemma (requires q.consumed == 0 /\ q.attempts == [] /\ q.milestones == [] /\ q.draws == [])
    (ensures (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
      let w = (T.driven k st server c n cap work (N.Drive server offered cap) q).world in
      Some? (u.at server) /\ I.agrees (F.pair client server) w
        (output u server (Some?.v (u.at server)) offered cap work (N.Output q.emitted q.outcome) blank))) =
  let mask = F.pair client server in let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  assert (I.slot true (Some c) (u.at server));
  quiet st.world server c n offered cap work q;
  let z = (T.driven k st server c n cap work (N.Drive server offered cap) q).world in
  let v = output u server (Some?.v (u.at server)) offered cap work (N.Output q.emitted q.outcome) blank in
  let one (j:N.sid) : Lemma (I.slot (mask j) (z.at j) (v.at j)) =
    if j <> server then assert (I.slot (mask j) (st.world.at j) (u.at j)) in
  FStar.Classical.forall_intro one

let exact (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local)
  (u:N.world E.local{I.agrees (F.pair client server) st.world u}) (blank:E.local)
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (ticks:pos) :
  Lemma (requires E.synchronized c.local /\ Step.enabled c.local.conn /\ c.local.pc == E.Server (K.Tick ticks) /\
    c.local.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent)
    (ensures (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
      let q = E.server_install c.local n cap in let act = N.Drive server offered cap in
      let w = (T.driven k st server c n cap work act q).world in
      Some? (u.at server) /\ I.agrees (F.pair client server) w
        (commit u server (Some?.v (u.at server)) offered cap work ticks blank))) =
  let n = min offered (B.length c.pending) in let q = E.server_install c.local n cap in
  let l = Step.local_step c.local.conn in
  Step.generates c.local.conn B.empty B.empty;
  Atlas.KeySchedule.ServerKeyInstallation.next_kind B.empty B.empty l;
  Atlas.KeySchedule.ServerKeyInstallation.frame B.empty B.empty l;
  assert (q.local'.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent);
  status q.local'.conn ticks;
  emitted client server b k st u blank c offered cap q

module A = Atlas.KeySchedule.Adaptive
module S = SSProve.Stopped
module D = SSProve.Distribution
module Ghost = Atlas.KeySchedule.ActiveGhostScore
open FStar.Real

type phase = | Writer | Reader | Flight | Stopped
let successor (p:phase) (ticks:pos) = if ticks = 1 then Stopped else
  match p with | Writer -> Reader | Reader -> Flight | _ -> p

type continuation (s:Type0) = phase -> nat -> I.boundary s -> A.code

let drive (#s:Type0) (client server:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (p:phase) (ticks:nat) (go:continuation s) (cut:I.boundary s) : A.code =
  match cut with
  | I.DriveAt w i offered cap remaining ->
    if i = server && (p = Writer || p = Reader) && ticks > 0 && cap <= w.output_left && w.work_left > 0 then
      (match w.at i with | Some c -> if c.live && c.side = N.Server then
         let v = commit w i c offered cap (min b.per_drive w.work_left) ticks blank in
         F.run client server b k a remaining v (F.next client server blank (go (successor p ticks) (ticks-1)))
       else go p ticks cut | None -> go p ticks cut)
    else go p ticks cut
  | I.Ended _ -> go p ticks cut

let resumes (client server:N.sid) (b:N.limits) (k:N.kernel E.local) (a:N.strategy)
  (st:T.state E.local{st.world.work_left > 0}) (u:N.world E.local{I.agrees (F.pair client server) st.world u})
  (blank:E.local) (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (ticks:pos) (p:phase{p == Writer \/ p == Reader})
  (remaining:nat) (go:continuation E.local) (step:S.handler TLS.Core.request TLS.Core.response TLS.Components.state)
  (state:TLS.Components.state) (test:S.result (bool & TLS.Components.state) -> Tot real) :
  Lemma (requires E.synchronized c.local /\ Step.enabled c.local.conn /\ c.local.pc == E.Server (K.Tick ticks) /\
    c.local.conn.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent)
    (ensures (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
      let q = E.server_install c.local n cap in let act = N.Drive server offered cap in
      let real = (T.driven k st server c n cap work act q).world in
      let branch = drive client server blank b k a p ticks go (I.DriveAt u server offered cap remaining) in
      D.expect (S.run branch step state) test ==
        Ghost.expect (I.until (F.pair client server) b k a remaining real)
          (F.score (F.next client server blank (go (successor p ticks) (ticks-1))) step state test))) =
  exact client server b k st u blank c offered cap ticks;
  assert (I.slot true (Some c) (u.at server));
  let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
  let q = E.server_install c.local n cap in
  let real = (T.driven k st server c n cap work (N.Drive server offered cap) q).world in
  let v = commit u server (Some?.v (u.at server)) offered cap work ticks blank in
  F.replay client server blank b k a remaining real v (go (successor p ticks) (ticks-1)) step state test

module Q = SSProve.QueryBound
module O = SSProve.Oracle

let bounded (#s:Type0) (client server:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (p:phase) (ticks:nat) (go:continuation s) (cut:I.boundary s) (n:nat) :
  Lemma (requires forall p' ticks' z. Q.bounded (go p' ticks' z) n)
    (ensures Q.bounded (drive client server blank b k a p ticks go cut) n) =
  match cut with | I.Ended _ -> () | I.DriveAt w i offered cap remaining ->
  if i = server && (p = Writer || p = Reader) && ticks > 0 && cap <= w.output_left && w.work_left > 0 then
    match w.at i with | None -> () | Some c -> if c.live && c.side = N.Server then (
      let v = commit w i c offered cap (min b.per_drive w.work_left) ticks blank in
      let law = I.until (F.pair client server) b k a remaining v in
      let next = F.next client server blank (go (successor p ticks) (ticks-1)) in
      Atlas.KeySchedule.ActiveTrafficFinished.no_calls #TLS.Core.request #TLS.Core.response law;
      Q.bind (O.sample law) next 0 n)

// The reader is dispatched only after a second scheduler cut. If the
// client is selected first, hand back the still-pending installation.
let installs (#s:Type0) (client server:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (ticks:nat) (go:continuation s) (z:I.boundary s) =
  let later (p:phase) (n:nat) (cut:I.boundary s) =
    if p = Reader then drive client server blank b k a Reader n go cut else go p n cut in
  drive client server blank b k a Writer ticks later z

let installs_bounded (#s:Type0) (client server:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (ticks:nat) (go:continuation s) (z:I.boundary s) (n:nat) :
  Lemma (requires forall p' ticks' cut. Q.bounded (go p' ticks' cut) n)
    (ensures Q.bounded (installs client server blank b k a ticks go z) n) =
  let later (p:phase) (t:nat) (cut:I.boundary s) =
    if p = Reader then drive client server blank b k a Reader t go cut else go p t cut in
  let each (p:phase) (t:nat) (cut:I.boundary s) : Lemma (Q.bounded (later p t cut) n) =
    if p = Reader then bounded client server blank b k a Reader t go cut n in
  FStar.Classical.forall_intro_3 each;
  bounded client server blank b k a Writer ticks later z n

module G = Atlas.KeySchedule.ActivePairHelloGame

let after_hello (#s:Type0) (client server:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (remaining:nat) (w:N.world s) (c:N.cell s) (offered:nat) (cap:nat{cap <= w.output_left})
  (work:nat{work <= w.work_left}) (hello_ticks:pos) (miss:A.code)
  (go:G.receipt -> A.answer -> A.answer -> continuation s) : Atlas.KeySchedule.ActivePairHandshakeKeys.resume =
  F.at_receipt client server b k a remaining w c offered cap work blank miss
    (fun out kc ks -> installs client server blank b k a (hello_ticks-1) (go out kc ks))

let after_hello_bounded (#s:Type0) (client server:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (remaining:nat) (w:N.world s) (c:N.cell s) (offered:nat) (cap:nat{cap <= w.output_left})
  (work:nat{work <= w.work_left}) (hello_ticks:pos) (miss:A.code)
  (go:G.receipt -> A.answer -> A.answer -> continuation s) (n:nat) :
  Lemma (requires Q.bounded miss n /\ (forall out kc ks p t z. Q.bounded (go out kc ks p t z) n))
    (ensures forall out kc ks. Q.bounded (after_hello client server blank b k a remaining w c offered cap work
      hello_ticks miss go out kc ks) n) =
  let next (out:G.receipt) (kc ks:A.answer) = installs client server blank b k a (hello_ticks-1) (go out kc ks) in
  introduce forall out kc ks z. Q.bounded (next out kc ks z) n with
    (installs_bounded client server blank b k a (hello_ticks-1) (go out kc ks) z n);
  F.bounded client server b k a remaining w c offered cap work blank miss next n
