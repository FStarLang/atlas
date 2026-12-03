module Atlas.KeySchedule.ActiveAppServerSourced

// Every cell of every reachable world satisfies the classical server
// projection domain, and each live server cell carries the configuration
// of an installed signing source. Unlike `T.invariant`, this is a fact
// about the world alone, so it survives `ReachableCells.matches` and can
// join a backed-walk domain. Established at Start from the kernel's
// initializers and preserved on Drive by the verified kernel contract.

module Server = Atlas.KeySchedule.ActiveClassicalServerProjection
module Src = Atlas.KeySchedule.ActiveSigningSource
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Birth = Atlas.KeySchedule.ActiveSessionStart
module P = Atlas.KeySchedule.ActiveTraceProjection
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Cells = Atlas.KeySchedule.ActiveAppReachableCells
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module CS = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module B = TLS13.Bytes

#set-options "--fuel 1 --ifuel 1"

let held (v:N.kernel CS.connection_state) (c:N.cell E.local) : prop =
  Server.domain v c.side c.local /\ (c.side == N.Server /\ c.live ==> (exists src. Server.bound v c.local src))

let sourced (v:N.kernel CS.connection_state) (w:N.world E.local) : prop =
  forall i (c:N.cell E.local). w.at i == Some c ==> held v c

let facts (v:N.kernel CS.connection_state) (k:N.kernel E.local) : prop =
  P.setup E.project k v /\ Src.initializes v /\ Guard.initializes (Server.domain v) k /\
  Guard.implements (Server.domain v) k E.project (Src.contract v)

let initial (v:N.kernel CS.connection_state) (b:N.limits) : Lemma (sourced v (N.initial #E.local b)) = ()

private let born (v:N.kernel CS.connection_state) (k:N.kernel E.local{facts v k})
  (name:TLS13.Types.hostname) (cred:N.credential)
  : Lemma (requires N.lookup name k.credentials == Some cred)
    (ensures exists src. Server.bound v (k.init_server name cred) src) =
  eliminate forall nm cr. Src.initializer v nm cr with name cred;
  eliminate exists (src:Auth.source). src.cred == cred /\ v.init_server name cred == CS.initial src.cfg with (
    introduce exists nm. N.lookup nm v.credentials == Some src.cred /\
      v.init_server nm src.cred == CS.initial src.cfg with name and ();
    assert (E.project (k.init_server name cred) == CS.initial src.cfg);
    assert (Server.bound v (k.init_server name cred) src))

private let fresh (v:N.kernel CS.connection_state) (k:N.kernel E.local{facts v k}) (c:N.cell E.local) (name:TLS13.Types.hostname)
  : Lemma (requires Birth.from k c name /\ c.live) (ensures held v c) =
  eliminate forall (cell:N.cell E.local) nm. Birth.from k cell nm ==> Server.domain v cell.side cell.local with c name;
  match c.side,N.lookup name k.credentials with
  | N.Server,Some cred -> born v k name cred
  | _ -> ()

private let driven (v:N.kernel CS.connection_state) (k:N.kernel E.local{facts v k}) (c:N.cell E.local{held v c /\ c.live})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) (q:N.quantum E.local c.side (B.length input) cap)
  : Lemma (requires Server.domain v c.side q.local' /\
      Src.contract v c.side (E.project c.local) h input cap work (P.quantum E.project q))
    (ensures held v ({c with local=q.local'; live=(q.outcome = N.Running)})) =
  if c.side = N.Server && q.outcome = N.Running then
    eliminate exists src. Server.bound v c.local src with (
      eliminate forall (s:Auth.source). Src.installed v s /\ (E.project c.local).cs_model.model_config == s.cfg ==>
        Src.acts s (E.project c.local) (P.quantum E.project q) with src;
      assert (Server.bound v q.local' src))

private let put (v:N.kernel CS.connection_state) (w:N.world E.local{sourced v w}) (i:N.sid) (c:N.cell E.local{held v c}) :
  Lemma (sourced v (N.put w i c)) = ()

let round (v:N.kernel CS.connection_state) (b:N.limits) (k:N.kernel E.local{facts v k})
  (w:N.world E.local{sourced v w}) (a:N.action) :
  Lemma (D.supported (N.step b k w a) (sourced v)) =
  match a with
  | N.Start role name ->
    if w.next >= b.sessions then () else (
    let w' = {w with N.next=w.N.next+1} in
    match role,N.lookup name k.credentials with
    | N.Client,None -> let c = {N.side=N.Client;intended=None;local=k.init_client name;pending=B.empty;live=true} in
      fresh v k c name; put v w' w.next c
    | N.Client,Some cred -> let c = {N.side=N.Client;intended=Some cred.N.verification_point;local=k.init_client name;pending=B.empty;live=true} in
      fresh v k c name; put v w' w.next c
    | N.Server,None -> ()
    | N.Server,Some cred -> let c = {N.side=N.Server;intended=Some cred.N.verification_point;local=k.init_server name cred;pending=B.empty;live=true} in
      fresh v k c name; put v w' w.next c)
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Feed i bytes -> (match w.at i with | None -> () | Some c ->
    assert (held v c); if c.live && B.length bytes <= w.input_left then put v {w with N.input_left=w.input_left - B.length bytes} i ({c with N.pending=B.append c.pending bytes}))
  | N.Disconnect i -> (match w.at i with | None -> () | Some c -> assert (held v c); put v w i ({c with N.live=false}))
  | N.Drive i offered cap -> match w.at i with | None -> () | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      assert (held v c);
      let av = min offered (B.length c.pending) in let work = min b.per_drive w.work_left in
      let input = B.take av c.pending in
      let law = k.drive c.side c.local w.rng input cap work in let answer = N.drive_answer w i c av cap work a in
      Guard.at (Server.domain v) E.project (Src.contract v) k c.side c.local w.rng input cap work;
      let each (q:N.quantum E.local c.side av cap) : Lemma
        (Server.domain v c.side q.local' /\ Src.contract v c.side (E.project c.local) w.rng input cap work (P.quantum E.project q) ==>
          D.supported (answer q) (sourced v)) =
        introduce Server.domain v c.side q.local' /\ Src.contract v c.side (E.project c.local) w.rng input cap work (P.quantum E.project q) ==>
          D.supported (answer q) (sourced v) with (
          Chain.drive_table w i c av cap work q;
          driven v k c w.rng input cap work q) in
      FStar.Classical.forall_intro each;
      D.supported_mono law
        (fun q -> Server.domain v c.side q.local' /\ Src.contract v c.side (E.project c.local) w.rng input cap work (P.quantum E.project q))
        (fun q -> D.supported (answer q) (sourced v));
      D.supported_bind law answer (sourced v);
      N.scheduled_drive b k w i c offered cap)

let step (v:N.kernel CS.connection_state) (b:N.limits) (k:N.kernel E.local{facts v k})
  (st:T.state E.local{sourced v st.world}) (a:N.action) :
  Lemma (D.supported (T.step b k st a) (fun u -> sourced v u.T.world)) =
  round v b k st.world a;
  Atlas.KeySchedule.ActivePairStartupResidual.pull (T.step b k st a) (fun u -> u.T.world) (sourced v)

let transfer (v:N.kernel CS.connection_state) (x:T.state E.local{sourced v x.world}) (y:T.state E.local{Cells.matches x y}) :
  Lemma (sourced v y.world) =
  introduce forall i. x.world.at i == y.world.at i with Cells.cell x y i
