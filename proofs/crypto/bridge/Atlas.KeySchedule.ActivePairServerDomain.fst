module Atlas.KeySchedule.ActivePairServerDomain

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module CS = TLS13.Spec.StateMachine
module T = Atlas.KeySchedule.ActiveChronology
module P = Atlas.KeySchedule.ActiveTraceProjection
module G = Atlas.KeySchedule.ActiveInitializedProjection
module S = Atlas.KeySchedule.ActiveSigningSource
module A = Atlas.KeySchedule.ActiveAuthBranches
module Names = Atlas.KeySchedule.ActiveSessionNames
module Cfg = Atlas.KeySchedule.ActiveNamedConfiguration
module Birth = Atlas.KeySchedule.ActiveSessionStart
module B = TLS13.Bytes
module D = SSProve.Distribution

let guarded (inv:G.domain E.local) (k:N.kernel E.local) (v:N.kernel CS.connection_state) =
  G.initializes inv k /\ G.implements inv k E.project (S.contract v)

let admissible (k:N.kernel E.local) (v:N.kernel CS.connection_state) =
  P.implements k E.project (S.contract v) \/ (exists inv. guarded inv k v)

let history (k:N.kernel E.local) (v:N.kernel CS.connection_state{admissible k v}) (st:T.state E.local{T.invariant k st}) :
  Lemma (P.steps (S.contract v) (P.trace E.project st.past)) =
  if P.implements k E.project (S.contract v) then P.project_steps E.project (S.contract v) k st.past
  else eliminate exists inv. guarded inv k v with (G.history inv E.project (S.contract v) k st.past)

private let local (inv:G.domain E.local) (src:A.source) (ep:E.local) = inv N.Server ep /\ Cfg.config src.cfg ep

private let stable (inv:G.domain E.local) (k:N.kernel E.local) (v:N.kernel CS.connection_state{guarded inv k v})
  (src:A.source{S.installed v src}) : Lemma (Names.stable k N.Server (local inv src)) =
  let pred = local inv src in
  introduce forall (ep:E.local) h input cap (work:pos). pred ep ==>
    D.supported (k.drive N.Server ep h input cap work) (fun q -> q.outcome == N.Running ==> pred q.local')
  with introduce _ ==> _ with (
    let d = k.drive N.Server ep h input cap work in
    let ok (q:N.quantum E.local N.Server (B.length input) cap) =
      inv N.Server q.local' /\ S.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q) in
    G.at inv E.project (S.contract v) k N.Server ep h input cap work;
    let one (q:N.quantum E.local N.Server (B.length input) cap) : Lemma (ok q ==> (q.outcome == N.Running ==> pred q.local')) =
      if ok q then assert (S.acts src ep.conn (P.quantum E.project q)) in
    FStar.Classical.forall_intro one; D.supported_mono d ok (fun q -> q.outcome == N.Running ==> pred q.local'));
  assert (Names.stable k N.Server pred) by
    (FStar.Tactics.norm [delta_only [`%Names.stable];iota;zeta]; FStar.Tactics.smt ())

let configuration (k:N.kernel E.local) (v:N.kernel CS.connection_state{admissible k v /\
  P.setup E.project k v /\ S.initializes v}) (w:N.world E.local{Names.tracks k w}) (i:N.sid)
  (cell:N.cell E.local{w.at i == Some cell /\ cell.live /\ cell.side == N.Server})
  (name:B.bytes{Names.name N.Server i w.public_log == Some name}) (cred:N.credential{N.lookup name k.credentials == Some cred}) :
  Lemma (cell.local.conn.cs_model.model_config == (k.init_server name cred).conn.cs_model.model_config) =
  if P.implements k E.project (S.contract v) then Cfg.server k v w i cell name cred
  else eliminate exists inv. guarded inv k v with (
    let initial = k.init_server name cred in
    let c:N.cell E.local = {side=N.Server;intended=Some cred.verification_point;local=initial;pending=B.empty;live=true} in
    assert (Birth.from k c name);
    eliminate forall (x:N.cell E.local) nm. Birth.from k x nm ==> inv x.side x.local with c name;
    assert (S.initializer v name cred /\ Names.slot k w i);
    eliminate exists (src:A.source). src.cred == cred /\ v.init_server name cred == CS.initial src.cfg with (
      introduce exists nm. N.lookup nm v.credentials == Some src.cred /\ v.init_server nm src.cred == CS.initial src.cfg with name and ();
      stable inv k v src;
      assert (Names.born k N.Server name (local inv src));
      eliminate forall (p:E.local -> prop). Names.born k N.Server name p /\ Names.stable k N.Server p ==> p cell.local with (local inv src)))

let server (k:N.kernel E.local{Cfg.directory k}) (v:N.kernel CS.connection_state{admissible k v /\
  P.setup E.project k v /\ S.initializes v}) (w:N.world E.local{Names.tracks k w}) (i:N.sid)
  (cell:N.cell E.local{w.at i == Some cell /\ cell.live /\ cell.side == N.Server})
  (name:B.bytes{Names.name N.Server i w.public_log == Some name}) (cred:N.credential{N.lookup name k.credentials == Some cred}) :
  Lemma (Cfg.identity cell.local.conn.cs_model.model_config cred) =
  configuration k v w i cell name cred

let at_server (k:N.kernel E.local{Cfg.directory k}) (v:N.kernel CS.connection_state{admissible k v /\
  P.setup E.project k v /\ S.initializes v}) (w:N.world E.local{Names.tracks k w}) (i:N.sid) :
  Lemma (forall (c:N.cell E.local) name cred. w.at i == Some c /\ c.live /\ c.side == N.Server /\
    Names.name N.Server i w.public_log == Some name /\ N.lookup name k.credentials == Some cred ==>
    Cfg.identity c.local.conn.cs_model.model_config cred) =
  introduce forall (c:N.cell E.local) name cred. w.at i == Some c /\ c.live /\ c.side == N.Server /\
    Names.name N.Server i w.public_log == Some name /\ N.lookup name k.credentials == Some cred ==>
    Cfg.identity c.local.conn.cs_model.model_config cred with introduce _ ==> _ with server k v w i c name cred
