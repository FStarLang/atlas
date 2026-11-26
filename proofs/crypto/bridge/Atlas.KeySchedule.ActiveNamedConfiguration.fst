module Atlas.KeySchedule.ActiveNamedConfiguration

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Names = Atlas.KeySchedule.ActiveSessionNames
module Sign = Atlas.KeySchedule.ActiveSigningSource
module A = Atlas.KeySchedule.ActiveAuthBranches
module P = Atlas.KeySchedule.ActiveTraceProjection
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module D = SSProve.Distribution

let config (cfg:CS.connection_config) (ep:E.local) = ep.conn.cs_model.model_config == cfg

private let preserved (k:N.kernel E.local) (v:N.kernel CS.connection_state{P.implements k E.project (Sign.contract v)})
  (src:A.source{Sign.installed v src}) : Lemma (Names.stable k N.Server (config src.cfg)) =
  let one (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap:nat) (fuel:pos) :
    Lemma (config src.cfg ep ==> D.supported (k.drive N.Server ep hist input cap fuel)
      (fun q -> q.outcome == N.Running ==> config src.cfg q.local')) =
    if config src.cfg ep then (
      let d = k.drive N.Server ep hist input cap fuel in
      let ok (q:N.quantum E.local N.Server (B.length input) cap) =
        Sign.contract v N.Server (E.project ep) hist input cap fuel (P.quantum E.project q) in
      P.implementation_at E.project (Sign.contract v) k N.Server ep hist input cap fuel;
      let each (q:N.quantum E.local N.Server (B.length input) cap) : Lemma (ok q ==> (q.outcome == N.Running ==> config src.cfg q.local')) =
        if ok q then assert (Sign.acts src ep.conn (P.quantum E.project q)) in
      FStar.Classical.forall_intro each; D.supported_mono d ok (fun q -> q.outcome == N.Running ==> config src.cfg q.local')) in
  introduce forall (ep:E.local) hist input cap (fuel:pos). config src.cfg ep ==>
    D.supported (k.drive N.Server ep hist input cap fuel) (fun q -> q.outcome == N.Running ==> config src.cfg q.local')
  with (one ep hist input cap fuel);
  assert (Names.stable k N.Server (config src.cfg)) by (FStar.Tactics.norm [delta_only [`%Names.stable]; iota; zeta]; FStar.Tactics.smt ())

let server (k:N.kernel E.local) (v:N.kernel CS.connection_state{P.setup E.project k v /\ Sign.initializes v /\
  P.implements k E.project (Sign.contract v)})
  (w:N.world E.local{Names.tracks k w}) (i:N.sid) (cell:N.cell E.local{w.at i == Some cell /\ cell.live /\ cell.side == N.Server})
  (name:B.bytes{Names.name N.Server i w.public_log == Some name}) (cred:N.credential{N.lookup name k.credentials == Some cred}) :
  Lemma (cell.local.conn.cs_model.model_config == (k.init_server name cred).conn.cs_model.model_config) =
  assert (Names.slot k w i);
  assert (Sign.initializer v name cred);
  eliminate exists (src:A.source). src.cred == cred /\ v.init_server name cred == CS.initial src.cfg with (
    introduce exists nm. N.lookup nm v.credentials == Some src.cred /\ v.init_server nm src.cred == CS.initial src.cfg with name and ();
    preserved k v src;
    assert (Names.born k N.Server name (config src.cfg));
    eliminate forall (p:E.local -> prop). Names.born k N.Server name p /\ Names.stable k N.Server p ==> p cell.local with (config src.cfg))

let identity (cfg:CS.connection_config) (cred:N.credential) =
  match cfg.config_server with | None -> False | Some x -> x.server_credential_identity == cred.identity

let directory (k:N.kernel E.local) =
  forall name cred. N.lookup name k.credentials == Some cred ==> identity (k.init_server name cred).conn.cs_model.model_config cred

let at_server (k:N.kernel E.local{directory k}) (v:N.kernel CS.connection_state{P.setup E.project k v /\ Sign.initializes v /\
  P.implements k E.project (Sign.contract v)}) (w:N.world E.local{Names.tracks k w}) (i:N.sid) :
  Lemma (forall (cell:N.cell E.local) name cred. w.at i == Some cell /\ cell.live /\ cell.side == N.Server /\
    Names.name N.Server i w.public_log == Some name /\ N.lookup name k.credentials == Some cred ==>
    (match cell.local.conn.cs_model.model_config.config_server with | Some cfg -> cfg.server_credential_identity == cred.N.identity | None -> False)) =
  introduce forall (cell:N.cell E.local) name cred. w.at i == Some cell /\ cell.live /\ cell.side == N.Server /\
    Names.name N.Server i w.public_log == Some name /\ N.lookup name k.credentials == Some cred ==>
    (match cell.local.conn.cs_model.model_config.config_server with | Some cfg -> cfg.server_credential_identity == cred.N.identity | None -> False)
  with (if w.at i == Some cell /\ cell.live /\ cell.side == N.Server /\ Names.name N.Server i w.public_log == Some name /\
    N.lookup name k.credentials == Some cred then server k v w i cell name cred)
