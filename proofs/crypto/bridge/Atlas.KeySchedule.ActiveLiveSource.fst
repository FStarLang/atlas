module Atlas.KeySchedule.ActiveLiveSource

module Live = Atlas.KeySchedule.ActiveLiveBinding
module N = Atlas.KeySchedule.ActiveHandshake
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module Alias = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module X = Atlas.KeySchedule.ActiveTraceProjection
module Src = Atlas.KeySchedule.ActiveSigningSource
module A = Atlas.KeySchedule.ActiveAuthBranches
module CS = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module B = TLS13.Bytes
module L = FStar.List.Tot
module Mon = Atlas.KeySchedule.ActiveOnlineReport

let route (#s:Type0) (#c:pos) (names:list (S.published c)) (cell:N.cell s) =
  match cell.side,cell.intended with | N.Server,Some p -> Mon.slot names p | _,_ -> None

let guard (#s:Type0) (project:s -> CS.connection_state) (v:N.kernel CS.connection_state) : Live.binding s =
  fun role intended local -> match role with
    | N.Client -> True
    | N.Server -> exists (src:A.source). Src.installed v src /\ intended == Some src.cred.verification_point /\
      (project local).cs_model.model_config == src.cfg

let signing_slot (#s:Type0) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (project:s -> CS.connection_state) (v:N.kernel CS.connection_state{v.credentials == Alias.directory bs})
  (cell:N.cell s{cell.side == N.Server /\ guard project v cell.side cell.intended cell.local})
  : Lemma (exists (b:Alias.binding prov) (src:A.source). L.memP b bs /\ Src.installed v src /\
    route (L.map (S.publish prov) bs) cell == Some b.slot /\
    cell.intended == Some (prov.cred b.slot).verification_point /\ src.cred == Alias.credential b /\
    src.signer == prov.signer b.slot /\ (project cell.local).cs_model.model_config == src.cfg) =
  eliminate exists (src:A.source). Src.installed v src /\ cell.intended == Some src.cred.verification_point /\
    (project cell.local).cs_model.model_config == src.cfg with (
    eliminate exists name. N.lookup name v.credentials == Some src.cred /\ v.init_server name src.cred == CS.initial src.cfg with (
      let b = Alias.registered prov bs name src.cred in
      Alias.signing prov b;
      Mon.routed prov bs b;
      let routed:A.source = {src with signer=prov.signer b.slot} in
      introduce exists (a:Alias.binding prov) (r:A.source). L.memP a bs /\ Src.installed v r /\
        route (L.map (S.publish prov) bs) cell == Some a.slot /\
        cell.intended == Some (prov.cred a.slot).verification_point /\ r.cred == Alias.credential a /\
        r.signer == prov.signer a.slot /\ (project cell.local).cs_model.model_config == r.cfg with b routed and ()))

let initialized (#s:Type0) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (project:s -> CS.connection_state) (k:N.kernel s{k.credentials == Alias.directory bs})
  (v:N.kernel CS.connection_state{X.setup project k v /\ Src.initializes v}) (init:S.initializers s{S.initializes k init})
  : Lemma (Live.initialized (guard project v) (L.map (S.publish prov) bs) init) =
  let names = L.map (S.publish prov) bs in
  introduce forall name. (match S.resolve name names with
    | None -> guard project v N.Client None (init.client name)
    | Some x -> guard project v N.Client (Some x.point) (init.client name) /\
      guard project v N.Server (Some x.point) (init.server name x.leaf x.point))
  with (
    S.lookup prov name bs;
    match S.resolve name names,N.lookup name v.credentials with
    | Some x,Some cred ->
      eliminate forall nm cr. Src.initializer v nm cr with name cred;
      eliminate exists (src:A.source). src.cred == cred /\ v.init_server name cred == CS.initial src.cfg with (
        introduce exists nm. N.lookup nm v.credentials == Some src.cred /\ v.init_server nm src.cred == CS.initial src.cfg
          with name and ();
        introduce exists (a:A.source). Src.installed v a /\ Some x.S.point == Some a.cred.verification_point /\
          (project (init.server name x.S.leaf x.S.point)).cs_model.model_config == a.cfg with src and ())
    | None,None -> () | _,_ -> false_elim ())

let preserved (#s:Type0) (project:s -> CS.connection_state) (v:N.kernel CS.connection_state)
  (k:N.kernel s{X.implements k project (Src.contract v)})
  : Lemma (Live.preserved (guard project v) k) =
  let g = guard project v in
  introduce forall (cell:N.cell s) hist bytes cap (fuel:pos). g cell.side cell.intended cell.local ==>
    D.supported (k.drive cell.side cell.local hist bytes cap fuel) (Live.continues g cell)
  with (if g cell.side cell.intended cell.local then (
    let d = k.drive cell.side cell.local hist bytes cap fuel in
    match cell.side with
    | N.Client -> D.supported_all d (Live.continues g cell)
    | N.Server ->
      let pred (q:N.quantum s cell.side (B.length bytes) cap) =
        Src.contract v cell.side (project cell.local) hist bytes cap fuel (X.quantum project q) in
      X.implementation_at project (Src.contract v) k cell.side cell.local hist bytes cap fuel;
      eliminate exists (src:A.source). Src.installed v src /\ cell.intended == Some src.cred.verification_point /\
        (project cell.local).cs_model.model_config == src.cfg with (
        let one (q:N.quantum s cell.side (B.length bytes) cap) : Lemma (pred q ==> Live.continues g cell q) =
          if pred q && q.outcome = N.Running then (
            assert (Src.acts src (project cell.local) (X.quantum project q));
            introduce exists (a:A.source). Src.installed v a /\ cell.intended == Some a.cred.verification_point /\
              (project q.local').cs_model.model_config == a.cfg with src and ()) in
        FStar.Classical.forall_intro one;
        D.supported_mono d pred (Live.continues g cell))))
