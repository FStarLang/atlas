module Atlas.KeySchedule.ActiveGuardedLiveSource

module N = Atlas.KeySchedule.ActiveHandshake
module Live = Atlas.KeySchedule.ActiveLiveBinding
module Src = Atlas.KeySchedule.ActiveSigningSource
module Bound = Atlas.KeySchedule.ActiveLiveSource
module Init = Atlas.KeySchedule.ActiveInitializedProjection
module P = Atlas.KeySchedule.ActiveTraceProjection
module CS = TLS13.Spec.StateMachine
module A = Atlas.KeySchedule.ActiveAuthBranches
module S = Atlas.KeySchedule.ActiveCredentialScheduler
module Alias = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Birth = Atlas.KeySchedule.ActiveSessionStart
module D = SSProve.Distribution
module L = FStar.List.Tot

let guard (#s:Type0) (inv:Init.domain s) (p:s -> CS.connection_state) (v:N.kernel CS.connection_state) : Live.binding s =
  fun side intended x -> inv side x /\ Bound.guard p v side intended x

let initialized (#s:Type0) (#c:pos) (prov:U.provisioning c) (bs:list (Alias.binding prov))
  (inv:Init.domain s) (p:s -> CS.connection_state) (k:N.kernel s{k.credentials == Alias.directory bs /\ Init.initializes inv k})
  (v:N.kernel CS.connection_state{P.setup p k v /\ Src.initializes v}) (init:S.initializers s{S.initializes k init}) :
  Lemma (Live.initialized (guard inv p v) (L.map (S.publish prov) bs) init) =
  let names = L.map (S.publish prov) bs in let g = guard inv p v in Bound.initialized prov bs p k v init;
  introduce forall name. (match S.resolve name names with
    | None -> g N.Client None (init.client name)
    | Some x -> g N.Client (Some x.point) (init.client name) /\ g N.Server (Some x.point) (init.server name x.leaf x.point))
  with (
    S.lookup prov name bs;
    let establish (cell:N.cell s{Birth.from k cell name}) : Lemma (inv cell.side cell.local) =
      eliminate forall (x:N.cell s) nm. Birth.from k x nm ==> inv x.side x.local with cell name in
    match S.resolve name names,N.lookup name k.credentials with
    | None,None -> establish {N.side=N.Client;intended=None;local=init.client name;pending=TLS13.Bytes.empty;live=true}
    | Some x,Some cred ->
      establish {N.side=N.Client;intended=Some x.S.point;local=init.client name;pending=TLS13.Bytes.empty;live=true};
      establish {N.side=N.Server;intended=Some x.S.point;local=init.server name x.S.leaf x.S.point;pending=TLS13.Bytes.empty;live=true}
    | _,_ -> false_elim ())

let preserved (#s:Type0) (inv:Init.domain s) (p:s -> CS.connection_state) (v:N.kernel CS.connection_state)
  (k:N.kernel s{Init.implements inv k p (Src.contract v)}) :
  Lemma (Live.preserved (guard inv p v) k) =
  let g = guard inv p v in
  introduce forall (cell:N.cell s) h bs cap (w:pos). g cell.side cell.intended cell.local ==>
    D.supported (k.drive cell.side cell.local h bs cap w) (Live.continues g cell)
  with introduce _ ==> _ with (
    Init.at inv p (Src.contract v) k cell.side cell.local h bs cap w;
    let one (q:N.quantum s cell.side (TLS13.Bytes.length bs) cap) : Lemma
      (inv cell.side q.local' /\ Src.contract v cell.side (p cell.local) h bs cap w (P.quantum p q) ==> Live.continues g cell q) =
      if inv cell.side q.local' /\ Src.contract v cell.side (p cell.local) h bs cap w (P.quantum p q) /\ q.outcome == N.Running then
        match cell.side with | N.Client -> () | N.Server ->
        eliminate exists (src:A.source). Src.installed v src /\ cell.intended == Some (src.cred.verification_point <: N.point) /\
          (p cell.local).cs_model.model_config == src.cfg with (
          assert (Src.acts src (p cell.local) (P.quantum p q));
          introduce exists (r:A.source). Src.installed v r /\ cell.intended == Some (r.cred.verification_point <: N.point) /\
            (p q.local').cs_model.model_config == r.cfg with src and ()) in
    FStar.Classical.forall_intro one;
    D.supported_mono (k.drive cell.side cell.local h bs cap w)
      (fun q -> inv cell.side q.local' /\ Src.contract v cell.side (p cell.local) h bs cap w (P.quantum p q))
      (Live.continues g cell))
