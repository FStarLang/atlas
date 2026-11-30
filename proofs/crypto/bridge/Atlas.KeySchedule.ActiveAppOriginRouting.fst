module Atlas.KeySchedule.ActiveAppOriginRouting

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module W = Atlas.KeySchedule.ActiveAppOriginWalk
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module GI = Atlas.KeySchedule.ActiveAppOriginIngress
module C = Atlas.KeySchedule.ActiveAppController
module F = Atlas.KeySchedule.ActiveAppFlightCache
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Refuse = Atlas.KeySchedule.ActiveAppRefusalCommand
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module Cmd = Atlas.KeySchedule.ActiveAppDispatchNormal
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module SZ = FStar.SizeT
module Risk = Atlas.KeySchedule.ActiveSharedRefresh
module DB = TLS.Components
module D = SSProve.Distribution
module RNG = Atlas.KeySchedule.RandomTrace

noeq type route = | Startup | Ingress : F.state -> route | Refresh : Plan.selection -> route | Refused | Remaining

let select (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (j:nat)
  (pc:F.state) (id offered cap:nat) : route =
  if SZ.v clock > 0 && Some? (Client.fresh id pc.base.log) then Startup else
  match I.prefix_tick pub clock rd j pc id offered cap with | Some s -> Ingress s | None ->
    if I.eligible_refresh pub clock rd xs pc id then
      (match Plan.select id pc.base.arrivals with | Some p -> Refresh p | None -> Remaining)
    else if Refuse.selected pub clock rd xs pc id then Refused else Remaining

let charge (x:Atlas.KeySchedule.X25519.functions) (policy:RNG.failure_policy) (pc:F.state) (db:DB.state) (xs:list nat) (r:route) (remaining:real) =
  match r with
  | Startup -> Atlas.KeySchedule.ActiveAppTurnRisk.charge x xs db
  | Refresh p -> G.refresh_charge x policy pc db xs p
  | Ingress _ | Refused -> 0.0R
  | Remaining -> remaining

private let refresh_cost (x:Atlas.KeySchedule.X25519.functions) (policy:RNG.failure_policy) (pc:F.state) (db:DB.state)
  (xs:list nat) (p:Plan.selection) (r:route{r == Refresh p}) (remaining:real) :
  Lemma (charge x policy pc db xs r remaining == G.refresh_charge x policy pc db xs p) =
  assert (charge x policy pc db xs r remaining == G.refresh_charge x policy pc db xs p) by (
    FStar.Tactics.grewrite (quote r) (quote (Refresh p));
    FStar.Tactics.norm [delta_only [`%charge];iota;zeta];
    FStar.Tactics.trefl ())

let drive (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n)
  (clock:SZ.t) (tail:N.kernel Ep.local{Atlas.KeySchedule.X25519.realizes f.x /\ Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.p256})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (expand:Atlas.KeySchedule.ActiveAppProtectedWrite.expansions)
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.pr}) (rest:CW.drive e)
  (z:W.state e{Client.both pub clock f.reader e.kernel (fst (fst z)).world})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap)}) (remaining:real)
  (other:(_:unit{Remaining? (select pub clock f.reader (Reg.leaves (Alias.directory bs)) e.index (F.control e z) id offered cap)} ->
    Tot (d:D.dist (W.branch e){G.coupled e (Cmd.dispatch keys bs f clock expand limit e rest) z (N.Drive id offered cap) remaining d}))) :
  Tot (d:D.dist (W.branch e){let pc = F.control e z in
    G.coupled e (Cmd.dispatch keys bs f clock expand limit e rest) z (N.Drive id offered cap)
      (charge f.x f.policy pc (snd (fst z)) (C.shares e (fst z)) (select pub clock f.reader (Reg.leaves (Alias.directory bs)) e.index pc id offered cap) remaining) d}) =
  let pc = F.control e z in let xs = Reg.leaves (Alias.directory bs) in
  if SZ.v clock > 0 && Some? (Client.fresh id pc.base.log) then G.startup keys bs f clock tail () expand limit e rest z id offered cap
  else match I.prefix_tick pub clock f.reader e.index pc id offered cap with
  | Some s -> GI.prefix keys bs f clock tail () expand e limit rest z id offered cap s
  | None -> if I.eligible_refresh pub clock f.reader xs pc id then
    (match Plan.select id pc.base.arrivals with | Some p ->
      assert (select pub clock f.reader xs e.index pc id offered cap == Refresh p);
      refresh_cost f.x f.policy pc (snd (fst z)) (C.shares e (fst z)) p (select pub clock f.reader xs e.index pc id offered cap) remaining;
      G.refresh keys bs f clock tail () expand e limit rest z id offered cap p
     | None -> other ())
    else if Refuse.selected pub clock f.reader xs pc id then G.refusal keys bs f clock tail () expand e limit rest z id offered cap
    else other ()
