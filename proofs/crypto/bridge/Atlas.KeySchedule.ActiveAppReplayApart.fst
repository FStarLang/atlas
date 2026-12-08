module Atlas.KeySchedule.ActiveAppReplayApart

#set-options "--z3rlimit_factor 4"

// The replay walk with apart (P-256/hybrid) server sessions intercepted.
// The domain strengthens `ReplayWalk.replay` with the world-level source
// invariant (`ActiveAppServerSourced`). An apart session is found from the
// public log through the server ingress replay, which `replay` already
// tracks; its drives are silent by the verified kernel contract. The
// turns and costs are those of the tail-dispatched replay walk, unchanged.

open FStar.Real
module AW = Atlas.KeySchedule.ActiveAppApartWalk
module St = Atlas.KeySchedule.ActiveAppApartStore
module AD = Atlas.KeySchedule.ActiveServerApartDrive
module AS = Atlas.KeySchedule.ActiveServerApartStable
module SS = Atlas.KeySchedule.ActiveAppServerSourced
module Live = Atlas.KeySchedule.ActiveAppServerLive
module Server = Atlas.KeySchedule.ActiveClassicalServerProjection
module RW = Atlas.KeySchedule.ActiveAppReplayWalk
module TD = Atlas.KeySchedule.ActiveAppServerTailDispatch
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module RD = Atlas.KeySchedule.ActiveAppReplayDomain
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Tag = Atlas.KeySchedule.ActiveAppApartTag
module Cells = Atlas.KeySchedule.ActiveAppReachableCells
module Origin = Atlas.KeySchedule.ActiveAppOriginWalk
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module RS = Atlas.KeySchedule.ActiveAppReadSim
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module CS = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module B = TLS13.Bytes
module SZ = FStar.SizeT
module SP = Atlas.KeySchedule.ActiveAppServerPresence
module PL = Atlas.KeySchedule.ActiveAppPresenceLeaves
module PK = Atlas.KeySchedule.ActiveAppPresenceKeeps
module PR = Atlas.KeySchedule.ActiveAppPresenceRoutes
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module AP = Atlas.KeySchedule.ActiveAppApartState
module SC = Atlas.KeySchedule.ActiveAppServerComplete
module SF = Atlas.KeySchedule.ActiveAppServerFull
module Q = Atlas.KeySchedule.ActiveAppQuiet

#set-options "--fuel 1 --ifuel 1"

let conj (e:C.setup) (d1 d2:BW.domain e) : d:BW.domain e{(forall st. d.BW.ok st <==> d1.BW.ok st /\ d2.BW.ok st) /\
    (forall s. d.BW.hold s == (d1.BW.hold s && d2.BW.hold s))} =
  let ok (st:T.state Ep.local) : prop = d1.BW.ok st /\ d2.BW.ok st in
  let start () : Lemma (ok (fst (fst (Origin.initial e)))) = d1.BW.start (); d2.BW.start () in
  let accepts (st:T.state Ep.local{ok st}) (a:N.action) (u:T.state Ep.local) : b:bool{b ==> ok u} =
    d1.BW.accepts st a u && d2.BW.accepts st a u in
  let round (st:T.state Ep.local{ok st}) (a:N.action) :
    Lemma (D.supported (T.step e.C.limits e.C.kernel st a) (fun u -> accepts st a u)) =
    let d = T.step e.C.limits e.C.kernel st a in
    d1.BW.round st a; d2.BW.round st a;
    D.supported_conj d (fun u -> d1.BW.accepts st a u) (fun u -> d2.BW.accepts st a u);
    D.supported_mono d (fun u -> d1.BW.accepts st a u /\ d2.BW.accepts st a u) (fun u -> accepts st a u) in
  let hold (s:F.state) : bool = d1.BW.hold s && d2.BW.hold s in
  let hold_start () : Lemma (hold (F.control e (Origin.initial e))) = d1.BW.hold_start (); d2.BW.hold_start () in
  let hold_quiet (z:Origin.state e{ok (fst (fst z)) /\ hold (F.control e z)}) (a:N.action{not (CW.enabled e (F.control e z) a)}) :
    Lemma (hold (F.control e (F.quiet e z a))) = d1.BW.hold_quiet z a; d2.BW.hold_quiet z a in
  let tag (log:N.history) (j:N.sid) : bool = d1.BW.tag log j || d2.BW.tag log j in
  let tag_step (log:N.history) (j:N.sid) (a:N.action) (r:N.reply) :
    Lemma (requires tag log j /\ (match a,r with | N.Start _ _,N.Started i -> i <> j | _ -> True))
      (ensures tag ((a,r)::log) j) =
    if d1.BW.tag log j then d1.BW.tag_step log j a r else d2.BW.tag_step log j a r in
  let full (w:N.world Ep.local) (st:St.store) : bool = d1.BW.full w st && d2.BW.full w st in
  let full_start () : Lemma (full (fst (fst (Origin.initial e))).T.world []) = d1.BW.full_start (); d2.BW.full_start () in
  {BW.ok=ok;BW.start=start;BW.accepts=accepts;BW.round=round;BW.hold=hold;BW.hold_start=hold_start;BW.hold_quiet=hold_quiet;
   BW.tag=tag;BW.tag_step=tag_step;BW.full=full;BW.full_start=full_start}

let sourced (v:N.kernel CS.connection_state) (e:C.setup{SS.facts v e.C.kernel}) :
  d:BW.domain e{forall st. d.BW.ok st <==> SS.sourced v st.T.world} =
  let ok (st:T.state Ep.local) : prop = SS.sourced v st.T.world in
  let start () : Lemma (ok (fst (fst (Origin.initial e)))) =
    SS.initial v e.C.limits; assert ((fst (fst (Origin.initial e))).T.world == N.initial e.C.limits) in
  let round (st:T.state Ep.local{ok st}) (a:N.action) :
    Lemma (D.supported (T.step e.C.limits e.C.kernel st a) ok) = SS.step v e.C.limits e.C.kernel st a in
  let transfer (x:T.state Ep.local{ok x}) (y:T.state Ep.local{Cells.matches x y}) : Lemma (ok y) = SS.transfer v x y in
  Cells.domain e ok start round transfer

unfold let profiled (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n) (sh:Tl.shape) (tail:N.kernel Ep.local) =
  TD.profiled f sh tail

unfold type tail_kernel = tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements
  Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec}

unfold type setup (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:tail_kernel) (v:N.kernel CS.connection_state) =
  e:C.setup{not TLS13.KEX.client_offers_hybrid /\ e.C.kernel == End.kernel keys bs f clock tail () /\ e.C.pub == pub /\ e.C.dh == f.End.x /\
    Atlas.KeySchedule.Primitives.agrees n e.C.pr /\ Atlas.KeySchedule.Transcript.agrees n e.C.parse /\ SS.facts v e.C.kernel /\
    Atlas.KeySchedule.ActiveClassicalPreplay.bounded_directory (Alias.directory bs)}

let domain (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{profiled f sh tail}) (v:N.kernel CS.connection_state) (e:setup keys bs f clock tail v) :
  d:BW.domain e{(forall st. d.BW.ok st <==> ((RW.replay keys bs f clock tail sh profile e).BW.ok st /\ SS.sourced v st.T.world) /\
    Live.ok pub clock f.End.reader st) /\
    (forall s. d.BW.hold s == SP.hold pub clock f.End.reader (Reg.leaves (Alias.directory bs)) s) /\
    d.BW.full == SC.full pub clock f.End.reader (Reg.leaves (Alias.directory bs)) /\ d.BW.tag == Tag.tag pub clock f.End.reader} =
  I.provisioned keys bs f clock tail ();
  let base = conj e (conj e (RW.replay keys bs f clock tail sh profile e) (sourced v e)) (Live.domain e clock f.End.reader ()) in
  let xs = Reg.leaves (Alias.directory bs) in let rd = f.End.reader in
  let hold (s:F.state) : bool = SP.hold pub clock rd xs s in
  let hold_start () : Lemma (hold (F.control e (Origin.initial e))) =
    SP.initial pub clock rd xs (F.control e (Origin.initial e)) in
  let hold_quiet (z:Origin.state e{base.BW.ok (fst (fst z)) /\ hold (F.control e z)})
    (a:N.action{not (CW.enabled e (F.control e z) a)}) : Lemma (hold (F.control e (F.quiet e z a))) =
    let s = F.control e z in
    PL.administrative pub clock rd xs e s a;
    PL.rets_run (PL.holds pub clock rd xs) (F.administrative e s a) (C.step e) (snd (fst z));
    let _ = F.quiet e z a in () in
  let full_start () : Lemma (SC.full pub clock rd xs (fst (fst (Origin.initial e))).T.world []) =
    assert ((fst (fst (Origin.initial e))).T.world == N.initial e.C.limits) in
  {base with BW.hold=hold;BW.hold_start=hold_start;BW.hold_quiet=hold_quiet;
    BW.tag=Tag.tag pub clock f.End.reader;BW.tag_step=Tag.tag_step pub clock f.End.reader;
    BW.full=SC.full pub clock rd xs;BW.full_start=full_start}

let held_of (x:option I.image) : option St.held =
  match x with
  | Some img -> if AS.apart img.I.ep.Ep.conn then Some (img.I.ep,img.I.pending) else None
  | None -> None

let known (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (pc:F.state) (i:N.sid) : option St.held =
  held_of (I.replay pub clock rd i pc.F.base.C.log)

private let held_fits (x:option I.image) (c:option (N.cell Ep.local)) :
  Lemma (requires I.agrees x c) (ensures (match held_of x with None -> True | Some h -> St.fits c h)) =
  match x with
  | None -> ()
  | Some img -> let Some cell = c in assert (St.same_local cell.N.local img.I.ep)

let sound (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{profiled f sh tail}) (v:N.kernel CS.connection_state) (e:setup keys bs f clock tail v)
  (z:BW.state e (domain keys bs f clock tail sh profile v e)) (i:N.sid) :
  Lemma (match known pub clock f.End.reader (F.control e z) i with
    | None -> True | Some h -> St.fits ((fst (fst z)).T.world.N.at i) h) =
  let st = fst (fst z) in
  assert ((RW.replay keys bs f clock tail sh profile e).BW.ok st);
  assert (RD.domain pub clock f.End.reader e.C.kernel st.T.world);
  assert ((F.control e z).F.base == C.observed e.C.index st);
  assert (I.agrees (I.replay pub clock f.End.reader i st.T.world.N.public_log) (st.T.world.N.at i));
  held_fits (I.replay pub clock f.End.reader i st.T.world.N.public_log) (st.T.world.N.at i)

let silence (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{profiled f sh tail}) (v:N.kernel CS.connection_state) (e:setup keys bs f clock tail v)
  (z:BW.state e (domain keys bs f clock tail sh profile v e)) (i:N.sid)
  (c:N.cell Ep.local{(fst (fst z)).T.world.N.at i == Some c /\ c.N.live /\ c.N.side == N.Server /\ AS.apart c.N.local.Ep.conn})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (fuel:pos) :
  Lemma (D.supported (e.C.kernel.N.drive N.Server c.N.local h input cap fuel) AD.result) =
  let st = fst (fst z) in
  assert (SS.sourced v st.T.world); assert (SS.held v c);
  let k = e.C.kernel in
  eliminate exists src. Server.bound v c.N.local src
  with (
    AD.sourced v (Server.domain v) k c.N.local src h input cap fuel;
    D.supported_mono (k.N.drive N.Server c.N.local h input cap fuel)
      (fun q -> Server.domain v N.Server q.N.local' /\ AD.result q) AD.result)

#push-options "--z3rlimit 40"
let full_plain (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{profiled f sh tail}) (v:N.kernel CS.connection_state) (e:setup keys bs f clock tail v)
  (z:BW.state e (domain keys bs f clock tail sh profile v e))
  (st:St.store{St.sound (fst (fst z)).T.world st /\
    AW.tagged (domain keys bs f clock tail sh profile v e).BW.tag (fst (fst z)).T.world.N.public_log st /\
    (domain keys bs f clock tail sh profile v e).BW.full (fst (fst z)).T.world st})
  (a:N.action{None? (AW.intercept e (known pub clock f.End.reader) (F.control e z,st) a)}) :
  Lemma (D.supported (T.step e.C.limits e.C.kernel (fst (fst z)) a)
    (AW.fulfilled (domain keys bs f clock tail sh profile v e) st a)) =
  let x = fst (fst z) in let w = x.T.world in let g = Tl.limit_of f in
  let xs = Reg.leaves (Alias.directory bs) in
  assert ((RW.replay keys bs f clock tail sh profile e).BW.ok x);
  assert (RD.domain pub clock f.End.reader e.C.kernel w);
  assert ((F.control e z).F.base == C.observed e.C.index x);
  assert ((End.kernel keys bs g clock tail ()).N.credentials == Alias.directory bs);
  Q.decide e.C.limits e.C.kernel w (Q.replay e.C.limits w.N.public_log) a;
  SF.stepped keys bs g clock tail () e.C.limits x st a;
  assert (e.C.kernel == End.kernel keys bs g clock tail ());
  D.supported_mono (T.step e.C.limits (End.kernel keys bs g clock tail ()) x a)
    (fun u -> SF.fills pub clock g.End.reader (Reg.leaves (Alias.directory bs)) st a u.T.world)
    (AW.fulfilled (domain keys bs f clock tail sh profile v e) st a)
#pop-options

let full_grab (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{profiled f sh tail}) (v:N.kernel CS.connection_state) (e:setup keys bs f clock tail v)
  (z:BW.state e (domain keys bs f clock tail sh profile v e))
  (st:St.store{St.sound (fst (fst z)).T.world st /\
    AW.tagged (domain keys bs f clock tail sh profile v e).BW.tag (fst (fst z)).T.world.N.public_log st /\
    (domain keys bs f clock tail sh profile v e).BW.full (fst (fst z)).T.world st})
  (i:N.sid) (offered cap:nat)
  (c:N.cell Ep.local{let w = (fst (fst z)).T.world in w.N.at i == Some c /\ c.N.live /\ c.N.side == N.Server /\
    cap <= w.N.output_left /\ w.N.work_left > 0 /\ Some? (AW.pick (known pub clock f.End.reader) (F.control e z) st i)})
  (q:N.quantum Ep.local c.N.side (min offered (B.length c.N.pending)) cap{let st0 = fst (fst z) in
    AS.quiet q.N.milestones /\ (q.N.outcome = N.Running ==> AS.apart q.N.local'.Ep.conn) /\
    (domain keys bs f clock tail sh profile v e).BW.accepts st0 (N.Drive i offered cap)
      (T.driven e.C.kernel st0 i c (min offered (B.length c.N.pending)) cap (min e.C.limits.N.per_drive st0.T.world.N.work_left) (N.Drive i offered cap) q)}) :
  Lemma ((domain keys bs f clock tail sh profile v e).BW.full (T.driven e.C.kernel (fst (fst z)) i c (min offered (B.length c.N.pending)) cap
      (min e.C.limits.N.per_drive (fst (fst z)).T.world.N.work_left) (N.Drive i offered cap) q).T.world (AW.regrab st i c q)) =
  let x = fst (fst z) in
  SF.grabbed pub clock f.End.reader (Reg.leaves (Alias.directory bs)) e.C.kernel x st i offered cap
    (min e.C.limits.N.per_drive x.T.world.N.work_left) c q

let apart (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{profiled f sh tail}) (v:N.kernel CS.connection_state) (e:setup keys bs f clock tail v) :
  AW.apart e (domain keys bs f clock tail sh profile v e) =
  let tag_grab (s:F.state) (i:N.sid) (offered cap:nat) (out:B.bytes) :
    Lemma (requires Some? (known pub clock f.End.reader s i) \/ (domain keys bs f clock tail sh profile v e).BW.tag s.F.base.C.log i)
      (ensures (domain keys bs f clock tail sh profile v e).BW.tag ((N.Drive i offered cap,N.Output out N.Running)::s.F.base.C.log) i) =
    let x = I.replay pub clock f.End.reader i s.F.base.C.log in
    assert (Some? (held_of x) ==> Tag.marked x);
    Tag.tag_grab pub clock f.End.reader s.F.base.C.log i offered cap out in
  let hold_grab (s:F.state) (i:N.sid) (offered cap work:nat) (c:N.cell Ep.local) (n:nat)
    (input:B.bytes{B.length input == n}) (q:N.quantum Ep.local c.N.side n cap) :
    Lemma (requires (domain keys bs f clock tail sh profile v e).BW.hold s /\
        (Some? (known pub clock f.End.reader s i) \/ (domain keys bs f clock tail sh profile v e).BW.tag s.F.base.C.log i))
      (ensures (domain keys bs f clock tail sh profile v e).BW.hold (AP.record e.C.index s i offered cap work c input q)) =
    let x = I.replay pub clock f.End.reader i s.F.base.C.log in
    assert (Some? (held_of x) ==> Tag.marked x);
    SP.grab pub clock f.End.reader (Reg.leaves (Alias.directory bs)) s (AP.record e.C.index s i offered cap work c input q)
      i offered cap q.N.emitted q.N.outcome in
  {AW.known=known pub clock f.End.reader;
   AW.tag_grab=tag_grab;
   AW.hold_grab=hold_grab;
   AW.sound=sound keys bs f clock tail sh profile v e;
   AW.silence=silence keys bs f clock tail sh profile v e;
   AW.full_plain=full_plain keys bs f clock tail sh profile v e;
   AW.full_grab=full_grab keys bs f clock tail sh profile v e}

(* The tail-dispatched replay walk, on the stronger domain *)

let cost (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state) (e:setup keys bs f clock tail v) :
  BW.costs e (domain keys bs f clock tail sh profile v e) =
  fun z a -> RW.cost keys bs f clock tail sh profile rt e (TD.residual keys bs f clock tail sh profile e) z a

let controller (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (rt:RS.tools)
  (expand:Write.expansions) (limit:nat) (e:C.setup) : CW.drive e =
  RW.controller keys bs f clock rt expand limit e (TD.fallback keys bs f clock sh e)

let normalized (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (rt:RS.tools)
  (expand:Write.expansions) (limit:nat{not TLS13.KEX.client_offers_hybrid}) (e:C.setup) :
  Atlas.KeySchedule.ActiveAppBackedController.normalized e (controller keys bs f clock sh rt expand limit e) =
  RW.normalized keys bs f clock rt expand limit e (TD.fallback keys bs f clock sh e) (TD.fallback_normal keys bs f clock sh e)

let turns (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state) (e:setup keys bs f clock tail v)
  (expand:Write.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l})
  (limit:nat{limit == n /\ Atlas.KeySchedule.Primitives.agrees limit e.C.pr}) :
  BW.turns e (domain keys bs f clock tail sh profile v e) (controller keys bs f clock sh rt expand limit e)
    (cost keys bs f clock tail sh profile rt v e) =
  fun z a ->
    let xs = Reg.leaves (Alias.directory bs) in let s = F.control e z in let st = fst (fst z) in
    let dom = domain keys bs f clock tail sh profile v e in
    assert_norm (TLS13.Impl.ConnectionState.Bounds.max_transcript_len <= Atlas.KeySchedule.ActiveTranscriptBounds.limit);
    assert ((RW.replay keys bs f clock tail sh profile e).BW.ok st);
    assert (RD.domain pub clock f.End.reader e.C.kernel st.T.world);
    assert (I.tracks pub clock f.End.reader st.T.world);
    PR.refreshing keys bs f clock e limit z a;
    PK.controller_held keys bs f clock sh rt expand limit e dom z a;
    RW.turns keys bs f clock tail sh profile rt e expand limit (TD.fallback keys bs f clock sh e)
    (TD.fallback_normal keys bs f clock sh e) (TD.residual keys bs f clock tail sh profile e)
    (TD.other keys bs f clock tail sh profile rt e expand limit) z a

let reads (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (rt:RS.tools)
  (expand:Write.expansions) (limit:nat) (e:C.setup) (s:F.state) (a:N.action) :
  Lemma (Atlas.KeySchedule.ActiveAppCoreTest.unread (CW.tick e (controller keys bs f clock sh rt expand limit e) s a)) =
  RW.reads keys bs f clock rt expand limit e (TD.fallback keys bs f clock sh e) (TD.fallback_reads keys bs f clock sh e) s a

let budget (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (rt:RS.tools)
  (expand:Write.expansions) (limit:nat) (e:C.setup) (calls:nat{calls >= 11}) (s:F.state) (a:N.action) :
  Lemma (SSProve.QueryBound.bounded (CW.tick e (controller keys bs f clock sh rt expand limit e) s a) calls) =
  RW.budget keys bs f clock rt expand limit e (TD.fallback keys bs f clock sh e) calls
    (TD.fallback_calls keys bs f clock sh e calls) s a

// The apart-intercepting walk is secure: no premise beyond the primitive
// gaps of its reduction. Apart server drives now cost 0 in its budget.
let tailored (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:tail_kernel)
  (sh:Tl.shape) (profile:unit{profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state) (e:setup keys bs f clock tail v)
  (expand:Write.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l})
  (limit:nat{limit == n /\ Atlas.KeySchedule.Primitives.agrees limit e.C.pr}) (calls:nat{calls >= 11})
  (lim:nat{2*(e.C.limits.N.actions*calls+(2+2*e.C.limits.N.actions)) <= lim})
  (adv:N.adversary{adv.N.act == e.C.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires BW.primitive (AW.reduction e (domain keys bs f clock tail sh profile v e)
      (controller keys bs f clock sh rt expand limit e) (normalized keys bs f clock sh rt expand limit e)
      (cost keys bs f clock tail sh profile rt v e) (turns keys bs f clock tail sh profile rt v e expand limit)
      (apart keys bs f clock tail sh profile v e) calls (budget keys bs f clock sh rt expand limit e calls) e.C.pr lim adv preprocess
      entry sodh xtr xpd hash endpoint_hash early outputs))
    (ensures AW.secure e (domain keys bs f clock tail sh profile v e)
      (controller keys bs f clock sh rt expand limit e) (normalized keys bs f clock sh rt expand limit e)
      (cost keys bs f clock tail sh profile rt v e) (turns keys bs f clock tail sh profile rt v e expand limit)
      (apart keys bs f clock tail sh profile v e) calls (budget keys bs f clock sh rt expand limit e calls) e.C.pr lim adv preprocess
      entry sodh xtr xpd hash endpoint_hash early outputs) =
  AW.closed e (domain keys bs f clock tail sh profile v e)
    (controller keys bs f clock sh rt expand limit e) (normalized keys bs f clock sh rt expand limit e)
    (cost keys bs f clock tail sh profile rt v e) (turns keys bs f clock tail sh profile rt v e expand limit)
    (apart keys bs f clock tail sh profile v e) (reads keys bs f clock sh rt expand limit e)
    calls (budget keys bs f clock sh rt expand limit e calls) e.C.pr lim adv preprocess
    entry sodh xtr xpd hash endpoint_hash early outputs
