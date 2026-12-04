module Atlas.KeySchedule.ActiveServerApartDrive

// Lifted to the projected endpoint kernel: a live server cell whose
// connection is apart drives, on every branch the kernel can take, to a
// quantum with no server Finished milestone, and a running result is still
// apart. Only the verified kernel contract is used.

module AS = Atlas.KeySchedule.ActiveServerApartStable
module Src = Atlas.KeySchedule.ActiveSigningSource
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module P = Atlas.KeySchedule.ActiveTraceProjection
module T = Atlas.KeySchedule.ActiveChronology
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Cut = Atlas.KeySchedule.ActiveCut
module HT = TLS13.Impl.Server.HandshakeTrace
module CS = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module B = TLS13.Bytes

let result (#n #cap:nat) (q:N.quantum E.local N.Server n cap) : prop =
  AS.quiet q.milestones /\ (q.outcome == N.Running ==> AS.apart q.local'.E.conn)

private let one (src:Auth.source) (ep:E.local) (#n #cap:nat) (q:N.quantum E.local N.Server n cap)
  : Lemma (requires AS.apart ep.E.conn /\ Src.acts src ep.E.conn (P.quantum E.project q)) (ensures result q) =
  let base = P.quantum E.project q in
  if FStar.IndefiniteDescription.strong_excluded_middle (Atlas.KeySchedule.ActiveSessionFlight.idle_quantum ep.E.conn base) then () else
  eliminate exists (a:HT.step). HT.valid src.cred.identity src.cred.scalar a /\ a.before == ep.E.conn /\ a.after == base.local' /\
    Atlas.KeySchedule.ActiveServerJournal.signing_attempts (Atlas.KeySchedule.ActiveServerJournal.quantum src.cred src.signer a) == base.attempts /\
    Atlas.KeySchedule.ActiveServerMilestone.milestones src.cred src.signer a == base.milestones /\
    (base.outcome == N.Running ==> HT.continuing a.action /\ HT.write_complete a.action /\ a.after.cs_model.model_config == src.cfg)
  with AS.step src.cred src.signer a

let quiet_silent (#n #cap:nat) (q:N.quantum E.local N.Server n cap)
  : Lemma (requires AS.quiet q.milestones) (ensures forall v. not (Cut.emits v q.milestones)) =
  introduce forall v. not (Cut.emits v q.milestones) with AS.quiet_emits v q.milestones

// The same fact from an installed source whose configuration the cell carries.
let sourced (v:N.kernel CS.connection_state) (inv:Guard.domain E.local)
  (k:N.kernel E.local{Guard.implements inv k E.project (Src.contract v)})
  (ep:E.local{inv N.Server ep /\ AS.apart ep.E.conn})
  (src:Auth.source{Src.installed v src /\ (E.project ep).cs_model.model_config == src.cfg})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos)
  : Lemma (D.supported (k.drive N.Server ep h input cap work) (fun q -> inv N.Server q.local' /\ result q)) =
  Guard.at inv E.project (Src.contract v) k N.Server ep h input cap work;
  let each (q:N.quantum E.local N.Server (B.length input) cap) :
    Lemma (inv N.Server q.local' /\ Src.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q) ==>
      inv N.Server q.local' /\ result q) =
    if Src.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q) then one src ep q in
  FStar.Classical.forall_intro each;
  D.supported_mono (k.drive N.Server ep h input cap work)
    (fun q -> inv N.Server q.local' /\ Src.contract v N.Server (E.project ep) h input cap work (P.quantum E.project q))
    (fun q -> inv N.Server q.local' /\ result q)

let drive (v:N.kernel CS.connection_state{Src.initializes v}) (inv:Guard.domain E.local)
  (k:N.kernel E.local{P.setup E.project k v /\ Guard.implements inv k E.project (Src.contract v)})
  (st:T.state E.local{T.invariant k st /\ P.steps (Src.contract v) (P.trace E.project st.past)})
  (i:N.sid) (c:N.cell E.local{st.world.at i == Some c /\ c.live /\ c.side == N.Server /\ inv N.Server c.local /\
    AS.apart c.local.E.conn})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos)
  : Lemma (D.supported (k.drive N.Server c.local h input cap work) (fun q -> inv N.Server q.local' /\ result q)) =
  Src.live_source_from_steps E.project v k st i c;
  eliminate exists (src:Auth.source). Src.installed v src /\ c.intended == Some src.cred.verification_point /\
    (E.project c.local).cs_model.model_config == src.cfg
  with sourced v inv k c.local src h input cap work
