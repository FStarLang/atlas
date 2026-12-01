module Atlas.KeySchedule.ActiveAppServerCovered

// Discharges `ActiveAppApartCoverage.server_covered`: every enabled,
// non-intercepted drive of a live server cell in the apart walk is routed by
// an exact dispatcher, so no server turn pays the residual charge.
//
// The completeness invariant installed in the apart domain
// (`ActiveAppServerComplete.full`) gives the session an image: ingress,
// writer, or tail. A non-apart ingress image is routed
// (`ActiveAppServerLive.routed`); a writer image is handled at its stage,
// with the transcript bounds of `ActiveAppFirstInstallReplay.agrees`; a tail
// image is selected by `ActiveAppServerTailDispatch`.

module AC = Atlas.KeySchedule.ActiveAppApartCoverage
module AB = Atlas.KeySchedule.ActiveAppApartBudget
module RA = Atlas.KeySchedule.ActiveAppReplayApart
module AW = Atlas.KeySchedule.ActiveAppApartWalk
module WC = Atlas.KeySchedule.ActiveAppWalkCoverage
module RW = Atlas.KeySchedule.ActiveAppReplayWalk
module TC = Atlas.KeySchedule.ActiveAppTurnCoverage
module TD = Atlas.KeySchedule.ActiveAppServerTailDispatch
module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module RS = Atlas.KeySchedule.ActiveAppReadSim
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module SZ = FStar.SizeT
module R = Atlas.KeySchedule.ActiveAppWriterReplay
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module SP = Atlas.KeySchedule.ActiveAppServerPresence
module SC = Atlas.KeySchedule.ActiveAppServerComplete
module St = Atlas.KeySchedule.ActiveAppApartStore
module AS = Atlas.KeySchedule.ActiveServerApartStable
module First = Atlas.KeySchedule.ActiveAppFirstInstallReplay
module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement
module A = Atlas.KeySchedule.ActiveAgreement
module Live = Atlas.KeySchedule.ActiveAppServerLive
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Q = Atlas.KeySchedule.ActiveAppQuiet
module RD = Atlas.KeySchedule.ActiveAppReplayDomain
module Bounds = TLS13.Impl.ConnectionState.Bounds

#set-options "--fuel 1 --ifuel 1"

(* The hello transcript a slot is keyed by fits the cursor limit. *)

private let slot_bound (ep:Ep.local) (slot:F.entry) (ts:Atlas.KeySchedule.ActiveAppPeerHistory.past) (db:TLS.Components.state) :
  Lemma (requires Ag.linked ep slot ts db) (ensures B.length slot.F.transcript <= TB.limit) =
  eliminate exists (l:A.local) (sel:CS.server_handshake_selection) (bit:bool).
    Ag.anchored ep.Ep.conn l sel /\ F.matches slot l /\ F.tracked ts slot l.A.shared bit db
  with Atlas.KeySchedule.ActiveHelloBound.hellos l.A.messages

// Before EncryptedExtensions the slot transcript is the endpoint's.
private let hellos_exact (ep:Ep.local) (slot:F.entry) (ts:Atlas.KeySchedule.ActiveAppPeerHistory.past) (db:TLS.Components.state) :
  Lemma (requires Ag.linked ep slot ts db /\ First.origin ep) (ensures slot.F.transcript == F.transcript ep) =
  eliminate exists (l:A.local) (sel:CS.server_handshake_selection) (bit:bool).
    Ag.anchored ep.Ep.conn l sel /\ F.matches slot l /\ F.tracked ts slot l.A.shared bit db
  with (
    eliminate exists (other:A.local) (s:CS.server_handshake_selection). Ag.anchored ep.Ep.conn other s /\
      F.transcript ep == A.hellos other.A.messages /\
      ep.Ep.conn.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_handshake_secret == Some (A.hs other)
    with assert (l.A.messages.A.ch == other.A.messages.A.ch /\ l.A.messages.A.sh == other.A.messages.A.sh))

(* Writer images *)

#push-options "--z3rlimit 80"
let writer (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time TB.limit) (clock:SZ.t) (pc:F.state) (id offered cap:nat)
  (img:R.image) (slot:F.entry) (c:N.cell Ep.local) (ts:Atlas.KeySchedule.ActiveAppPeerHistory.past) (db:TLS.Components.state) :
  Lemma (requires (let xs = Reg.leaves (Alias.directory bs) in
      snd (R.replay pub clock f.End.reader xs id pc.F.base.C.log) == Some img /\
      F.lookup id pc.F.flights == Some slot /\ SP.staged img slot /\
      First.agrees TB.limit (Some img) (Some c) /\ c.N.live /\ c.N.side == N.Server /\
      Ag.signature_receipt c.N.local slot /\ Ag.linked c.N.local slot ts db))
    (ensures RW.handled keys bs f clock pc (N.Drive id offered cap)) =
  let xs = Reg.leaves (Alias.directory bs) in let ep = c.N.local in let rd = f.End.reader in
  assert_norm (First.verify_table TB.limit);
  assert_norm (TB.limit >= 16762);
  assert (First.install_stage TB.limit img);
  slot_bound ep slot ts db;
  match img.R.stage,slot.F.progress with
  | R.WriteInstall,F.Hellos | R.ReadInstall,F.Hellos ->
    assert (R.install_at pub clock rd xs TB.limit pc id == Some img)
  | R.Extensions,F.Hellos ->
    assert (First.stage TB.limit ep img);
    hellos_exact ep slot ts db;
    assert (Some? (R.locate pub clock rd xs TB.limit pc id))
  | R.Certificate,F.Extensions t ->
    assert (First.certificate ep img);
    assert_norm (16762 + 6 + 13 + Bounds.max_server_certificate_chain_len <= Bounds.max_transcript_len);
    assert (Some? (R.locate pub clock rd xs TB.limit pc id))
  | R.Sign,F.Certificate t ->
    assert (First.signing TB.limit ep img);
    assert_norm (First.signing_limit <= TB.limit);
    First.registered pub clock rd xs id pc.F.base.C.log;
    Reg.registered (Alias.directory bs) img.R.chain; I.bound bs img.R.chain
  | R.Verify,F.Signature t sg ->
    assert (First.verifying ep img);
    assert_norm (First.signing_limit + 8 + 4096 <= Bounds.max_transcript_len);
    assert (Some? (R.locate pub clock rd xs TB.limit pc id))
  | R.Finished,F.Signed _ -> ()
#pop-options

(* Tail images *)

#push-options "--z3rlimit 80"
let tailed (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time TB.limit) (clock:SZ.t) (sh:Tl.shape) (j:nat)
  (pc:F.state) (id offered cap:nat) (t:Tl.image) (slot:F.entry) (c:N.cell Ep.local) :
  Lemma (requires (let xs = Reg.leaves (Alias.directory bs) in
      None? (snd (R.replay pub clock f.End.reader xs id pc.F.base.C.log)) /\
      Tl.replay pub clock f.End.reader xs id pc.F.base.C.log == Some t /\
      F.lookup id pc.F.flights == Some slot /\ F.Finished? slot.F.progress /\ c.N.live /\
      Tl.agrees sh.Tl.decoder f.End.mac sh.Tl.width (SZ.v sh.Tl.other) (Some t) (Some c) /\
      Ag.signature_receipt c.N.local slot))
    (ensures Some? (TD.select pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac j pc (N.Drive id offered cap))) =
  let F.Finished raw = slot.F.progress in
  let kc = slot.F.client.TLS.Store.value in
  eliminate exists (traffic:TLS13.Crypto.Spec.secret). Atlas.KeySchedule.ServerInput.reading c.N.local.Ep.conn t.Tl.alg 0 traffic /\
    (match Tl.current sh.Tl.decoder f.End.mac sh.Tl.width (SZ.v sh.Tl.other) (Atlas.KeySchedule.Encoding.encode traffic) (Tl.transcript c.N.local) t with
     | Some (cur,pend) -> Atlas.KeySchedule.ActivePairServerTailSteps.aligned t.Tl.alg traffic cur c.N.local /\ c.N.pending == pend | None -> False)
  with (
    assert (kc == Atlas.KeySchedule.Encoding.encode traffic);
    assert (Tl.transcript c.N.local == raw))
#pop-options

(* The coverage of a live, non-intercepted server drive *)

#push-options "--z3rlimit 150"
let turn (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time TB.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (sh:Tl.shape) (profile:unit{RA.profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state)
  (e:AB.setup keys bs f clock tail v) (x:AW.state e (RA.domain keys bs f clock tail sh profile v e)) (id offered cap:nat) :
  Lemma (requires SZ.v clock > 0 /\ CW.enabled e (F.control e (fst x)) (N.Drive id offered cap) /\
      WC.side_at (fst (fst (fst x))) id == Some N.Server /\
      None? (AW.intercept e (RA.known pub clock f.End.reader) (AW.control e x) (N.Drive id offered cap)))
    (ensures TC.covered keys bs f clock sh rt e (F.control e (fst x)) (N.Drive id offered cap)) =
  let z = fst x in let st = fst (fst z) in let db = snd (fst z) in let w = st.T.world in let pc = F.control e z in
  let xs = Reg.leaves (Alias.directory bs) in let rd = f.End.reader in let a = N.Drive id offered cap in
  let h = pc.F.base.C.log in
  assert (pc.F.base == C.observed e.C.index st);
  assert (h == w.N.public_log);
  WC.enabled_live e z a;
  let Some c = w.N.at id in
  assert (c.N.live /\ c.N.side == N.Server);
  assert ((RW.replay keys bs f clock tail sh profile e).BW.ok st);
  assert (Live.ok pub clock rd st);
  assert (Chain.slot w st.T.past id);
  assert (SC.full pub clock rd xs w (snd x));
  assert (SC.present pub clock rd xs w (snd x) id);
  assert (None? (St.lookup id (snd x)));
  R.ingress_exact pub clock rd xs id h;
  match fst (R.replay pub clock rd xs id h),snd (R.replay pub clock rd xs id h),Tl.replay pub clock rd xs id h with
  | Some iv,_,_ ->
    assert (I.replay pub clock rd id h == Some iv);
    assert (None? (RA.known pub clock rd pc id));
    assert (e.C.kernel.N.credentials == Alias.directory bs);
    Live.routed pub clock rd (Alias.directory bs) e.C.index pc id offered cap iv
  | None,Some img,_ ->
    SP.hold_elim pub clock rd xs pc id;
    let Some slot = F.lookup id pc.F.flights in
    assert (First.agrees TB.limit (Some img) (w.N.at id));
    assert (Ag.linked_at e z id);
    writer keys bs f clock pc id offered cap img slot c (Proj.trace Ep.project st.T.past) db
  | None,None,Some t ->
    SP.hold_elim pub clock rd xs pc id;
    let Some slot = F.lookup id pc.F.flights in
    assert (Tl.agrees sh.Tl.decoder f.End.mac sh.Tl.width (SZ.v sh.Tl.other) (Some t) (Some c));
    assert (Ag.linked_at e z id);
    tailed keys bs f clock sh e.C.index pc id offered cap t slot c
  | None,None,None -> assert (not (SC.image pub clock rd xs id h))
#pop-options

let server_covered (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time TB.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (sh:Tl.shape) (profile:unit{RA.profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state)
  (e:AB.setup keys bs f clock tail v) :
  Lemma (requires SZ.v clock > 0) (ensures AC.server_covered keys bs f clock tail sh profile rt v e) =
  let one (x:AW.state e (RA.domain keys bs f clock tail sh profile v e)) (id offered cap:nat) :
    Lemma ((CW.enabled e (F.control e (fst x)) (N.Drive id offered cap) /\ WC.side_at (fst (fst (fst x))) id == Some N.Server /\
      None? (AW.intercept e (RA.known pub clock f.End.reader) (AW.control e x) (N.Drive id offered cap))) ==>
      TC.covered keys bs f clock sh rt e (F.control e (fst x)) (N.Drive id offered cap)) =
    FStar.Classical.move_requires (turn keys bs f clock tail sh profile rt v e x id offered) cap in
  FStar.Classical.forall_intro_4 one

// The premises of `ActiveAppApartBudget.budget`: the coverage obligation is
// gone; only the clock, curve and PKI premises remain.
let premises (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time TB.limit) (clock:SZ.t) (tail:RA.tail_kernel)
  (sh:Tl.shape) (profile:unit{RA.profiled f sh tail}) (rt:RS.tools) (v:N.kernel CS.connection_state)
  (e:AB.setup keys bs f clock tail v) :
  Lemma (requires SZ.v clock > 0 /\ Atlas.KeySchedule.X25519CurveGuard.scalar_blind /\
      (forall (name:B.bytes). Atlas.KeySchedule.ActiveAppClientCoverage.premises (f.End.profiles name)))
    (ensures AB.premises keys bs f clock tail sh profile rt v e) =
  server_covered keys bs f clock tail sh profile rt v e;
  AC.premises keys bs f clock tail sh profile rt v e
