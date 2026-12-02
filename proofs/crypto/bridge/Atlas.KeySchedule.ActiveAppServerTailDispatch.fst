module Atlas.KeySchedule.ActiveAppServerTailDispatch

// Controller-side dispatch for a server's turns after its Finished write
// (application-key install, probe, protected reads of the client Finished).
// The flight-cache slot kept by the Finished write records the transcript
// through server Finished and the session's client handshake traffic secret;
// with it the controller reruns the public-log tail replay
// (ActiveAppServerTailReplay) and the tail machine, whose step is the native
// one for every attacker input (`Tl.tracks`). The reply is then exact, at
// cost 0, and the walk theorem `tailored` charges only the turns no exact
// dispatcher covers.

open FStar.Real
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module Tail = Atlas.KeySchedule.ActivePairServerTail
module TS = Atlas.KeySchedule.ActivePairServerTailSteps
module In = Atlas.KeySchedule.ActiveServerFinishedIngress
module Hello = Atlas.KeySchedule.ActiveServerHelloIngress
module Mac = Atlas.KeySchedule.Finished
module R = Atlas.KeySchedule.ActiveAppWriterReplay
module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module OW = Atlas.KeySchedule.ActiveAppOriginWriter
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module F = Atlas.KeySchedule.ActiveAppFlightCache
module Ag = Atlas.KeySchedule.ActiveAppWriterAgreement
module C = Atlas.KeySchedule.ActiveAppController
module W = Atlas.KeySchedule.ActiveAppOriginWalk
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module BC = Atlas.KeySchedule.ActiveAppBackedController
module CU = Atlas.KeySchedule.ActiveAppControllerUnread
module Budget = Atlas.KeySchedule.ActiveAppControllerBudget
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module IO = Atlas.KeySchedule.ActiveReadSchedule
module K = Atlas.KeySchedule.ActiveServerClock
module S = Atlas.KeySchedule.ServerInput
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Q = Atlas.KeySchedule.ActiveAppQuiet
module Cut = Atlas.KeySchedule.ActiveCut
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module L = Atlas.KeySchedule.ActiveAppStartupLedger
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module X = Atlas.KeySchedule.Encoding
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module SZ = FStar.SizeT
module D = SSProve.Distribution
module Oracle = SSProve.Oracle
module E = SSProve.Stopped

// The arrival journal entry of a tail drive: only reads record one.
let arrival (rd:Atlas.KeySchedule.RecordRead.message_decoder) (mac:Mac.builder) (kc:TLS.Secrets.secret) (width:nat -> nat) (fuel:pos)
  (cur:Tail.cursor) (input:B.bytes) (r:Tail.receipt) : option Plan.arrival =
  match cur.Tail.phase with
  | Tail.Read -> let pc,ahead = TS.landing rd mac kc width fuel cur input in
    Some ({Plan.pc=pc;physical=B.append cur.Tail.input.Tail.physical (B.take (min r.Tail.used (B.length input)) input);ahead=ahead;used=r.Tail.used;plan=None})
  | _ -> None

// The tail step the controller replays for session id, if the writer replay
// has ended, the tail replay is live and the slot is past the Finished write.
let step (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf) (sh:Tl.shape) (mac:Mac.builder)
  (pc:F.state) (id offered:nat) : option (Tail.receipt & F.entry & option Plan.arrival) =
  match snd (R.replay pub clock rd xs id pc.F.base.C.log),Tl.replay pub clock rd xs id pc.F.base.C.log,F.lookup id pc.F.flights with
  | None,Some t,Some v -> (match v.F.progress with
    | F.Finished raw ->
      let kc = v.F.client.TLS.Store.value in
      (match Tl.current sh.Tl.decoder mac sh.Tl.width (SZ.v sh.Tl.other) kc raw t with
       | Some (cur,pend) ->
         let rd = sh.Tl.decoder.In.message t.Tl.alg in
         let input = B.take (min offered (B.length pend)) pend in
         let r = Tail.drive rd mac kc sh.Tl.width (SZ.v sh.Tl.other) cur input in
         Some (r,v,arrival rd mac kc sh.Tl.width (SZ.v sh.Tl.other) cur input r)
       | None -> None)
    | _ -> None)
  | _,_,_ -> None

let select (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf) (sh:Tl.shape) (mac:Mac.builder)
  (j:nat) (pc:F.state) (a:N.action) : option F.state =
  match a with
  | N.Drive id offered cap -> (match step pub clock rd xs sh mac pc id offered with
    | Some (r,v,arr) -> Some (Fin.landed j pc id offered cap (N.Output B.empty r.Tail.status)
        (if Some? r.Tail.next then Some v else None) arr)
    | None -> None)
  | _ -> None

let dispatch (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf) (sh:Tl.shape) (mac:Mac.builder)
  (e:C.setup) (rest:CW.drive e) : CW.drive e =
  fun s a -> match select pub clock rd xs sh mac e.C.index s a with | Some next -> Oracle.Ret next | None -> rest s a

private let moved_backed (j:nat) (pc:F.state) (id offered cap:nat) (r:N.reply) (next:option F.entry)
  (arr:option Plan.arrival) (db:TLS.Components.state) :
  Lemma (requires Fin.backed pc db /\ (match next with | Some v -> F.lookup id pc.F.flights == Some v | None -> True))
    (ensures Fin.backed (Fin.landed j pc id offered cap r next arr) db) = ()

let normal (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf) (sh:Tl.shape) (mac:Mac.builder)
  (e:C.setup) (rest:CW.drive e) (norm:BC.normalized e rest) : BC.normalized e (dispatch pub clock rd xs sh mac e rest) =
  fun s a db -> match select pub clock rd xs sh mac e.C.index s a with
    | Some next ->
      let N.Drive id offered cap = a in
      let Some (r,v,arr) = step pub clock rd xs sh mac s id offered in
      moved_backed e.C.index s id offered cap (N.Output B.empty r.Tail.status) (if Some? r.Tail.next then Some v else None) arr db;
      assert (E.run (Oracle.Ret next) (C.step e) db == D.Return (E.Normal (next,db)))
    | None -> norm s a db

let unread (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf) (sh:Tl.shape) (mac:Mac.builder)
  (e:C.setup) (rest:CW.drive e) (u:CU.unread_drive e rest) : CU.unread_drive e (dispatch pub clock rd xs sh mac e rest) =
  fun s a -> match select pub clock rd xs sh mac e.C.index s a with | Some _ -> () | None -> u s a

let bounded (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf) (sh:Tl.shape) (mac:Mac.builder)
  (e:C.setup) (rest:CW.drive e) (calls:nat) (u:Budget.bounded e rest calls) :
  Budget.bounded e (dispatch pub clock rd xs sh mac e rest) calls =
  fun s a -> match select pub clock rd xs sh mac e.C.index s a with | Some _ -> () | None -> u s a

private let selected (pub:N.public_setup) (clock:SZ.t) (rd:Hello.reader) (xs:list Reg.leaf) (sh:Tl.shape) (mac:Mac.builder)
  (pc:F.state) (id offered:nat) :
  Lemma (requires Some? (step pub clock rd xs sh mac pc id offered))
    (ensures None? (snd (R.replay pub clock rd xs id pc.F.base.C.log)) /\ Some? (F.lookup id pc.F.flights)) =
  match snd (R.replay pub clock rd xs id pc.F.base.C.log),Tl.replay pub clock rd xs id pc.F.base.C.log,F.lookup id pc.F.flights with
  | None,Some _,Some _ -> () | _,_,_ -> ()

// On a selected turn the writer replay has ended, so the writer-side
// controller falls through to the remaining drive.
let fallthrough (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:Write.expansions)
  (limit:nat) (e:C.setup) (rest:CW.drive e) (z:W.state e{Client.both pub clock f.End.reader e.C.kernel (fst (fst z)).T.world})
  (id offered cap:nat{CW.enabled e (F.control e z) (N.Drive id offered cap) /\ Some? (F.lookup id (snd z)) /\
    None? (snd (R.replay pub clock f.End.reader (Reg.leaves (Alias.directory bs)) id (F.control e z).F.base.C.log))}) :
  Lemma (let pc = F.control e z in let a = N.Drive id offered cap in
    Fin.controller keys bs f clock expand limit e rest pc a == rest pc a) =
  let xs = Reg.leaves (Alias.directory bs) in let pc = F.control e z in
  let next = Fin.dispatch pub clock f.End.reader xs f.End.protected.Server.finished f.End.mac e rest in
  OW.command keys bs f clock expand limit e next z id offered cap;
  assert (R.install_at pub clock f.End.reader xs n pc id == None /\ R.locate pub clock f.End.reader xs n pc id == None);
  assert (Fin.locate pub clock f.End.reader xs f.End.protected.Server.finished f.End.mac pc id cap == None)

private let singleton (#s:Type0) (d:D.dist s{D.Return? d}) : x:s{d == D.Return x} = match d with | D.Return x -> x

private let take_length (bs:B.bytes) (n:nat{n <= B.length bs}) : Lemma (B.length (B.take n bs) == n) = ()

// No tail step produces a server Finished: install and probe record no
// milestone and a read at most the client Finished.
private let quiet_tail (alg:Cr.aead_alg) (traffic:Cr.secret) (v:Tail.cursor) (x:Ep.local{TS.aligned alg traffic v x})
  (h:TLS13.Crypto.RandomTrace.trace) (input:B.bytes) (cap:nat) (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0}) (net app:B.bytes) :
  Lemma (forall w. not (Cut.emits w (TS.native alg traffic v x h input cap width fuel net app).N.milestones)) =
  assert_norm (forall w. not (Cut.emits w [N.VerifiedClientFinished]));
  match v.Tail.phase with
  | Tail.Install | Tail.Probe -> ()
  | Tail.Read -> (match x.Ep.pc with
    | Ep.Server (K.Read n) ->
      let _,_,q = IO.server_quantum x.Ep.conn input x.Ep.ahead width fuel n net app cap in
      assert ((Ep.read x h input cap width fuel net app).N.milestones == q.N.milestones)
    | _ -> ())


unfold let tailing (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n) (sh:Tl.shape) (tail:N.kernel Ep.local) =
  not TLS13.KEX.client_offers_hybrid /\ n == TB.limit /\ Tl.served f sh tail

// The native kernel's answer to a selected tail drive: a single quantum
// matching the controller's replayed receipt and keeping the slot's receipt.
#push-options "--z3rlimit 100"
private let native_turn (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (tail:N.kernel Ep.local)
  (_:unit{tailing f sh tail})
  (w:N.world Ep.local{Tl.tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh.Tl.decoder f.End.mac sh.Tl.width (SZ.v sh.Tl.other) w})
  (pc:F.state{pc.F.base.C.log == w.N.public_log})
  (id offered cap:nat) (work:pos) (r:Tail.receipt) (v:F.entry) (arr:option Plan.arrival)
  (c:N.cell Ep.local{w.N.at id == Some c /\ c.N.live /\ Ag.signature_receipt c.N.local v /\
    Some? c.N.local.Ep.conn.TLS13.Spec.StateMachine.cs_model.TLS13.Spec.StateMachine.model_handshake.TLS13.Spec.StateMachine.hs_client_hello})
  (_:squash (step pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac pc id offered == Some (r,v,arr))) :
  Lemma (let input = B.take (min offered (B.length c.N.pending)) c.N.pending in
    let d = (End.kernel keys bs f clock tail ()).N.drive c.N.side c.N.local w.N.rng input cap work in
    c.N.side == N.Server /\ Ep.Server? c.N.local.Ep.pc /\ D.Return? d /\
    (forall (q:N.quantum Ep.local c.N.side (B.length input) cap). d == D.Return q ==>
      q.N.draws == [] /\ q.N.emitted == B.empty /\ q.N.outcome == r.Tail.status /\
      (forall (x:N.agreement). not (Cut.emits x q.N.milestones)) /\
      Fin.arrived (Cut.Ran id c input cap work q) == arr /\
      (Some? r.Tail.next ==> q.N.outcome == N.Running /\ Ag.signature_receipt q.N.local' v /\
        Ag.hello_fields q.N.local'.Ep.conn == Ag.hello_fields c.N.local.Ep.conn))) =
  let g = Tl.limit_of f in
  let xs = Reg.leaves (Alias.directory bs) in let mac = g.End.mac in let fuel = SZ.v sh.Tl.other in
  let Some t = Tl.replay pub clock f.End.reader xs id w.N.public_log in
  let F.Finished raw = v.F.progress in
  let kc = v.F.client.TLS.Store.value in
  assert (Tl.agrees sh.Tl.decoder mac sh.Tl.width fuel (Some t) (Some c));
  let input = B.take (min offered (B.length c.N.pending)) c.N.pending in
  eliminate exists (traffic:Cr.secret). S.reading c.N.local.Ep.conn t.Tl.alg 0 traffic /\
    (match Tl.current sh.Tl.decoder mac sh.Tl.width fuel (X.encode traffic) (Tl.transcript c.N.local) t with
     | Some (cur,pend) -> TS.aligned t.Tl.alg traffic cur c.N.local /\ c.N.pending == pend | None -> False)
  with (
    assert (kc == X.encode traffic);
    assert (Tl.transcript c.N.local == raw);
    let Some (cur,pend) = Tl.current sh.Tl.decoder mac sh.Tl.width fuel kc raw t in
    let rd = sh.Tl.decoder.In.message t.Tl.alg in
    Tl.routed keys bs g clock sh.Tl.rest () sh.Tl.decoder t.Tl.alg traffic sh.Tl.width sh.Tl.other cur c.N.local w.N.rng input cap work;
    let q = TS.native t.Tl.alg traffic cur c.N.local [] input cap sh.Tl.width sh.Tl.other B.empty B.empty in
    TS.exact t.Tl.alg traffic cur c.N.local rd mac [] input cap sh.Tl.width sh.Tl.other B.empty B.empty;
    TS.framed t.Tl.alg traffic cur c.N.local rd mac [] input cap sh.Tl.width sh.Tl.other B.empty B.empty;
    Tl.keeps rd mac kc sh.Tl.width fuel cur input;
    quiet_tail t.Tl.alg traffic cur c.N.local [] input cap sh.Tl.width sh.Tl.other B.empty B.empty;
    assert (r == Tail.drive rd mac kc sh.Tl.width fuel cur input);
    assert (arr == arrival rd mac kc sh.Tl.width fuel cur input r);
    (match cur.Tail.phase with
     | Tail.Read -> TS.read t.Tl.alg traffic cur c.N.local Bounds.limit rd mac sh.Tl.width sh.Tl.other input B.empty B.empty cap []
     | _ -> ());
    assert (Fin.arrived (Cut.Ran id c input cap work q) == arr);
    match r.Tail.next with | None -> () | Some next ->
      assert (TS.aligned t.Tl.alg traffic next q.N.local');
      assert (TS.hello_kept c.N.local.Ep.conn q.N.local'.Ep.conn);
      assert (Tl.transcript q.N.local' == raw))
#pop-options

private let bind_one (#a #b:Type0) (x:a) (k:a -> D.dist b) : Lemma (D.bind (D.Return x) k == k x) = ()

#push-options "--z3rlimit 150"
let reached (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (tail:N.kernel Ep.local)
  (profile:unit{tailing f sh tail}) (e:C.setup{e.C.kernel == End.kernel keys bs f clock tail ()})
  (z:W.state e{Tl.tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh.Tl.decoder f.End.mac sh.Tl.width (SZ.v sh.Tl.other) (fst (fst z)).T.world})
  (a:N.action{CW.enabled e (F.control e z) a /\ Some? (select pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac e.C.index (F.control e z) a)}) :
  Tot (u:W.state e{T.step e.C.limits e.C.kernel (fst (fst z)) a == D.Return (fst (fst u)) /\
    select pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac e.C.index (F.control e z) a == Some (F.control e u) /\
    snd (fst u) == snd (fst z)}) =
  let st = fst (fst z) in let db = snd (fst z) in let w = st.T.world in let pc = F.control e z in
  let xs = Reg.leaves (Alias.directory bs) in
  let N.Drive id offered cap = a in
  Q.decide e.C.limits e.C.kernel w (Q.replay e.C.limits pc.F.base.C.log) a;
  let Some (r,v,arr) = step pub clock f.End.reader xs sh f.End.mac pc id offered in
  assert (Ag.linked_at e z id);
  let Some c = w.N.at id in
  assert (Ag.linked c.N.local v (Proj.trace Ep.project st.T.past) db);
  assert (Some? c.N.local.Ep.conn.TLS13.Spec.StateMachine.cs_model.TLS13.Spec.StateMachine.model_handshake.TLS13.Spec.StateMachine.hs_client_hello);
  let av = min offered (B.length c.N.pending) in let work = min e.C.limits.N.per_drive w.N.work_left in
  take_length c.N.pending av; let input = B.take av c.N.pending in
  native_turn keys bs f clock sh tail profile w pc id offered cap work r v arr c ();
  let q : N.quantum Ep.local c.N.side av cap = singleton (e.C.kernel.N.drive c.N.side c.N.local w.N.rng input cap work) in
  let tick = Cut.Ran id c input cap work q in
  let native = T.driven e.C.kernel st id c av cap work a q in
  Q.drive_counters e.C.index e.C.limits e.C.kernel st (Q.replay e.C.limits w.N.public_log) id c offered cap q;
  TLS.StateExtension.reflexive db; L.grow st native tick db db;
  let t = Proj.tick Ep.project tick in
  assert (Proj.trace Ep.project native.T.past == t::Proj.trace Ep.project st.T.past /\ Origin.issued t == None);
  assert (L.offer_at tick == None /\ J.event_of tick == J.Idle /\ Fin.arrived tick == arr);
  let same (x:N.agreement) : Lemma (Origin.policy Ep.project native x == Origin.policy Ep.project st x) = () in
  FStar.Classical.forall_intro same;
  assert (J.ledger_for (Origin.policy Ep.project st) native.T.past db);
  let next = if Some? r.Tail.next then Some v else None in
  let u = Fin.successor e z id offered cap c q db arr next in
  T.driven_step e.C.limits e.C.kernel st id offered cap c;
  bind_one #(N.quantum Ep.local c.N.side av cap) #(T.state Ep.local) q (T.drive_result e.C.kernel st id c av cap work a);
  assert (T.step e.C.limits e.C.kernel st a == D.Return native);
  u
#pop-options

private let exact (e:C.setup) (go:CW.drive e) (z u:W.state e) (a:N.action{CW.enabled e (F.control e z) a}) :
  Lemma (requires T.step e.C.limits e.C.kernel (fst (fst z)) a == D.Return (fst (fst u)) /\
    go (F.control e z) a == Oracle.Ret (F.control e u) /\ snd (fst u) == snd (fst z))
    (ensures G.coupled e go z a 0.0R (D.Return (Inl u))) = ()

// A selected tail turn, as served by the full writer-side controller.
let turn (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (tail:N.kernel Ep.local)
  (profile:unit{tailing f sh tail}) (e:C.setup{e.C.kernel == End.kernel keys bs f clock tail ()})
  (expand:Write.expansions) (limit:nat) (rest:CW.drive e)
  (z:W.state e{Client.both pub clock f.End.reader e.C.kernel (fst (fst z)).T.world /\
    Tl.tracks pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh.Tl.decoder f.End.mac sh.Tl.width (SZ.v sh.Tl.other) (fst (fst z)).T.world})
  (a:N.action{CW.enabled e (F.control e z) a /\ Some? (select pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac e.C.index (F.control e z) a)}) :
  Tot (d:D.dist (W.branch e){G.coupled e (Fin.controller keys bs f clock expand limit e
    (dispatch pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac e rest)) z a 0.0R d}) =
  let xs = Reg.leaves (Alias.directory bs) in let pc = F.control e z in
  let N.Drive id offered cap = a in
  let go = dispatch pub clock f.End.reader xs sh f.End.mac e rest in
  selected pub clock f.End.reader xs sh f.End.mac pc id offered;
  fallthrough keys bs f clock expand limit e go z id offered cap;
  let u = reached keys bs f clock sh tail profile e z a in
  assert (go pc a == Oracle.Ret (F.control e u));
  exact e (Fin.controller keys bs f clock expand limit e go) z u a;
  D.Return (Inl u)

module RW = Atlas.KeySchedule.ActiveAppReplayWalk
module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module Back = Atlas.KeySchedule.ActiveAppBackedController

unfold let profiled (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n) (sh:Tl.shape) (tail:N.kernel Ep.local) =
  not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.End.x /\
  Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.End.p256 /\ TB.limit <= n /\
  n == TB.limit /\ Atlas.KeySchedule.ClientCertificate.wire_bound <= f.End.leaf_bound /\
  Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= f.End.names /\ None? f.End.read_budget /\ Tl.served f sh tail

// The fallback drive behind every exact dispatcher: tail steps of servers
// past their Finished write, then idle.
let fallback (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (e:C.setup) : CW.drive e =
  dispatch pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac e (RW.idle e)

let fallback_normal (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (e:C.setup) :
  Back.normalized e (fallback keys bs f clock sh e) =
  normal pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac e (RW.idle e) (RW.idle_normal e)

let fallback_reads (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (e:C.setup) :
  CU.unread_drive e (fallback keys bs f clock sh e) =
  unread pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac e (RW.idle e) (RW.idle_reads e)

let fallback_calls (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (sh:Tl.shape) (e:C.setup) (calls:nat) :
  Budget.bounded e (fallback keys bs f clock sh e) calls =
  bounded pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac e (RW.idle e) calls (RW.idle_calls e calls)

// Remaining turns cost nothing when they are server tail steps, and are
// otherwise charged in full.
let residual (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape) (profile:unit{profiled f sh tail})
  (e:C.setup{e.C.kernel == End.kernel keys bs f clock tail () /\ e.C.pub == pub}) :
  BW.costs e (RW.replay keys bs f clock tail sh profile e) =
  fun z a -> if Some? (select pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac e.C.index (F.control e z) a)
    then 0.0R else 1.0R

let other (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape) (profile:unit{profiled f sh tail})
  (rt:Atlas.KeySchedule.ActiveAppReadSim.tools) (e:C.setup{e.C.kernel == End.kernel keys bs f clock tail () /\ e.C.pub == pub /\ e.C.dh == f.End.x /\
    Atlas.KeySchedule.Primitives.agrees n e.C.pr /\ Atlas.KeySchedule.Transcript.agrees n e.C.parse})
  (expand:Write.expansions) (limit:nat)
  (z:BW.state e (RW.replay keys bs f clock tail sh profile e)) (a:N.action{CW.enabled e (F.control e z) a /\
      Atlas.KeySchedule.ActiveAppOriginRouting.Remaining? (RW.route keys bs f clock e.C.index (F.control e z) a) /\
      not (RW.handled keys bs f clock (F.control e z) a) /\ RW.chosen rt f clock e.C.parse e.C.kernel.N.credentials e.C.index (F.control e z) a == None}) :
  Tot (d:D.dist (W.branch e){G.coupled e (Fin.controller keys bs f clock expand limit e (fallback keys bs f clock sh e)) z a
    (residual keys bs f clock tail sh profile e z a) d}) =
  let xs = Reg.leaves (Alias.directory bs) in
  if Some? (select pub clock f.End.reader xs sh f.End.mac e.C.index (F.control e z) a) then
    (assert (fallback keys bs f clock sh e == dispatch pub clock f.End.reader (Reg.leaves (Alias.directory bs)) sh f.End.mac e (RW.idle e))
       by (FStar.Tactics.V2.norm [delta_only [`%fallback]; zeta]; FStar.Tactics.V2.trefl ());
     assert (residual keys bs f clock tail sh profile e z a == 0.0R);
     turn keys bs f clock sh tail () e expand limit (RW.idle e) z a)
  else RW.apart keys bs f clock tail sh profile rt e expand limit (fallback keys bs f clock sh e)
    (fallback_normal keys bs f clock sh e) z a

// The walk with server tail steps covered exactly: no drive or coupling
// premise remains, and only turns outside every dispatcher are charged.
let tailored (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t)
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape) (profile:unit{profiled f sh tail})
  (rt:Atlas.KeySchedule.ActiveAppReadSim.tools) (e:C.setup{e.C.kernel == End.kernel keys bs f clock tail () /\ e.C.pub == pub /\ e.C.dh == f.End.x /\
    Atlas.KeySchedule.Primitives.agrees n e.C.pr /\ Atlas.KeySchedule.Transcript.agrees n e.C.parse})
  (expand:Write.expansions{forall alg s l. expand alg s l == Atlas.KeySchedule.ActiveTrafficFinished.native alg s l})
  (limit:nat{Atlas.KeySchedule.Primitives.agrees limit e.C.pr}) (calls:nat{calls >= 11})
  (lim:nat{2*(e.C.limits.N.actions*calls+(2+2*e.C.limits.N.actions)) <= lim})
  (adv:N.adversary{adv.N.act == e.C.strategy}) (preprocess:TLS.DPatternReduction.stage -> Tot real)
  (entry sodh xtr xpd hash endpoint_hash early outputs:real) :
  Lemma (requires (let dom = RW.replay keys bs f clock tail sh profile e in let rest = fallback keys bs f clock sh e in
      let residual = residual keys bs f clock tail sh profile e in
      BW.primitive (BW.reduction e dom (RW.controller keys bs f clock rt expand limit e rest)
      (RW.normalized keys bs f clock rt expand limit e rest (fallback_normal keys bs f clock sh e))
      (RW.cost keys bs f clock tail sh profile rt e residual)
      (RW.turns keys bs f clock tail sh profile rt e expand limit rest (fallback_normal keys bs f clock sh e) residual (other keys bs f clock tail sh profile rt e expand limit))
      calls (RW.budget keys bs f clock rt expand limit e rest calls (fallback_calls keys bs f clock sh e calls)) e.C.pr lim adv preprocess
      entry sodh xtr xpd hash endpoint_hash early outputs)))
    (ensures (let dom = RW.replay keys bs f clock tail sh profile e in let rest = fallback keys bs f clock sh e in
      let residual = residual keys bs f clock tail sh profile e in
      BW.secure e dom (RW.controller keys bs f clock rt expand limit e rest)
      (RW.normalized keys bs f clock rt expand limit e rest (fallback_normal keys bs f clock sh e))
      (RW.cost keys bs f clock tail sh profile rt e residual)
      (RW.turns keys bs f clock tail sh profile rt e expand limit rest (fallback_normal keys bs f clock sh e) residual (other keys bs f clock tail sh profile rt e expand limit))
      calls (RW.budget keys bs f clock rt expand limit e rest calls (fallback_calls keys bs f clock sh e calls)) e.C.pr lim adv preprocess
      entry sodh xtr xpd hash endpoint_hash early outputs)) =
  RW.closed keys bs f clock tail sh profile rt e expand limit (fallback keys bs f clock sh e)
    (fallback_normal keys bs f clock sh e) (fallback_reads keys bs f clock sh e) calls (fallback_calls keys bs f clock sh e calls)
    (residual keys bs f clock tail sh profile e) (other keys bs f clock tail sh profile rt e expand limit)
    lim adv preprocess entry sodh xtr xpd hash endpoint_hash early outputs
