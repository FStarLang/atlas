module Atlas.KeySchedule.ActiveAppReadSim

// A key-holding simulator for the installed client reader. Given the server
// handshake traffic secret and the public reader state (V.result), `step`
// computes the exact public reply of the next protected drive (network read,
// local drain, or probe), the successor reader state, and the residual pending
// input. `exact` shows that the native classical kernel returns that reply
// deterministically, with no draws, no output and no milestones, for every
// attacker input; covered drives never accept the server Finished (those are
// excluded and left to the acceptance coupling).

module J = Atlas.KeySchedule.ActivePairJointState
module V = Atlas.KeySchedule.ActivePairReaderState
module View = Atlas.KeySchedule.ActivePairReceiveState
module Op = Atlas.KeySchedule.ActivePairReaderDispatch
module Cont = Atlas.KeySchedule.ActivePairReaderContinuation
module Succ = Atlas.KeySchedule.ActivePairReadSuccessor
module Exact = Atlas.KeySchedule.ActiveAppReadExact
module RD = Atlas.KeySchedule.ActiveClassicalReaderDispatch
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Limit = Atlas.KeySchedule.ActiveTranscriptBounds
module Cert = Atlas.KeySchedule.ClientCertificate
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveClientClock
module F = Atlas.KeySchedule.ActiveReadSchedule
module W = Atlas.KeySchedule.ActiveWaitingFinished
module Rd = Atlas.KeySchedule.ActiveClientRecord
module In = Atlas.KeySchedule.ActiveClientIngress
module G = Atlas.KeySchedule.ActiveFragment
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module D = Atlas.KeySchedule.ActiveReceiveDrive
module Ready = Atlas.KeySchedule.ActiveReceiveCheck
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Writer = Atlas.KeySchedule.ActiveTrafficWriter
module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module Open = Atlas.KeySchedule.ActiveProtectedOpening
module Siblings = Atlas.KeySchedule.ActiveSiblingRecords
module Drain = Atlas.KeySchedule.ActiveClientDrain
module CR = Atlas.KeySchedule.ActiveClientReadStep
module CJ = Atlas.KeySchedule.ActiveClientSession
module Input = Atlas.KeySchedule.ActivePairReceiptInput
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module CI = Atlas.KeySchedule.ClientInput
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DR = TLS13.Impl.Client.DrainReplay
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module SZ = FStar.SizeT
module Dist = SSProve.Distribution

#set-options "--z3rlimit 40"

// Executable tools. Each is pinned to its specification, so the simulator's
// replies are independent of the particular choice.
// The handshake traffic secrets on a shared secret and a ServerHello
// transcript digest.
let handshake_traffic (k d:B.bytes) : GTot (C.secret & C.secret) =
  let hs = TLS13.Keys.handshake_secret (TLS13.Keys.early_secret B.empty) k in
  TLS13.Keys.server_handshake_traffic_secret hs d,TLS13.Keys.client_handshake_traffic_secret hs d

type schedule = k:C.kex_shared_secret -> d:C.digest32 -> Tot (v:(C.secret & C.secret){v == handshake_traffic k d})

// The schedule is realizable: its domain is finite.
let concrete_schedule () : GTot schedule =
  let table = Atlas.KeySchedule.Finite.tabulate2 32 32
    (fun xs ys -> handshake_traffic (Atlas.KeySchedule.Encoding.to_bytes xs) (Atlas.KeySchedule.Encoding.to_bytes ys))
    (handshake_traffic B.empty B.empty) in
  let g (k:C.kex_shared_secret) (d:C.digest32) : v:(C.secret & C.secret){v == handshake_traffic k d} =
    Atlas.KeySchedule.Encoding.bytes_inverse k; Atlas.KeySchedule.Encoding.bytes_inverse d;
    table (Atlas.KeySchedule.Encoding.from_bytes k) (Atlas.KeySchedule.Encoding.from_bytes d) in
  g

noeq type tools = {
  hash:h:Hash.hash{Hash.realizes h};
  mac:m:Mac.mac{Mac.realizes m};
  expand:e:Write.expansions{forall alg s l. e alg s l == Tr.native alg s l};
  opener:Open.family;
  p256:(leaf:B.bytes{B.length leaf <= Cert.wire_bound} -> Tot (ok:bool{
    ok <==> C.credential_signature_scheme leaf == TLS13.Types.Ecdsa_secp256r1_sha256}));
  schedule:schedule
}

let opener (t:tools) (alg:C.aead_alg) (ks:C.secret) (seq:nat) : Rd.opener =
  t.opener (Writer.writer alg seq (t.expand alg ks Tr.RecordKey) (t.expand alg ks Tr.RecordIV))

let test (t:tools) (alg:C.aead_alg) (ks:C.secret) (transcript:B.bytes) : Mac.word -> bool =
  Ready.verified t.mac (t.expand alg ks Tr.Finished) (Hash.digest t.hash transcript)

let input (q:B.bytes) (offered:nat) = B.take (min offered (B.length q)) q

let accepting (post:V.result) =
  match post.projection with Some v -> v.meta.control = W.accepted | None -> true

// The Finished tag a waiting network read would verify, if any. Reads that
// verify the server Finished are excluded from `step` (see `wait_finish`).
let waits (p:G.parser) (r:V.reader) (left:nat) (wire:B.bytes) (o:Rd.opener) (test:Mac.word -> bool)
  : option Mac.word =
  let pre = r.pre in let m = pre.meta in let len = B.length pre.transcript in
  if left = 0 || m.control <> W.waiting then None else
  let how = Rd.choose o (CI.structurally_ready m pre.seq len) m pre.seq pre.buf (Atlas.KeySchedule.Encoding.from_bytes wire) in
  let _,_,tag = Ready.eval (W.decide p m pre.seq len pre.buf how) test in tag

let step (t:tools) (p:U.profile) (alg:C.aead_alg) (ks:C.secret) (rd:V.result) (q:B.bytes) (offered:nat)
  : option (N.status & V.result & B.bytes) =
  match rd.projection with None -> None | Some view ->
  match V.prepare rd.pc view rd.physical' rd.ahead' with None -> None | Some r ->
  match r.operation with
  | V.NetworkRead ->
    let fr = F.receive (input q offered) r.physical r.ahead In.capacity r.ticks p.width in
    if Some? (waits p.parser r fr.left fr.buffered (opener t alg ks r.pre.seq) (test t alg ks r.pre.transcript)) then None else
    let post = Succ.observed r fr.physical fr.buffered fr.left (opener t alg ks r.pre.seq) p.parser
      (test t alg ks r.pre.transcript) in
    Some (K.public_status post.pc,(post <: V.result),B.drop fr.used q)
  | V.LocalDrain ->
    let a = Ready.eval (Ready.drain p.parser r.pre.meta r.pre.seq (B.length r.pre.transcript) r.pre.buf)
      (test t alg ks r.pre.transcript) in
    let post = V.drain_result r a in
    if accepting post then None else Some (K.public_status post.pc,(post <: V.result),B.drop 0 q)
  | V.ProbeRead -> Some (N.Running,V.probe r,B.drop 0 q)
  | _ -> None

// The native kernel and the dispatcher for the three reader operations
// (validation and signature checks are local and handled separately).

let held (g:J.reading) (rd:V.result) (ep:E.local) = J.installed_at g rd ep

private let selected (g:J.reading) (rd:V.result) (ep:E.local{held g rd ep}) :
  Lemma (match V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' with
    | None -> False | Some r ->
      (r.operation == V.NetworkRead \/ r.operation == V.LocalDrain \/ r.operation == V.ProbeRead) ==>
      Op.select ep (Op.action_at g rd ep 0) == Some r.operation /\ Op.enabled ep 0 r.operation) =
  J.prepared_at g rd ep;
  J.enabled_at g rd ep 0 0;
  let a = Op.action_at g rd ep 0 in
  let Some r = V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' in
  match rd.pc,a,r.operation with
  | K.Read _,None,V.NetworkRead | K.Drain _,None,V.LocalDrain -> ()
  | K.Tick _,Some act,V.ProbeRead ->
    assert (~(TLS13.Impl.Client.local_action_enabled ep.conn 0 0 act.CT.next_local_kind))
  | _ -> ()

let key (t:tools) (g:J.reading) (rd:V.result) (ep:E.local{held g rd ep}) :
  Lemma (let rr = ep.conn.cs_model.model_record.record_read in
    Rd.opens In.capacity rr (opener t g.alg g.ks rr.seq) /\
    test t g.alg g.ks ep.conn.cs_model.model_handshake.hs_transcript == D.test t.hash t.mac ep.conn) =
  Siblings.client_reader ep.conn;
  let rr = ep.conn.cs_model.model_record.record_read in
  assert ((Some?.v ep.conn.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).CS.traffic_secret == g.ks);
  assert (t.expand g.alg g.ks Tr.RecordKey == Tr.native g.alg g.ks Tr.RecordKey);
  assert (t.expand g.alg g.ks Tr.RecordIV == Tr.native g.alg g.ks Tr.RecordIV);
  assert (t.expand g.alg g.ks Tr.Finished == Tr.native g.alg g.ks Tr.Finished);
  assert (rr == Writer.writer g.alg rr.seq (t.expand g.alg g.ks Tr.RecordKey) (t.expand g.alg g.ks Tr.RecordIV));
  let tr = ep.conn.cs_model.model_handshake.hs_transcript in
  assert (Tr.native g.alg g.ks Tr.Finished == TLS13.Keys.finished_key g.ks);
  assert (test t g.alg g.ks tr == Ready.verified t.mac (TLS13.Keys.finished_key g.ks) (Hash.digest t.hash tr))
    by (FStar.Tactics.norm [delta_only [`%test]]; FStar.Tactics.smt ());
  assert (D.test t.hash t.mac ep.conn == Ready.verified t.mac (TLS13.Keys.finished_key g.ks) (Hash.digest t.hash tr))
    by (FStar.Tactics.norm [delta_only [`%D.test]; iota; zeta]; FStar.Tactics.smt ())

private let unwaiting (x:E.local{E.reads x /\ x.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    x.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (ticks:pos{x.pc == E.Client (K.Read ticks)}) (history:TLS13.Crypto.RandomTrace.trace)
  (offered:B.bytes) (cap:nat) (width:nat -> nat) (server_fuel:SZ.t{SZ.v server_fuel > 0}) (net app:B.bytes)
  (f:Rd.opener{Rd.opens In.capacity x.conn.cs_model.model_record.record_read f}) :
  Lemma (requires (E.read x history offered cap width server_fuel net app).milestones <> [])
    (ensures x.conn.cs_model.model_control == W.waiting) =
  let cs = x.conn in
  let q = E.read x history offered cap width server_fuel net app in
  let r = F.receive offered x.physical x.ahead In.capacity ticks width in
  (match cs.cs_model.model_control with | CS.ControlNew | CS.ControlHandshaking _ -> () | _ -> false_elim ());
  CR.receipt cs history offered x.ahead width (SZ.uint_to_t ticks) net app cap;
  CJ.first_journal cs (Proj.quantum E.project q);
  let _,left,a = CR.client_quantum cs history offered x.ahead width (SZ.uint_to_t ticks) net app cap in
  assert (a == Proj.quantum E.project q);
  assert (r.left > 0);
  eliminate exists (resp:CT.client_buffer_response). DR.network cs a.local' resp r.buffered net net app app /\
    SZ.v resp.consumed_len <= B.length r.buffered /\ a.consumed == r.used /\ left == B.drop (SZ.v resp.consumed_len) r.buffered
  with Input.read_phase cs q.local'.conn In.capacity f resp r.buffered net net app app

// A waiting read that records an acceptance verifies a Finished tag.
private let quiet_wait (x:E.local{E.reads x /\ x.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    x.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake /\
    x.conn.cs_model.model_control == W.waiting})
  (ticks:pos{x.pc == E.Client (K.Read ticks)}) (history:TLS13.Crypto.RandomTrace.trace)
  (offered:B.bytes) (cap:nat) (width:nat -> nat) (server_fuel:SZ.t{SZ.v server_fuel > 0}) (net app:B.bytes)
  (f:Rd.opener{Rd.opens In.capacity x.conn.cs_model.model_record.record_read f})
  (p:G.parser{G.parses 16640 p}) (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) :
  Lemma (requires (E.read x history offered cap width server_fuel net app).milestones <> [])
    (ensures (let cs = x.conn in let r = F.receive offered x.physical x.ahead In.capacity ticks width in
      let t = cs.cs_model.model_handshake.hs_transcript in
      let _,_,tag = Ready.eval (W.open_input p (CI.structural cs) cs.cs_model.model_record.record_read.seq (B.length t)
        (G.project cs.cs_model) f (Atlas.KeySchedule.Encoding.from_bytes r.buffered)) (D.test hash mac cs) in
      r.left > 0 /\ Some? tag)) =
  let cs = x.conn in
  let q = E.read x history offered cap width server_fuel net app in
  let r = F.receive offered x.physical x.ahead In.capacity ticks width in
  CR.receipt cs history offered x.ahead width (SZ.uint_to_t ticks) net app cap;
  CJ.first_journal cs (Proj.quantum E.project q);
  let _,left,a = CR.client_quantum cs history offered x.ahead width (SZ.uint_to_t ticks) net app cap in
  assert (a == Proj.quantum E.project q);
  assert (r.left > 0);
  eliminate exists (resp:CT.client_buffer_response). DR.network cs a.local' resp r.buffered net net app app /\
    SZ.v resp.consumed_len <= B.length r.buffered /\ a.consumed == r.used /\ left == B.drop (SZ.v resp.consumed_len) r.buffered
  with (
    Input.read cs q.local'.conn hash mac p In.capacity f resp r.buffered net net app app;
    W.network hash mac p cs q.local'.conn In.capacity f resp r.buffered net net app app)

private let drain_view (g:J.reading) (rd:V.result) (ep:E.local{held g rd ep})
  (r:V.reader{ep.pc == E.Client (K.Drain r.ticks) /\ r.pre == View.view ep.conn /\
    r.physical == ep.physical /\ r.ahead == ep.ahead})
  (h:TLS13.Crypto.RandomTrace.trace) (av cap:nat) (p:G.parser{G.parses 16640 p})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) :
  Lemma (let q = E.client_drain ep h av cap in
    let a = Ready.eval (Ready.pending p ep.conn) (D.test hash mac ep.conn) in let post = V.drain_result r a in
    post.projection == Some (View.view q.local'.conn) /\
    (q.milestones <> [] ==> q.local'.conn.cs_model.model_control == W.accepted)) =
  let q = E.client_drain ep h av cap in
  Drain.generates ep.conn h r.ticks;
  Atlas.KeySchedule.ActivePairReaderRoom.room ep.conn;
  Ready.agrees ep.conn hash mac g.ks;
  V.drain_exact r ep.conn q.local'.conn p (D.test hash mac ep.conn);
  if Cons? q.milestones then (
    CJ.first_journal ep.conn (Proj.quantum E.project q);
    Drain.first ep.conn)

let exact (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:Prov.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.leaf_bound /\ None? f.read_budget})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (t:tools) (g:J.reading) (rd:V.result) (ep:E.local{held g rd ep /\
    g.profile == f.profiles ep.conn.cs_model.model_config.config_server_name})
  (q:B.bytes) (offered:nat) (h:N.rng_history) (cap:nat) (work:pos) :
  Lemma (requires Some? (step t g.profile g.alg g.ks rd q offered))
    (ensures (let Some (status,rd',q') = step t g.profile g.alg g.ks rd q offered in
      exists (x:N.quantum E.local N.Client (B.length (input q offered)) cap).
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h (input q offered) cap work == Dist.Return x /\
      x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.milestones == [] /\
      x.outcome == status /\ B.drop x.consumed q == q' /\
      (status == N.Running ==> held g rd' x.local'))) =
  let p = g.profile in let bs' = input q offered in
  J.prepared_at g rd ep;
  selected g rd ep;
  key t g rd ep;
  let Some r = V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' in
  let name = ep.conn.cs_model.model_config.config_server_name in
  assert (EP.widths f ep == p.width) by
    (FStar.Tactics.norm [delta_only [`%EP.widths]; iota; zeta]; FStar.Tactics.smt ());
  RD.io_at s bs f fuel tail () g rd ep r.operation h bs' cap work;
  let Some (status,rd',q') = step t p g.alg g.ks rd q offered in
  let x = Op.drive ep B.empty B.empty r.operation [] bs' cap p.width p.other f.room in
  let rr = ep.conn.cs_model.model_record.record_read in
  let o = opener t g.alg g.ks rr.seq in
  (match r.operation with
  | V.NetworkRead ->
    Exact.network ep r [] bs' cap p.width p.other B.empty B.empty o p.parser t.hash t.mac;
    Cont.network_at g rd ep r [] bs' cap p.width p.other B.empty B.empty o p.parser t.hash t.mac;
    if Cons? x.milestones then (
      unwaiting ep r.ticks [] bs' cap p.width p.other B.empty B.empty o;
      quiet_wait ep r.ticks [] bs' cap p.width p.other B.empty B.empty o p.parser t.hash t.mac)
  | V.LocalDrain ->
    drain_view g rd ep r [] (B.length bs') cap p.parser t.hash t.mac;
    Cont.drain_at g rd ep r [] (B.length bs') cap p.parser t.hash t.mac
  | V.ProbeRead -> ()
  | _ -> ());
  introduce exists (x:N.quantum E.local N.Client (B.length bs') cap).
    (EP.kernel s bs f fuel tail ()).drive N.Client ep h bs' cap work == Dist.Return x /\
    x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.milestones == [] /\
    x.outcome == status /\ B.drop x.consumed q == q' /\ (status == N.Running ==> held g rd' x.local')
  with x and ()

// The drive that verifies the server Finished: a local drain whose successor
// reader is accepted. The simulator predicts its status and the successor
// view; `finished` shows the native kernel returns, deterministically and
// with no output or draws, exactly one acceptance milestone, the native mark
// of the pre-drain handshake through the successor transcript.

module Acc = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module PD = Atlas.KeySchedule.ActiveClientProtectedDrain
module OL = Atlas.KeySchedule.ActiveClientOfferLaw

let finish (t:tools) (p:U.profile) (alg:C.aead_alg) (ks:C.secret) (rd:V.result) : option (N.status & View.projection) =
  match rd.projection with None -> None | Some view ->
  match V.prepare rd.pc view rd.physical' rd.ahead' with None -> None | Some r ->
  match r.operation with
  | V.LocalDrain ->
    let a = Ready.eval (Ready.drain p.parser r.pre.meta r.pre.seq (B.length r.pre.transcript) r.pre.buf)
      (test t alg ks r.pre.transcript) in
    let post = V.drain_result r a in
    (match post.projection with
     | Some v -> if v.meta.control = W.accepted then Some (K.public_status post.pc,v) else None
     | None -> None)
  | _ -> None

let finish_step (t:tools) (p:U.profile) (alg:C.aead_alg) (ks:C.secret) (rd:V.result) (q:B.bytes) (offered:nat) :
  Lemma (requires Some? (finish t p alg ks rd)) (ensures None? (step t p alg ks rd q offered)) = ()

#push-options "--z3rlimit 80"
let finished (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:Prov.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.leaf_bound /\ None? f.read_budget})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (t:tools) (g:J.reading) (rd:V.result) (ep:E.local{held g rd ep /\
    g.profile == f.profiles ep.conn.cs_model.model_config.config_server_name})
  (h:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires Some? (finish t g.profile g.alg g.ks rd))
    (ensures (let Some (status,v) = finish t g.profile g.alg g.ks rd in
      PD.selected Limit.limit f.leaf_bound ep.conn /\ B.length v.View.transcript <= Limit.limit /\
      (exists (x:N.quantum E.local N.Client (B.length input) cap).
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h input cap work == Dist.Return x /\
      x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.consumed == 0 /\ x.outcome == status /\
      x.milestones == [Acc.mark f.protected.installs f.point ep.conn.cs_model.model_handshake v.View.transcript] /\
      PD.finished_shape ep.conn x.local'.conn /\ View.view x.local'.conn == v /\
      x.local'.physical == ep.physical /\ x.local'.ahead == ep.ahead /\
      (match ep.pc with | E.Client (K.Drain t) -> x.local'.pc == E.Client (K.boundary (t-1) x.local'.conn) | _ -> False)))) =
  let p = g.profile in let n = B.length input in
  J.prepared_at g rd ep;
  selected g rd ep;
  key t g rd ep;
  let Some r = V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' in
  assert (r.operation == V.LocalDrain);
  assert (EP.widths f ep == p.width) by
    (FStar.Tactics.norm [delta_only [`%EP.widths]; iota; zeta]; FStar.Tactics.smt ());
  RD.io_at s bs f fuel tail () g rd ep V.LocalDrain h input cap work;
  drain_view g rd ep r [] n cap p.parser t.hash t.mac;
  Cont.drain_at g rd ep r [] n cap p.parser t.hash t.mac;
  let q = E.client_drain ep [] n cap in
  let Some (status,v) = finish t p g.alg g.ks rd in
  assert (v == View.view q.local'.conn);
  assert (q.local'.conn.cs_model.model_control == W.accepted);
  if OL.quiet_drain ep then (
    OL.drain_exact ep [] n cap;
    assert (q.local'.conn == ep.conn);
    false_elim ())
  else (
    let tools = EP.drain_tools f in
    assert (PD.enabled Limit.limit f.leaf_bound ep);
    assert (q == PD.issue tools ep n cap);
    let after,events = PD.run tools ep.conn in
    assert (q.local'.conn == after /\ q.milestones == events);
    assert (Cons? events);
    introduce exists (x:N.quantum E.local N.Client n cap).
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h input cap work == Dist.Return x /\
      x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.consumed == 0 /\ x.outcome == status /\
      x.milestones == [Acc.mark f.protected.installs f.point ep.conn.cs_model.model_handshake v.View.transcript] /\
      PD.finished_shape ep.conn x.local'.conn /\ View.view x.local'.conn == v /\
      x.local'.physical == ep.physical /\ x.local'.ahead == ep.ahead /\
      (match ep.pc with | E.Client (K.Drain t) -> x.local'.pc == E.Client (K.boundary (t-1) x.local'.conn) | _ -> False)
    with q and ())
#pop-options
