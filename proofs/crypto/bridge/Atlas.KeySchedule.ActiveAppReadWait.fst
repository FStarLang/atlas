module Atlas.KeySchedule.ActiveAppReadWait

// The waiting network read that verifies the server Finished. From the
// server handshake traffic secret and the public reader state, `finish`
// predicts the reply status, the verified transcript, the successor reader
// and the residual input. `finished` shows that the native kernel returns,
// deterministically and with no output or draws, exactly one acceptance
// milestone: the native mark of the pre-read handshake through that transcript.

module RS = Atlas.KeySchedule.ActiveAppReadSim
module WI = Atlas.KeySchedule.ActiveWaitingIssue
module J = Atlas.KeySchedule.ActivePairJointState
module V = Atlas.KeySchedule.ActivePairReaderState
module View = Atlas.KeySchedule.ActivePairReceiveState
module Op = Atlas.KeySchedule.ActivePairReaderDispatch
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
module CR = Atlas.KeySchedule.ActiveClientReadStep
module CJ = Atlas.KeySchedule.ActiveClientSession
module Input = Atlas.KeySchedule.ActivePairReceiptInput
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module CI = Atlas.KeySchedule.ClientInput
module Acc = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module PD = Atlas.KeySchedule.ActiveClientProtectedDrain
module PR = Atlas.KeySchedule.ActiveProtectedRecordStep
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DR = TLS13.Impl.Client.DrainReplay
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module M = TLS13.Messages
module WS = TLS13.Wire.Spec
module SZ = FStar.SizeT
module Dist = SSProve.Distribution

#set-options "--z3rlimit 40"

let finish (t:RS.tools) (p:U.profile) (alg:C.aead_alg) (ks:C.secret) (rd:V.result) (q:B.bytes) (offered:nat)
  : option (N.status & B.bytes & V.result & B.bytes) =
  match rd.projection with None -> None | Some view ->
  match V.prepare rd.pc view rd.physical' rd.ahead' with None -> None | Some r ->
  match r.operation with
  | V.NetworkRead ->
    let fr = F.receive (RS.input q offered) r.physical r.ahead In.capacity r.ticks p.width in
    let o = RS.opener t alg ks r.pre.seq in let test = RS.test t alg ks r.pre.transcript in
    (match RS.waits p.parser r fr.left fr.buffered o test with
     | None -> None
     | Some v ->
       let post = Succ.observed r fr.physical fr.buffered fr.left o p.parser test in
       Some (K.public_status post.pc,W.through r.pre.transcript (Some v),(post <: V.result),B.drop fr.used q))
  | _ -> None

let finish_step (t:RS.tools) (p:U.profile) (alg:C.aead_alg) (ks:C.secret) (rd:V.result) (q:B.bytes) (offered:nat) :
  Lemma (requires Some? (finish t p alg ks rd q offered)) (ensures None? (RS.step t p alg ks rd q offered)) = ()

private let selected (g:J.reading) (rd:V.result) (ep:E.local{RS.held g rd ep}) :
  Lemma (match V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' with
    | None -> False | Some r ->
      r.operation == V.NetworkRead ==>
      Op.select ep (Op.action_at g rd ep 0) == Some r.operation /\ Op.enabled ep 0 r.operation) =
  J.prepared_at g rd ep;
  J.enabled_at g rd ep 0 0;
  let a = Op.action_at g rd ep 0 in
  let Some r = V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' in
  match rd.pc,a,r.operation with
  | K.Read _,None,V.NetworkRead -> ()
  | _ -> ()

private let through_tag (t:B.bytes) (v:Mac.word) :
  Lemma (W.through t (Some v) == B.append t (WS.serialize_handshake (M.Finished v))) =
  Atlas.KeySchedule.Finished.wire_realizes v;
  Atlas.KeySchedule.Encoding.bytes_inverse (WS.serialize_handshake (M.Finished v))

// A waiting read whose record verifies a Finished tag accepts it, through
// the pre-read transcript extended by that Finished.
private let accepts (x:E.local{E.reads x /\ x.conn.cs_model.model_config.config_role == CS.ClientEndpoint /\
    x.conn.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake /\
    x.conn.cs_model.model_control == W.waiting})
  (ticks:pos{x.pc == E.Client (K.Read ticks)}) (history:TLS13.Crypto.RandomTrace.trace)
  (offered:B.bytes) (cap:nat) (width:nat -> nat) (server_fuel:SZ.t{SZ.v server_fuel > 0}) (net app:B.bytes)
  (f:Rd.opener{Rd.opens In.capacity x.conn.cs_model.model_record.record_read f})
  (p:G.parser{G.parses 16640 p}) (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) :
  Lemma (requires (F.receive offered x.physical x.ahead In.capacity ticks width).left > 0)
    (ensures (let cs = x.conn in let r = F.receive offered x.physical x.ahead In.capacity ticks width in
      let t = cs.cs_model.model_handshake.hs_transcript in
      let _,_,tag = Ready.eval (W.open_input p (CI.structural cs) cs.cs_model.model_record.record_read.seq (B.length t)
        (G.project cs.cs_model) f (Atlas.KeySchedule.Encoding.from_bytes r.buffered)) (D.test hash mac cs) in
      let q = E.read x history offered cap width server_fuel net app in
      match tag with | None -> True | Some v ->
        q.local'.conn.cs_model.model_control == W.accepted /\
        q.local'.conn.cs_model.model_handshake.hs_transcript == B.append t (WS.serialize_handshake (M.Finished v)))) =
  let cs = x.conn in
  let q = E.read x history offered cap width server_fuel net app in
  let r = F.receive offered x.physical x.ahead In.capacity ticks width in
  CR.receipt cs history offered x.ahead width (SZ.uint_to_t ticks) net app cap;
  let _,left,a = CR.client_quantum cs history offered x.ahead width (SZ.uint_to_t ticks) net app cap in
  assert (a == Proj.quantum E.project q);
  eliminate exists (resp:CT.client_buffer_response). DR.network cs a.local' resp r.buffered net net app app /\
    SZ.v resp.consumed_len <= B.length r.buffered /\ a.consumed == r.used /\ left == B.drop (SZ.v resp.consumed_len) r.buffered
  with (
    W.network hash mac p cs q.local'.conn In.capacity f resp r.buffered net net app app)

#push-options "--z3rlimit 120"
let finished (#pub:N.public_setup) (#time:SZ.t) (#count:pos)
  (s:Prov.provisioning count) (bs:list (Alias.binding s))
  (f:EP.parameters pub time Limit.limit{Cert.wire_bound <= f.leaf_bound /\ None? f.read_budget})
  (fuel:SZ.t) (tail:N.kernel E.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (t:RS.tools) (g:J.reading) (rd:V.result) (ep:E.local{RS.held g rd ep /\
    g.profile == f.profiles ep.conn.cs_model.model_config.config_server_name})
  (q:B.bytes) (offered:nat) (h:N.rng_history) (cap:nat) (work:pos) :
  Lemma (requires Some? (finish t g.profile g.alg g.ks rd q offered))
    (ensures (let Some (status,through,post,q') = finish t g.profile g.alg g.ks rd q offered in
      PD.selected Limit.limit f.leaf_bound ep.conn /\ B.length through <= Limit.limit /\
      (exists (x:N.quantum E.local N.Client (B.length (RS.input q offered)) cap).
      (EP.kernel s bs f fuel tail ()).drive N.Client ep h (RS.input q offered) cap work == Dist.Return x /\
      x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.outcome == status /\ B.drop x.consumed q == q' /\
      x.milestones == [Acc.mark f.protected.installs f.point ep.conn.cs_model.model_handshake through] /\
      PD.finished_shape ep.conn x.local'.conn /\ x.local'.pc == E.Client post.pc /\
      x.local'.conn.cs_model.model_handshake.hs_transcript == through /\
      (status == N.Running ==> post.projection == Some (View.view x.local'.conn) /\
        post.physical' == x.local'.physical /\ post.ahead' == x.local'.ahead)))) =
  let p = g.profile in let bs' = RS.input q offered in
  J.prepared_at g rd ep;
  selected g rd ep;
  RS.key t g rd ep;
  let Some r = V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' in
  assert (r.operation == V.NetworkRead);
  assert (EP.widths f ep == p.width) by
    (FStar.Tactics.norm [delta_only [`%EP.widths]; iota; zeta]; FStar.Tactics.smt ());
  RD.io_at s bs f fuel tail () g rd ep V.NetworkRead h bs' cap work;
  let Some (status,through,post,q') = finish t p g.alg g.ks rd q offered in
  let x = Op.drive ep B.empty B.empty V.NetworkRead [] bs' cap p.width p.other f.room in
  let rr = ep.conn.cs_model.model_record.record_read in
  let o = RS.opener t g.alg g.ks rr.seq in
  let fr = F.receive bs' r.physical r.ahead In.capacity r.ticks p.width in
  let tr = ep.conn.cs_model.model_handshake.hs_transcript in
  let Some v = RS.waits p.parser r fr.left fr.buffered o (RS.test t g.alg g.ks r.pre.transcript) in
  assert (ep.conn.cs_model.model_control == W.waiting);
  Exact.network ep r [] bs' cap p.width p.other B.empty B.empty o p.parser t.hash t.mac;
  Succ.running ep r [] bs' cap p.width p.other B.empty B.empty o p.parser t.hash t.mac;
  accepts ep r.ticks [] bs' cap p.width p.other B.empty B.empty o p.parser t.hash t.mac;
  through_tag tr v;
  WI.issued (EP.drain_tools f) f.open_record (EP.widths f ep) ep bs' cap;
  introduce exists (x:N.quantum E.local N.Client (B.length bs') cap).
    (EP.kernel s bs f fuel tail ()).drive N.Client ep h bs' cap work == Dist.Return x /\
    x.emitted == B.empty /\ x.draws == [] /\ x.attempts == [] /\ x.outcome == status /\ B.drop x.consumed q == q' /\
    x.milestones == [Acc.mark f.protected.installs f.point ep.conn.cs_model.model_handshake through] /\
    PD.finished_shape ep.conn x.local'.conn /\ x.local'.pc == E.Client post.pc /\
      x.local'.conn.cs_model.model_handshake.hs_transcript == through /\
    (status == N.Running ==> post.projection == Some (View.view x.local'.conn) /\
      post.physical' == x.local'.physical /\ post.ahead' == x.local'.ahead)
  with x and ()
#pop-options
