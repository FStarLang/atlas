module Atlas.KeySchedule.ActivePairEarlyDrive

module Net = Atlas.KeySchedule.ActivePairWaitingDrive
module Reader = Atlas.KeySchedule.ActivePairClientReader
module V = Atlas.KeySchedule.ActivePairReaderState
module Turns = Atlas.KeySchedule.ActivePairReaderTurns
module Frame = Atlas.KeySchedule.ActivePairReaderFrame
module Early = Atlas.KeySchedule.ActivePairRecordTurn
module W = Atlas.KeySchedule.ActiveWaitingFinished
module View = Atlas.KeySchedule.ActivePairReceiveState
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Commit = Atlas.KeySchedule.ActivePairClientCommit
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module K = Atlas.KeySchedule.ActiveClientClock
module CI = Atlas.KeySchedule.ClientInput
module Rd = Atlas.KeySchedule.ActiveClientRecord
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module H = Atlas.KeySchedule.ActiveFinishedInstall
module C = TLS13.Crypto.Spec
module T = Atlas.KeySchedule.ActiveTargetInteraction
module B = TLS13.Bytes
module Enc = Atlas.KeySchedule.Encoding

type drive (s:Type0) (h:H.handle) (alg:C.aead_alg) = x:Net.network s h alg{x.r.pre.meta.control <> W.waiting}

let reply (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:drive s h alg) =
  let f = Net.fifo x in let pre = x.r.pre in let gate = CI.structurally_ready pre.meta pre.seq (B.length pre.transcript) in
  if f.left = 0 then None else
    let how = Rd.choose (x.op pre.seq x.key x.iv) gate pre.meta pre.seq pre.buf (Enc.from_bytes f.buffered) in
    Some (how,Rd.outcome pre.meta gate View.no_hello how)

let post (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:drive s h alg) =
  V.early_result x.f.cell x.f.offered x.r x.width x.p (reply x)

let resume (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:drive s h alg) =
  let shadow = Commit.commit x.b x.client x.blank x.f.world x.f.cell x.f.offered x.f.cap
    (Net.fifo x).used (K.public_status (post x).pc) in
  Wait.turn #E.local #s #h #alg x.client x.server x.blank x.b x.k x.a x.f.remaining shadow (Wait.clean (x.resume (post x)))

let exact (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (x:drive s h alg) :
  Lemma (Net.run x Frame.initial == T.advance x.hash x.key x.iv (resume x) (fun st -> x.out st)) =
  let r = x.r in let f = Net.fifo x in [@@FStar.Attributes.inline_let_vc] let pre = r.pre in
  let wire = Enc.from_bytes f.buffered in let op = x.op pre.seq in
  [@@FStar.Attributes.inline_let_vc] let action = Early.scheduled #h #alg pre.meta pre.seq (B.length pre.transcript) pre.buf View.no_hello f.left wire op in
  [@@FStar.Attributes.inline_let_vc] let finish (v:option Early.result) = V.completed_at #s r (V.early_result x.f.cell x.f.offered r x.width x.p v) in
  Net.unroll x Frame.initial;
  assert (V.local_post r x.checks == None);
  assert (Net.turn x Frame.initial == Reader.record #E.local #s #h #alg x.f.cell x.f.offered r x.width x.p op ());
  assert (V.early_input x.f.cell x.f.offered r x.width == (f.left,wire));
  assert (Reader.record_turn #E.local #s #h #alg x.f.cell x.f.offered r x.width x.p op (f.left,wire) ==
    Map.map_turn finish action) by (FStar.Tactics.norm [delta_only [`%Reader.record_turn]; iota; zeta]; FStar.Tactics.trefl ());
  assert (Net.turn x Frame.initial == Map.map_turn finish action);
  Map.mapped x.hash x.key x.iv finish action (Net.next x Frame.initial);
  Early.unfold_scheduled x.hash x.key x.iv pre.meta pre.seq (B.length pre.transcript) pre.buf View.no_hello f.left wire op
    (fun v -> Net.next x Frame.initial (finish v));
  assert (Net.next x Frame.initial (V.completed_at #s r (post x)) == Net.run x (V.CommitRead (post x))) by
    (FStar.Tactics.norm [delta_only [`%Net.next;`%V.completed_at;`%V.completed]; iota; zeta]; FStar.Tactics.trefl ());
  assert (V.used x.f.cell x.f.offered r x.width == f.used);
  Turns.commit x.client x.server x.blank x.b x.k x.a x.width x.p x.checks x.op x.resume x.f r (post x) x.hash x.key x.iv x.out
