module Atlas.KeySchedule.ActivePairClientReader

open Atlas.KeySchedule.ActivePairReaderState
module State = Atlas.KeySchedule.ActivePairReceiveState
module T = Atlas.KeySchedule.ActiveTargetInteraction
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Early = Atlas.KeySchedule.ActivePairRecordTurn
module Waiting = Atlas.KeySchedule.ActivePairWaitingTurn
module S = Atlas.KeySchedule.ActiveSiblingRecords
module Rd = Atlas.KeySchedule.ActiveClientRecord
module G = Atlas.KeySchedule.ActiveFragment
module N = Atlas.KeySchedule.ActiveHandshake
module C = TLS13.Crypto.Spec
module H = Atlas.KeySchedule.ActiveFinishedInstall
module I = Atlas.KeySchedule.ActivePairInterleaving
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Frame = Atlas.KeySchedule.ActivePairReaderFrame
module Local = Atlas.KeySchedule.ActivePairClientChecks

#set-options "--z3rlimit 10"

let move (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (r:reader) (post:bounded_result r) : T.turn h alg (bounded_successor r (Open #s)) =
  T.Move (completed_at r post)

let drain (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (r:reader) (p:G.parser) (_:unit) : T.turn h alg (bounded_successor r (Open #s)) =
  Map.map_turn #G.attempt #(bounded_successor r (Open #s)) #h #alg (fun v -> completed_at #s r (drain_result r v))
    (Atlas.KeySchedule.ActivePairControllerDrain.turn #h #alg (transcript r) r.pre.meta r.pre.seq r.pre.buf p)

let schedule (#l #s:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy) (remaining:nat)
  (r:reader) (resume:result -> I.boundary l -> s) (post:result) (shadow:N.world l) : T.turn h alg (bounded_successor r (CommitRead post)) =
  Map.map_turn (resumed_at r post) (Wait.turn client server blank b k a remaining shadow (Wait.clean (resume post)))

let opened (#s:Type0) (#h:H.handle) (#alg:C.aead_alg) (r:reader) (op:S.operation alg (option Rd.opened)) (wire:TLS.Types.bytes) :
  T.turn h alg (bounded_successor r (Open #s)) =
  Map.map_turn (opened_at #s r) (Waiting.opened r.pre.meta r.pre.seq (TLS13.Bytes.length r.pre.transcript) r.pre.buf wire op)

let record_turn (#l #s:Type0) (#h:H.handle) (#alg:C.aead_alg) (cell:N.cell l) (offered:nat) (r:reader)
  (width:nat -> nat) (p:G.parser) (op:S.operation alg (option Rd.opened)) (input:nat & TLS.Types.bytes) : T.turn h alg (bounded_successor r (Open #s)) =
  let left,wire = input in
  Map.map_turn #(option Early.result) #(bounded_successor r (Open #s)) #h #alg
    (fun v -> completed_at #s r (early_result cell offered r width p v))
    (Early.scheduled #h #alg r.pre.meta r.pre.seq (TLS13.Bytes.length r.pre.transcript) r.pre.buf State.no_hello left wire op)

let record (#l #s:Type0) (#h:H.handle) (#alg:C.aead_alg) (cell:N.cell l) (offered:nat) (r:reader)
  (width:nat -> nat) (p:G.parser) (op:S.operation alg (option Rd.opened)) (_:unit) : T.turn h alg (bounded_successor r (Open #s)) =
  record_turn cell offered r width p op (early_input cell offered r width)

let tag_turn (#l #s:Type0) (#h:H.handle) (#alg:C.aead_alg) (cell:N.cell l) (offered:nat) (r:reader)
  (width:nat -> nat) (how:Rd.decision) (d:option (Atlas.KeySchedule.ActiveReceiveCheck.decision Atlas.KeySchedule.ActiveWaitingFinished.reply)) :
  T.turn h alg (bounded_successor r (CheckTag #s how)) =
  match d with
  | Some d -> Map.map_turn (fun v -> checked_at #s r how (read_result cell offered r width (Some v))) (Waiting.check (transcript r) how d)
  | None -> T.Stop

let tag (#l #s:Type0) (#h:H.handle) (#alg:C.aead_alg) (cell:N.cell l) (offered:nat) (r:reader)
  (width:nat -> nat) (p:G.parser) (how:Rd.decision) (_:unit) : T.turn h alg (bounded_successor r (CheckTag #s how)) =
  tag_turn cell offered r width how (tag_decision r p how)

let bounded (#l #s:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (remaining:nat) (u:N.world l) (cell:N.cell l) (offered:nat) (cap:nat{cap <= u.output_left})
  (r:reader) (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:S.operation alg (option Rd.opened))
  (resume:result -> I.boundary l -> s) (outside:s -> T.turn h alg (cursor s))
  (pc:cursor s) : t:T.turn h alg (bounded_successor r pc){local_choice #s #l #(fun pc -> T.turn h alg (bounded_successor r pc))
    b client blank u cell offered cap r checks width (move #s #h #alg r)
    (drain #s #h #alg r p)
    (opened #s #h #alg r op) (record #l #s #h #alg cell offered r width p op) (tag #l #s #h #alg cell offered r width p)
    (schedule client server blank b k a remaining r resume) pc t} =
  dispatch #s #l #(fun pc -> T.turn h alg (bounded_successor r pc)) b client blank u cell offered cap r width checks (move #s #h #alg r)
    (drain #s #h #alg r p)
    (opened #s #h #alg r op)
    (record #l #s #h #alg cell offered r width p op)
    (tag #l #s #h #alg cell offered r width p)
    (schedule client server blank b k a remaining r resume)
    (fun st -> Map.map_turn (external_at r st) (outside st)) (fun _ -> T.Stop) pc

let step (#l #s:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (resume:result -> I.boundary l -> s) (f:Frame.frame l client) (r:reader) (pc:cursor s{not (Resume? pc)}) :
  T.turn h alg (Frame.machine l s client) =
  Map.map_turn #(bounded_successor r pc) #(Frame.machine l s client) (fun v -> Frame.advance f r pc v)
    (bounded client server blank b k a f.remaining f.world f.cell f.offered f.cap r width p checks (op r.pre.seq)
      resume (fun _ -> T.Stop) pc)

let enter (#l #s:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (resume:result -> I.boundary l -> s) (r:reader) (cut:I.boundary l) : option (T.turn h alg (Frame.machine l s client)) =
  match Frame.select client server blank cut with
  | None -> None
  | Some f -> Some (step client server blank b k a width p checks op resume f r Frame.initial)

let at_cursor (#l #s:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (resume:result -> I.boundary l -> s) (pc:Atlas.KeySchedule.ActiveClientClock.cursor)
  (pre:State.projection) (physical:TLS13.Bytes.bytes) (ahead:pending) (cut:I.boundary l) :
  option (T.turn h alg (Frame.machine l s client)) =
  match prepare pc pre physical ahead with
  | None -> None
  | Some r -> enter client server blank b k a width p checks op resume r cut

let choose (#l #s:Type0) (#h:H.handle) (#alg:C.aead_alg)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (width:nat -> nat) (p:G.parser) (checks:Local.checks) (op:nat -> S.operation alg (option Rd.opened))
  (resume:result -> I.boundary l -> s) (outside:s -> T.turn h alg (Frame.machine l s client))
  (pc:Frame.machine l s client) : T.turn h alg (Frame.machine l s client) =
  match pc with | Frame.Outside st -> outside st
  | Frame.Inside f r pc -> step client server blank b k a width p checks op resume f r pc

