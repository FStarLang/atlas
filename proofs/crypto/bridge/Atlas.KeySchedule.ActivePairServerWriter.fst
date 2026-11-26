module Atlas.KeySchedule.ActivePairServerWriter

open Atlas.KeySchedule.ActivePairWriterState
module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Write = Atlas.KeySchedule.ActivePairControllerWrite
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module T = Atlas.KeySchedule.ActiveTargetInteraction
module H = Atlas.KeySchedule.ActiveFinishedInstall
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

let drive (#l #s:Type0) (#alg:C.aead_alg) (#h:H.handle)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy) (f:tools alg)
  (w:writer{ready w}) (u:N.world l) (cell:N.cell l) (offered:nat) (cap:nat{cap <= u.output_left}) (remaining:nat)
  (resume:progress -> I.boundary l -> s) :
  op:T.turn h alg (D.dist s){selected_turn b server blank f w u cell offered cap
    (fun next -> scheduled client server blank b k a remaining (resume next))
    (fun v -> T.Move v) (fun d -> T.Draw d)
    (fun fmt go -> Map.map_turn go (Write.seal #h fmt w.transcript w.ticks cap))
    (fun msg go -> T.Send msg f.finished cap go) op} =
  dispatch b server blank f w u cell offered cap
    (fun next -> scheduled client server blank b k a remaining (resume next))
    (fun v -> T.Move v) (fun d -> T.Draw d)
    (fun fmt go -> Map.map_turn go (Write.seal #h fmt w.transcript w.ticks cap))
    (fun msg go -> T.Send msg f.finished cap go)

let enter (#l #s:Type0) (#alg:C.aead_alg) (#h:H.handle)
  (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy) (f:tools alg)
  (w:writer) (resume:progress -> I.boundary l -> s) (cut:I.boundary l) : option (T.turn h alg (Map.cursor s)) =
  select client server blank w cut (fun w u cell offered cap remaining ->
    Map.map_turn Map.Between (drive client server blank b k a f w u cell offered cap remaining resume))

