module Atlas.KeySchedule.ActivePairWriterBetween

open FStar.Real
module M = Atlas.KeySchedule.ActivePairFlightMachine
module T = Atlas.KeySchedule.ActiveTargetInteraction
module N = Atlas.KeySchedule.ActiveHandshake
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave
module Mac = Atlas.KeySchedule.ActiveFinished
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution

let sample (#l #db:Type0) (#h:H.handle) (#alg:C.aead_alg) (#client:N.sid) (d:D.dist (J.boundary l))
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (go:M.state l client -> R.program h)
  (handler:R.handler h db) (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (R.run (T.advance hash key iv (M.sample d) go) handler store tag seen ==
    D.expect d (fun z -> R.run (go (M.Boundary z)) handler store tag seen)) =
  let draws = D.map (M.Boundary #l #client) d in
  assert (T.advance hash key iv (M.sample d) go == Wait.bind_draw (D.map (M.Boundary #l #client) d) go)
    by (FStar.Tactics.trefl ());
  Wait.sampled draws go handler store tag seen;
  D.expect_map_as d (M.Boundary #l #client) (fun v -> R.run (go v) handler store tag seen)
    (fun z -> R.run (go (M.Boundary z)) handler store tag seen)

module SF = Atlas.KeySchedule.ActiveServerFinishedWrite

let draw (#l #db:Type0) (#h:H.handle) (#alg:C.aead_alg) (#client:N.sid)
  (ds:D.dist (D.dist (J.boundary l))) (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (go:M.state l client -> R.program h) (step:R.handler h db) (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (R.run (T.advance hash key iv (T.Draw ds) (fun d -> Wait.bind_draw (D.map (M.Boundary #l #client) d) go))
      step store tag seen == D.expect ds (fun d -> D.expect d (fun z -> R.run (go (M.Boundary z)) step store tag seen))) =
  let next d = Wait.bind_draw (D.map (M.Boundary #l #client) d) go in
  let one d : Lemma (R.run (next d) step store tag seen == D.expect d (fun z -> R.run (go (M.Boundary z)) step store tag seen)) =
    sample d hash key iv go step store tag seen;
    assert (T.advance hash key iv (M.sample d) go == Wait.bind_draw (D.map (M.Boundary #l #client) d) go) by (FStar.Tactics.trefl ()) in
  FStar.Classical.forall_intro one;
  Wait.sampled ds next step store tag seen;
  D.expect_ext ds (fun d -> R.run (next d) step store tag seen) (fun d -> D.expect d (fun z -> R.run (go (M.Boundary z)) step store tag seen));
  assert (T.advance hash key iv (T.Draw ds) next == Wait.bind_draw ds next) by (FStar.Tactics.trefl ())

module W = Atlas.KeySchedule.ActiveTrafficWriter
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module Steps = Atlas.KeySchedule.ActiveTargetSteps
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module Write = Atlas.KeySchedule.ActivePairControllerWrite
module Flight = Atlas.KeySchedule.ActivePairEncryptedFlight
module Map = Atlas.KeySchedule.ActivePairControllerRounds

let seal (#l #db:Type0) (#h:H.handle) (#alg:C.aead_alg) (#client:N.sid)
  (fmt:Flight.format alg) (prior:B.bytes) (ticks:pos) (cap:nat) (next:Flight.result -> D.dist (J.boundary l))
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (go:M.state l client -> R.program h)
  (step:R.handler h db) (store:db) (tag:Mac.word -> Mac.word) (seen:list Mac.word) :
  Lemma (R.run (T.advance hash key iv (Map.map_turn next (Write.seal #h fmt prior ticks cap))
    (fun d -> Wait.bind_draw (D.map (M.Boundary #l #client) d) go)) step store tag seen ==
    D.expect (next (Flight.write fmt prior ticks cap key iv)) (fun z -> R.run (go (M.Boundary z)) step store tag seen)) =
  let d = next (Flight.write fmt prior ticks cap key iv) in
  assert (T.advance hash key iv (Map.map_turn next (Write.seal #h fmt prior ticks cap))
    (fun d -> Wait.bind_draw (D.map (M.Boundary #l #client) d) go) == Wait.bind_draw (D.map (M.Boundary #l #client) d) go) by
    (FStar.Tactics.norm [delta_only [`%Write.seal;`%Map.map_turn;`%T.advance;`%Flight.write]; iota; zeta]; FStar.Tactics.smt ());
  Wait.sampled (D.map (M.Boundary #l #client) d) go step store tag seen;
  D.expect_map_as d (M.Boundary #l #client) (fun pc -> R.run (go pc) step store tag seen)
    (fun z -> R.run (go (M.Boundary z)) step store tag seen)

let send (#l #db:Type0) (#h:H.handle) (#client:N.sid)
  (st:CS.connection_state{SF.enabled st}) (point:N.point) (ticks:pos) (available cap:nat)
  (fmt:W.format (SF.writer st).alg{W.correct (SF.writer st).alg (SF.writer st).seq fmt})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (key:C.aead_key (SF.writer st).alg{key == Tr.native (SF.writer st).alg
    (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret Tr.RecordKey})
  (iv:C.aead_nonce{iv == Tr.native (SF.writer st).alg
    (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret Tr.RecordIV})
  (tag:Mac.word -> Mac.word) (digest:Mac.word)
  (next:Mac.word -> B.bytes -> D.dist (J.boundary l)) (go:M.state l client -> R.program h)
  (handler:R.handler h db) (store:db) (seen:list Mac.word) :
  Lemma (let raw = st.cs_model.model_handshake.hs_transcript in
    B.length raw <= Atlas.KeySchedule.ActiveTranscriptBounds.limit /\
    (let traffic = (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
     tag == mac (Tr.native (SF.writer st).alg traffic Tr.Finished) /\ digest == hash raw ==>
     (let seen' = digest::seen in
     let _,q = SF.issue point st ticks available cap in
     R.run (T.advance hash key iv (T.Send raw fmt cap next)
       (fun d -> Wait.bind_draw (D.map (M.Boundary #l #client) d) go)) handler store tag seen ==
     D.expect (next (SF.tag st) q.emitted) (fun z -> R.run (go (M.Boundary z)) handler store tag seen')))) =
  let traffic = (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let raw = st.cs_model.model_handshake.hs_transcript in
  Steps.send st hash mac fmt point ticks available cap next
    (fun d -> Wait.bind_draw (D.map (M.Boundary #l #client) d) go) handler store seen;
  let _,q = SF.issue point st ticks available cap in
  let d = next (SF.tag st) q.emitted in
  assert (T.advance hash key iv (M.sample d) go == Wait.bind_draw (D.map (M.Boundary #l #client) d) go)
    by (FStar.Tactics.trefl ());
  sample d hash key iv go handler store tag (digest::seen)
