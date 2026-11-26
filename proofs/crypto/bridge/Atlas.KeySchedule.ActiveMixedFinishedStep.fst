module Atlas.KeySchedule.ActiveMixedFinishedStep

module R = Atlas.KeySchedule.ActiveFinishedRouter
module I = Atlas.KeySchedule.ActiveFinishedInstall
module T = Atlas.KeySchedule.ActiveTrafficFinished
module M = Atlas.KeySchedule.ActiveFinished
module Online = Atlas.KeySchedule.ActiveFinishedOnline
module W = Atlas.KeySchedule.ActiveTrafficWriter
module D = Atlas.KeySchedule.ActiveFinishedDispatch
module SW = Atlas.KeySchedule.ActiveServerFinishedWrite
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module CT = TLS13.Impl.Client.Types
module HL = TLS13.Impl.Handle.Local
module O = SSProve.Oracle
module L = FStar.List.Tot
open FStar.Real

let write (#target:I.handle) (#a:C.aead_alg) (hash:Hash.hash) (t:Hash.input)
  (fmt:W.format a) (cap:nat) (next:M.word -> B.bytes -> R.program target)
  (k:C.aead_key a) (iv:C.aead_nonce) : R.program target =
  O.Call (R.Finished (Online.Produce (hash t))) (fun v ->
    let raw = fmt k iv v in next v (B.take (min cap (B.length raw)) raw))

let check (#target:I.handle) (hash:Hash.hash) (t:Hash.input) (v:M.word)
  (next:bool -> R.program target) : R.program target =
  O.Call (R.Finished (Online.Verify (hash t) v)) next

let write_cost (#target:I.handle) (#a:C.aead_alg) (hash:Hash.hash) (t:Hash.input)
  (fmt:W.format a) (cap q:nat) (next:M.word -> B.bytes -> R.program target)
  (k:C.aead_key a) (iv:C.aead_nonce)
  : Lemma (requires forall v bs. R.cost (next v bs) q)
    (ensures R.cost (write hash t fmt cap next k iv) (q+1)) = ()

let check_cost (#target:I.handle) (hash:Hash.hash) (t:Hash.input) (v:M.word)
  (q:nat) (next:bool -> R.program target) : Lemma (requires forall ok. R.cost (next ok) q)
    (ensures R.cost (check hash t v next) (q+1)) = ()

// Use the causally accumulated Produce queries, not a key-filtered replay
// of the native ledger. The continuation may still call the output store.
let server (#target:I.handle) (#s:Type0) (handler:R.handler target s) (store:s)
  (st:CS.connection_state{SW.enabled st}) (hash:Hash.hash{Hash.realizes hash}) (mac:M.mac{M.realizes mac})
  (fmt:W.format (SW.writer st).alg{W.correct (SW.writer st).alg (SW.writer st).seq fmt})
  (x:T.expand (SW.writer st).alg{forall sht l. x sht l == T.native (SW.writer st).alg sht l})
  (cap:nat) (next:M.word -> B.bytes -> R.program target) (seen:list M.word)
  : Lemma (let hs = st.cs_model.model_handshake in let t = hs.hs_transcript in
    B.length t <= Bounds.limit /\
    (let sht = (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
     let k,iv,f = x sht T.RecordKey,x sht T.RecordIV,x sht T.Finished in
     R.run (write hash t fmt cap next k iv) handler store (mac f) seen ==
       R.run (next (SW.tag st) (B.take (min cap 58) (SW.wire st))) handler store (mac f) (hash t::seen))) =
  SW.handshake_writer st;
  let w = SW.writer st in let hs = st.cs_model.model_handshake in
  let sht = (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  assert (W.writer w.alg w.seq (x sht T.RecordKey) (x sht T.RecordIV) == w);
  assert (fmt (x sht T.RecordKey) (x sht T.RecordIV) (SW.tag st) == SW.wire st)

let client (#target:I.handle) (#s:Type0) (handler:R.handler target s) (store:s)
  (st:CS.connection_state) (network:nat{TLS13.Impl.Client.local_action_enabled st network 0 CT.LocalVerifyFinished})
  (hash:Hash.hash{Hash.realizes hash}) (mac:M.mac{M.realizes mac})
  (next:bool -> R.program target) (seen:list M.word)
  : Lemma (let hs = st.cs_model.model_handshake in let t = hs.hs_transcript in
    B.length t <= Bounds.limit /\
    (let sht = (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
     let tag = Some?.v hs.hs_server_finished in let f = TLS13.Keys.finished_key sht in
     let code,after = HL.server_finished_result st in let ok = code = CT.StepOk in
     (code,after) == D.response st tag ok /\
     R.run (check hash t tag next) handler store (mac f) seen ==
       (if ok && not (L.mem (hash t) seen) then 1.0R else R.run (next ok) handler store (mac f) seen))) =
  let hs = st.cs_model.model_handshake in let tag = Some?.v hs.hs_server_finished in
  let sht = (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let expected = TLS13.Keys.finished_verify_data sht (hash hs.hs_transcript) in
  if FStar.Seq.equal tag expected then FStar.Seq.lemma_eq_elim tag expected
