module Atlas.KeySchedule.ActiveTargetSteps

open FStar.Real
module TI = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module I = Atlas.KeySchedule.ActiveFinishedInstall
module H = Atlas.KeySchedule.ActiveCollisionReport
module MAC = Atlas.KeySchedule.ActiveFinished
module S = Atlas.KeySchedule.ActiveSiblingRecords
module T = Atlas.KeySchedule.ActiveTrafficFinished
module W = Atlas.KeySchedule.ActiveWaitingFinished
module A = Atlas.KeySchedule.ActiveReceiveCheck
module D = Atlas.KeySchedule.ActiveReceiveDrive
module Rx = Atlas.KeySchedule.ActiveReceiveRouter
module Mixed = Atlas.KeySchedule.ActiveMixedFinishedStep
module Wr = Atlas.KeySchedule.ActiveTrafficWriter
module SW = Atlas.KeySchedule.ActiveServerFinishedWrite
module N = Atlas.KeySchedule.ActiveHandshake
module G = Atlas.KeySchedule.ActiveFragment
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module CI = Atlas.KeySchedule.ClientInput
module E = Atlas.KeySchedule.Encoding
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module L = FStar.List.Tot
module CT = TLS13.Impl.Client.Types
module DR = TLS13.Impl.Client.DrainReplay

let send (#h:I.handle) (#s #store:Type0) (st:CS.connection_state{SW.enabled st})
  (hash:H.hash{H.realizes hash}) (mac:MAC.mac{MAC.realizes mac})
  (fmt:Wr.format (SW.writer st).alg{Wr.correct (SW.writer st).alg (SW.writer st).seq fmt})
  (point:N.point) (fuel:pos) (available cap:nat) (next:MAC.word -> B.bytes -> s) (go:s -> R.program h)
  (handler:R.handler h store) (db:store) (seen:list MAC.word)
  : Lemma (let t = st.cs_model.model_handshake.hs_transcript in B.length t <= Atlas.KeySchedule.ActiveTranscriptBounds.limit /\
    (let sht = (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
     let key = T.native (SW.writer st).alg sht in
     let _,q = SW.issue point st fuel available cap in
     R.run (TI.advance hash (key T.RecordKey) (key T.RecordIV) (TI.Send t fmt cap next) go)
       handler db (mac (key T.Finished)) seen ==
       R.run (go (next (SW.tag st) q.emitted)) handler db (mac (key T.Finished)) (hash t::seen))) =
  let x = T.concrete (SW.writer st).alg in
  Mixed.server handler db st hash mac fmt x cap (fun tag wire -> go (next tag wire)) seen;
  let hs = st.cs_model.model_handshake in let sht = (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let k,iv = x sht T.RecordKey,x sht T.RecordIV in let t = hs.hs_transcript in
  assert (TI.advance hash k iv (TI.Send t fmt cap next) go ==
    Mixed.write hash t fmt cap (fun tag wire -> go (next tag wire)) k iv) by (FStar.Tactics.trefl ());
  let _,q = SW.issue point st fuel available cap in
  assert (q.emitted == B.take (min cap 58) (SW.wire st))

let read (#h:I.handle) (#s #store:Type0) (before:CS.connection_state{before.cs_model.model_control == W.waiting /\
    Reach.connection_state_consistent before /\ before.cs_model.model_config.config_role == CS.ClientEndpoint /\
    before.cs_model.model_record.record_read.epoch == TLS13.Record.Spec.Handshake})
  (after:CS.connection_state) (hash:H.hash{H.realizes hash}) (mac:MAC.mac{MAC.realizes mac})
  (p:G.parser{G.parses 16640 p}) (limit:nat) (input:B.bytes{B.length input <= limit})
  (resp:CT.client_buffer_response) (onw nw oa app:B.bytes) (next:W.reply -> s) (go:s -> R.program h)
  (handler:R.handler h store) (db:store) (seen:list MAC.word)
  : Lemma (requires DR.network before after resp input onw nw oa app /\
      B.length before.cs_model.model_handshake.hs_transcript <= Atlas.KeySchedule.ActiveTranscriptBounds.limit)
    (ensures (let t = before.cs_model.model_handshake.hs_transcript in let m = CI.structural before in
      let rd = before.cs_model.model_record.record_read in let b = G.project before.cs_model in
      let hs = before.cs_model.model_handshake in Some? hs.hs_keys.ks_server_handshake_traffic /\
      (let sht = (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in let key = T.native rd.alg sht in
       let k,iv,fin = key T.RecordKey,key T.RecordIV,key T.Finished in
       let op = S.open_record rd.alg rd.seq limit in let wire = E.from_bytes input in
       let d = W.open_input p m rd.seq (B.length t) b (op k iv) wire in
       let reply = A.eval d (D.test hash mac before) in let r,_,tag = reply in
       r == (resp.response.status,FStar.SizeT.v resp.consumed_len) /\
       (Some? tag <==> after.cs_model.model_control == W.accepted) /\
       R.run (TI.advance hash k iv (TI.Receive t m rd.seq b p op wire next) go) handler db (mac fin) seen ==
         (if Some? tag && not (L.mem (hash t) seen) then 1.0R else
          R.run (go (next reply)) handler db (mac fin) seen)))) =
  S.client_reader before;
  let hs = before.cs_model.model_handshake in let t = hs.hs_transcript in let rd = before.cs_model.model_record.record_read in
  let op = S.open_record rd.alg rd.seq limit in let key = T.native rd.alg (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let k,iv,fin = key T.RecordKey,key T.RecordIV,key T.Finished in
  W.network hash mac p before after limit (op k iv) resp input onw nw oa app;
  let wire = E.from_bytes input in let m = CI.structural before in let b = G.project before.cs_model in
  let how = Atlas.KeySchedule.ActiveClientRecord.choose (op k iv) (CI.structurally_ready m rd.seq (B.length t)) m rd.seq b wire in
  let d = W.open_input p m rd.seq (B.length t) b (op k iv) wire in
  let check = A.verified mac fin (hash t) in
  assert (check == D.test hash mac before);
  assert (TI.advance hash k iv (TI.Receive t m rd.seq b p op wire next) go ==
    Rx.issue hash t (W.open_input p m rd.seq (B.length t) b (op k iv) wire) (fun r -> go (next r)))
    by (FStar.Tactics.trefl ());
  W.checked p m rd.seq (B.length t) b how check;
  let _,_,tag = A.eval d check in
  (match tag with | Some v -> W.query p m rd.seq (B.length t) b how check v | None -> ());
  Rx.score hash t d (fun r -> go (next r)) handler db mac fin seen;
  match d with | A.Done _ | A.Check _ _ -> ()
