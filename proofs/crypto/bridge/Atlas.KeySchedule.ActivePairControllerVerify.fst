module Atlas.KeySchedule.ActivePairControllerVerify

open FStar.Real
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module Mixed = Atlas.KeySchedule.ActiveMixedFinishedStep
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module CJ = Atlas.KeySchedule.ActiveClientJournal
module B = TLS13.Bytes
module CT = TLS13.Impl.Client.Types
module C = TLS13.Crypto.Spec
module L = FStar.List.Tot

#set-options "--z3rlimit 10"

let exact (#h:H.handle) (#alg:C.aead_alg) (#s:Type0)
  (x:E.local{E.synchronized x /\ TLS13.Spec.StateMachine.Reachability.connection_state_consistent x.conn /\
    (match x.pc with | E.Client (Atlas.KeySchedule.ActiveClientClock.Tick _) -> True | _ -> False)})
  (network:B.bytes{TLS13.Impl.Client.local_action_enabled x.conn (B.length network) 0 CT.LocalVerifyFinished})
  (history:TLS13.Crypto.RandomTrace.trace) (available cap:nat) (hash:Hash.hash{Hash.realizes hash})
  (mac:Mac.mac{Mac.realizes mac}) (t:Hash.input{t == x.conn.cs_model.model_handshake.hs_transcript})
  (key:C.aead_key alg) (iv:C.aead_nonce) (go:bool -> R.program h) (handler:R.handler h s) (store:s) (seen:list Mac.word) :
  Lemma (let q = E.client_finished x history network available cap in let hs = x.conn.cs_model.model_handshake in
    let tag = Some?.v hs.hs_server_finished in let fin = TLS13.Keys.finished_key (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
    let fresh = not (L.mem (hash t) seen) in let ok = q.outcome = N.Running in
    R.run (T.advance hash key iv (T.Verify t tag (fun v -> v)) go) handler store (mac fin) seen ==
      (if ok && fresh then 1.0R else R.run (go ok) handler store (mac fin) seen) /\
    (q.milestones <> [] ==> ok)) =
  let hs = x.conn.cs_model.model_handshake in let tag = Some?.v hs.hs_server_finished in
  assert (T.advance hash key iv (T.Verify t tag (fun v -> v)) go == Mixed.check hash t tag (fun v -> go v))
    by (FStar.Tactics.norm [delta_only [`%T.advance;`%Mixed.check]; iota; zeta]; FStar.Tactics.trefl ());
  Mixed.client handler store x.conn (B.length network) hash mac (fun v -> go v) seen;
  match CJ.journal x.conn with | Some (_,None) | Some (_,Some _) | None -> ()
