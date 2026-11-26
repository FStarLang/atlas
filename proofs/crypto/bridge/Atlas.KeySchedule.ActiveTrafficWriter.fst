module Atlas.KeySchedule.ActiveTrafficWriter

module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module R = TLS13.Record.Spec
module M = TLS13.Messages
module E = Atlas.KeySchedule.Encoding
module Table = Atlas.KeySchedule.Finite
module Packet = Atlas.KeySchedule.ActiveFlightPacket
module T = Atlas.KeySchedule.ActiveTrafficFinished
module F = Atlas.KeySchedule.ActiveFinished
module O = Atlas.KeySchedule.ActiveFinishedOnline
module D = Atlas.KeySchedule.ActiveFinishedDispatch
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Q = SSProve.QueryBound
module SW = Atlas.KeySchedule.ActiveServerFinishedWrite
module CS = TLS13.Spec.StateMachine
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds

let writer (a:C.aead_alg) (seq:nat) (key:C.aead_key a) (iv:C.aead_nonce) : Packet.writer =
  {epoch=R.Handshake;alg=a;seq;key=Some key;static_iv=Some iv}

type format (a:C.aead_alg) = C.aead_key a -> C.aead_nonce -> D.formatter
let correct (a:C.aead_alg) (seq:nat) (fmt:format a) = forall key iv tag.
  fmt key iv tag == Packet.encode (writer a seq key iv) (M.Finished tag)

let provision (a:C.aead_alg) (seq:nat) : GTot (fmt:format a{correct a seq fmt}) =
  let table = Table.tabulate2 (C.aead_key_len a) 12 (fun k v ->
    let key = E.to_bytes k in let iv = E.to_bytes v in
    if B.length key = C.aead_key_len a && B.length iv = 12
    then D.formatter_for (writer a seq key iv) else (fun _ -> B.empty)) (fun _ -> B.empty) in
  let fmt (k:C.aead_key a) (v:C.aead_nonce) = table (E.from_bytes k) (E.from_bytes v) in
  let law k v (t:F.word) : Lemma (fmt k v t == Packet.encode (writer a seq k v) (M.Finished t)) =
    E.bytes_inverse k; E.bytes_inverse v in
  FStar.Classical.forall_intro (fun k -> FStar.Classical.forall_intro (fun v -> FStar.Classical.forall_intro (law k v)));
  fmt

type continuation (a:C.aead_alg) = C.aead_key a -> C.aead_nonce -> F.word -> B.bytes -> O.attacker
let run (#a:C.aead_alg) (fmt:format a) (h:Hash.hash) (t:Hash.input) (cap:nat) (next:continuation a) : T.context a =
  fun k iv -> D.write_query h t (fmt k iv) cap (next k iv)

let bounded (#a:C.aead_alg) (fmt:format a) (h:Hash.hash) (t:Hash.input) (cap q:nat)
  (next:continuation a{forall k iv tag bs. Q.bounded (next k iv tag bs) q})
  : Lemma (forall k iv. Q.bounded (run fmt h t cap next k iv) (q+1)) =
  FStar.Classical.forall_intro (fun k -> FStar.Classical.forall_intro (fun iv -> D.write_cost h t (fmt k iv) cap q (next k iv)))

let matches (st:CS.connection_state{SW.enabled st})
  (h:Hash.hash{Hash.realizes h}) (mac:F.mac{F.realizes mac})
  (x:T.expand (SW.writer st).alg{forall s l. x s l == T.native (SW.writer st).alg s l})
  (fmt:format (SW.writer st).alg{correct (SW.writer st).alg (SW.writer st).seq fmt})
  (cap:nat) (next:continuation (SW.writer st).alg) (prior:list Atlas.KeySchedule.ActiveFinishedLedger.entry)
  : Lemma (let hs = st.cs_model.model_handshake in let t = hs.hs_transcript in
    B.length t <= Bounds.limit /\
    (let s = (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
     let k,iv,f = x s T.RecordKey,x s T.RecordIV,x s T.Finished in
     O.run (run fmt h t cap next k iv) (mac f) (D.issued f prior) ==
       O.run (next k iv (SW.tag st) (B.take (min cap 58) (SW.wire st))) (mac f) (h t::D.issued f prior))) =
  SW.handshake_writer st;
  let w = SW.writer st in let hs = st.cs_model.model_handshake in
  let s = (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
  let k,iv = x s T.RecordKey,x s T.RecordIV in
  assert (writer w.alg w.seq k iv == w);
  assert (fmt k iv (SW.tag st) == SW.wire st)

let check (#a:C.aead_alg) (h:Hash.hash) (t:Hash.input) (tag:F.word)
  (next:C.aead_key a -> C.aead_nonce -> bool -> O.attacker) : T.context a =
  fun k iv -> D.verify h t tag (next k iv)

let check_bound (#a:C.aead_alg) (h:Hash.hash) (t:Hash.input) (tag:F.word) (q:nat)
  (next:C.aead_key a -> C.aead_nonce -> bool -> O.attacker{forall key iv ok. Q.bounded (next key iv ok) q})
  : Lemma (forall key iv. Q.bounded (check h t tag next key iv) (q+1)) =
  FStar.Classical.forall_intro (fun key -> FStar.Classical.forall_intro (fun iv -> D.verify_cost h t tag q (next key iv)))

let check_matches (st:CS.connection_state) (network:nat{TLS13.Impl.Client.local_action_enabled st network 0
    TLS13.Impl.Client.Types.LocalVerifyFinished}) (a:C.aead_alg)
  (h:Hash.hash{Hash.realizes h}) (mac:F.mac{F.realizes mac})
  (x:T.expand a{forall s l. x s l == T.native a s l})
  (next:C.aead_key a -> C.aead_nonce -> bool -> O.attacker) (prior:list Atlas.KeySchedule.ActiveFinishedLedger.entry)
  : Lemma (let hs = st.cs_model.model_handshake in let t = hs.hs_transcript in
    B.length t <= Bounds.limit /\
    (let s = (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
     let k,iv,f = x s T.RecordKey,x s T.RecordIV,x s T.Finished in let tag = Some?.v hs.hs_server_finished in
     let code,after = TLS13.Impl.Handle.Local.server_finished_result st in let ok = code = TLS13.Impl.Client.Types.StepOk in
     (code,after) == D.response st tag ok /\
     O.run (check h t tag next k iv) (mac f) (D.issued f prior) ==
       (if ok && not (FStar.List.Tot.mem (h t) (D.issued f prior)) then SSProve.Distribution.Return true
        else O.run (next k iv ok) (mac f) (D.issued f prior)))) =
  let s = (Some?.v st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic).traffic_secret in
  D.client_tick h mac st network (next (x s T.RecordKey) (x s T.RecordIV)) prior
