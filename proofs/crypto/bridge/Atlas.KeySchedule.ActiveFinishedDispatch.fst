module Atlas.KeySchedule.ActiveFinishedDispatch

module Online = Atlas.KeySchedule.ActiveFinishedOnline
module MAC = Atlas.KeySchedule.ActiveFinished
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Cut = Atlas.KeySchedule.ActiveFinishedCut
module Ledger = Atlas.KeySchedule.ActiveFinishedLedger
module Failure = Atlas.KeySchedule.ActiveAuthFailure
module Report = Atlas.KeySchedule.ActiveFirstReport
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module Client = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module CM = TLS13.Impl.ConnectionState.Model
module HL = TLS13.Impl.Handle.Local
module K = TLS13.Keys
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module L = FStar.List.Tot
module O = SSProve.Oracle
module D = SSProve.Distribution
module Q = SSProve.QueryBound

let verify (h:Hash.hash) (transcript:Hash.input) (tag:MAC.word) (next:bool -> Online.attacker)
  : Online.attacker = O.Call (Online.Verify (h transcript) tag) next

let produce (h:Hash.hash) (transcript:Hash.input) (next:MAC.word -> Online.attacker)
  : Online.attacker = O.Call (Online.Produce (h transcript)) next

let verify_cost (h:Hash.hash) (t:Hash.input) (tag:MAC.word) (q:nat)
  (next:bool -> Online.attacker{forall b. Q.bounded (next b) q})
  : Lemma (Q.bounded (verify h t tag next) (q+1)) = ()

let produce_cost (h:Hash.hash) (t:Hash.input) (q:nat)
  (next:MAC.word -> Online.attacker{forall v. Q.bounded (next v) q})
  : Lemma (Q.bounded (produce h t next) (q+1)) = ()

// The reduction's issued-list is per MAC key, not per endpoint. The key
// filter is a proof projection, never an input to the query program.
let record (key:C.secret) (e:Ledger.entry) (seen:list MAC.word) : GTot (list MAC.word) =
  if e.key = key then C.sha256 e.transcript::seen else seen

let rec replay (key:C.secret) (entries:list Ledger.entry) (seen:list MAC.word) : GTot (list MAC.word) =
  match entries with | [] -> seen | e::tl -> replay key tl (record key e seen)

let issued key entries = replay key entries []

let rec extend (key:C.secret) (xs ys:list Ledger.entry) (seen:list MAC.word)
  : Lemma (replay key (L.append xs ys) seen == replay key ys (replay key xs seen)) (decreases xs) =
  match xs with | [] -> () | e::tl -> extend key tl ys (record key e seen)

let rec absent (key:C.secret) (entries:list Ledger.entry) (msg:B.bytes) (seen:list MAC.word)
  : Lemma ((Cut.fresh entries key msg /\ not (L.mem (C.sha256 msg) seen)) <==>
    not (L.mem (C.sha256 msg) (replay key entries seen))) (decreases entries) =
  match entries with | [] -> () | e::tl -> absent key tl msg (record key e seen)

let production (h:Hash.hash{Hash.realizes h}) (mac:MAC.mac{MAC.realizes mac}) (e:Ledger.entry)
  (next:MAC.word -> Online.attacker) (prior:list Ledger.entry)
  : Lemma (requires B.length e.transcript <= Atlas.KeySchedule.ActiveTranscriptBounds.limit)
    (ensures Online.run (produce h e.transcript next) (mac e.key) (issued e.key prior) ==
      Online.run (next e.tag) (mac e.key) (issued e.key (L.append prior [e]))) =
  extend e.key prior [e] []

let response (st:CS.connection_state) (tag:MAC.word) (accepted:bool) =
  if accepted then CT.StepOk, CM.verified_server_finished_state st tag
  else CT.ConnectionFailed, CM.local_fail_state st CM.tls_bad_finished_error

module SW = Atlas.KeySchedule.ActiveServerFinishedWrite
module Packet = Atlas.KeySchedule.ActiveFlightPacket
module E = Atlas.KeySchedule.Encoding

type formatter = MAC.word -> B.bytes

let formatter_for (w:Packet.writer)
  : GTot (f:formatter{forall v. f v == Packet.encode w (TLS13.Messages.Finished v)}) =
  let table = Atlas.KeySchedule.Finite.tabulate 32 (fun xs ->
    let v = E.to_bytes xs in
    if B.length v = 32 then Packet.encode w (TLS13.Messages.Finished v) else B.empty) B.empty in
  let f (v:MAC.word) = table (E.from_bytes v) in
  let law (v:MAC.word) : Lemma (f v == Packet.encode w (TLS13.Messages.Finished v)) = E.bytes_inverse v in
  FStar.Classical.forall_intro law;
  f

let write_query (h:Hash.hash) (transcript:Hash.input) (format:formatter) (cap:nat)
  (next:MAC.word -> B.bytes -> Online.attacker) : Online.attacker =
  produce h transcript (fun v -> let raw = format v in next v (B.take (min cap (B.length raw)) raw))

let write_cost (h:Hash.hash) (t:Hash.input) (fmt:formatter) (cap q:nat)
  (next:MAC.word -> B.bytes -> Online.attacker{forall v prefix. Q.bounded (next v prefix) q})
  : Lemma (Q.bounded (write_query h t fmt cap next) (q+1)) =
  produce_cost h t q (fun v -> let raw = fmt v in next v (B.take (min cap (B.length raw)) raw))

let server_tick (h:Hash.hash{Hash.realizes h}) (mac:MAC.mac{MAC.realizes mac})
  (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (st:CS.connection_state{SW.enabled st /\ st.cs_model.model_config == src.cfg})
  (fuel:pos) (available cap:nat) (next:MAC.word -> Online.attacker) (prior:list Ledger.entry)
  : Lemma (let e = SW.entry src.cred.verification_point st in let s = SW.step st cap in
    TLS13.Impl.Server.HandshakeTrace.valid src.cred.identity src.cred.scalar s /\
    B.length e.transcript <= Atlas.KeySchedule.ActiveTranscriptBounds.limit /\
    Online.run (produce h e.transcript next) (mac e.key) (issued e.key prior) ==
      Online.run (next (SW.tag st)) (mac e.key)
        (issued e.key (L.append prior (Ledger.quantum src.cred src.signer s)))) =
  SW.action src st fuel available cap;
  TLS13.ConnectionState.Lemmas.lemma_finished_producer_checkpoint st;
  Atlas.KeySchedule.ActiveTranscriptBounds.checkpoint st.cs_model.model_handshake TLS13.Spec.StateMachine.KeyIdentifiers.TH_before_SF;
  production h mac (SW.entry src.cred.verification_point st) next prior

let server_write_query (h:Hash.hash{Hash.realizes h}) (mac:MAC.mac{MAC.realizes mac})
  (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (st:CS.connection_state{SW.enabled st /\ st.cs_model.model_config == src.cfg})
  (fuel:pos) (available cap:nat) (next:MAC.word -> B.bytes -> Online.attacker) (prior:list Ledger.entry)
  : Lemma (let e = SW.entry src.cred.verification_point st in let s = SW.step st cap in
    TLS13.Impl.Server.HandshakeTrace.valid src.cred.identity src.cred.scalar s /\
    B.length e.transcript <= Atlas.KeySchedule.ActiveTranscriptBounds.limit /\
    Online.run (write_query h e.transcript (formatter_for (SW.writer st)) cap next) (mac e.key) (issued e.key prior) ==
      Online.run (next e.tag (snd (SW.issue src.cred.verification_point st fuel available cap)).emitted) (mac e.key)
        (issued e.key (L.append prior (Ledger.quantum src.cred src.signer s)))) =
  let fmt = formatter_for (SW.writer st) in
  server_tick h mac src st fuel available cap (fun v -> let raw = fmt v in next v (B.take (min cap (B.length raw)) raw)) prior

module SH = TLS13.Impl.Server.HandshakeTrace

let native_write_query (h:Hash.hash{Hash.realizes h}) (mac:MAC.mac{MAC.realizes mac})
  (src:Atlas.KeySchedule.ActiveAuthBranches.source)
  (s:SH.step{SH.valid src.cred.identity src.cred.scalar s /\ SW.enabled s.before /\
    s.before.cs_model.model_config == src.cfg /\ Atlas.KeySchedule.ServerFlightReplay.at_phase 4 s.before /\
    not (TLS13.Impl.Server.Driver.BufferedLocal.certificate_guard_failed s.before)})
  (fuel:pos) (cap:nat) (next:MAC.word -> B.bytes -> Online.attacker) (prior:list Ledger.entry)
  : Lemma (requires (match s.action with | SH.Local _ [l] -> FStar.SizeT.v l.written == min cap (FStar.SizeT.v l.response.network_out_len)
    | _ -> True))
    (ensures (let e = SW.entry src.cred.verification_point s.before in
      B.length e.transcript <= Atlas.KeySchedule.ActiveTranscriptBounds.limit /\
      Online.run (write_query h e.transcript (formatter_for (SW.writer s.before)) cap next) (mac e.key) (issued e.key prior) ==
        Online.run (next e.tag (SH.step_sent B.empty s.action)) (mac e.key)
          (issued e.key (L.append prior (Ledger.quantum src.cred src.signer s))))) =
  SW.actual src s fuel 0 cap;
  server_write_query h mac src s.before fuel 0 cap next prior;
  let st = s.before in let e = SW.entry src.cred.verification_point st in
  let q = snd (SW.issue src.cred.verification_point st fuel 0 cap) in
  assert (Ledger.quantum src.cred src.signer s == [e]);
  SW.action src st fuel 0 cap;
  assert (Ledger.quantum src.cred src.signer (SW.step st cap) == [e]);
  match s.action with | SH.Local _ [l] ->
    let prefix = Common.ProtocolImplementation.output_prefix l.network l.written in
    FStar.Seq.append_empty_l prefix;
    assert (SH.step_sent B.empty s.action == prefix);
    assert (q.emitted == prefix)
  | _ -> false_elim ()

let client_tick (h:Hash.hash{Hash.realizes h}) (mac:MAC.mac{MAC.realizes mac})
  (st:CS.connection_state) (network:nat{Client.local_action_enabled st network 0 CT.LocalVerifyFinished})
  (next:bool -> Online.attacker) (prior:list Ledger.entry)
  : Lemma (B.length st.cs_model.model_handshake.hs_transcript <= Atlas.KeySchedule.ActiveTranscriptBounds.limit /\
    (let hs = st.cs_model.model_handshake in let msg = hs.hs_transcript in
      let tag = Some?.v hs.hs_server_finished in
      let key = K.finished_key (Some?.v hs.hs_keys.ks_server_handshake_traffic).traffic_secret in
      let ok = fst (HL.server_finished_result st) = CT.StepOk in
      HL.server_finished_result st == response st tag ok /\
      Online.run (verify h msg tag next) (mac key) (issued key prior) ==
        (if ok && not (L.mem (h msg) (issued key prior)) then D.Return true
         else Online.run (next ok) (mac key) (issued key prior)))) =
  let hs = st.cs_model.model_handshake in let tag = Some?.v hs.hs_server_finished in
  let material = Some?.v hs.hs_keys.ks_server_handshake_traffic in
  let expected = K.finished_verify_data material.traffic_secret (h hs.hs_transcript) in
  if FStar.Seq.equal tag expected then FStar.Seq.lemma_eq_elim tag expected

let fresh_wins (h:Hash.hash{Hash.realizes h}) (mac:MAC.mac{MAC.realizes mac})
  (msg:Hash.input) (tag:MAC.word) (key:C.secret) (prior:list Ledger.entry) (next:bool -> Online.attacker)
  : Lemma (requires Cut.fresh prior key msg /\ tag == C.hmac_sha256 key (C.sha256 msg))
    (ensures Online.run (verify h msg tag next) (mac key) (issued key prior) == D.Return true) =
  absent key prior msg []

let reported (h:Hash.hash{Hash.realizes h}) (mac:MAC.mac{MAC.realizes mac})
  (r:Atlas.KeySchedule.ActiveCut.cut CS.connection_state) (msg:B.bytes) (tag:MAC.word)
  : Lemma (requires Report.justified r (Report.Finished msg tag))
    (ensures B.length msg <= Atlas.KeySchedule.ActiveTranscriptBounds.limit /\
      (exists xs key. Cut.exact r.prior xs /\ Cut.fresh xs key msg /\
        (forall next. Online.run (verify h msg tag next) (mac key) (issued key xs) == D.Return true))) =
  eliminate exists cred xs t cv key. r.intended == Some (cred.N.verification_point <: N.point) /\
    Cut.exact r.prior xs /\ Failure.evidence r xs cred t cv (Failure.FreshFinished key msg tag) with (
    eliminate exists i m. Failure.model_at r t cv i m /\
      Failure.explains r xs cred.verification_point m t (Failure.FreshFinished key msg tag) with (
      Atlas.KeySchedule.ActiveTranscriptBounds.checkpoint m.model_handshake TLS13.Spec.StateMachine.KeyIdentifiers.TH_before_SF;
      FStar.Classical.forall_intro (fresh_wins h mac msg tag key xs);
      introduce exists es k. Cut.exact r.prior es /\ Cut.fresh es k msg /\
        (forall next. Online.run (verify h msg tag next) (mac k) (issued k es) == D.Return true) with xs key and ()))
