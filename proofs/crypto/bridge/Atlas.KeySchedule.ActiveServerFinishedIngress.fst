module Atlas.KeySchedule.ActiveServerFinishedIngress

module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module ST = TLS13.Impl.Server.Types
module CL = TLS13.ConnectionLog
module C = TLS13.Crypto.Spec
module Rec = TLS13.Record.Spec
module M = TLS13.Messages
module B = TLS13.Bytes
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module N = Atlas.KeySchedule.ActiveHandshake
module S = Atlas.KeySchedule.ServerInput
module In = Atlas.KeySchedule.ActiveServerInput
module Decode = Atlas.KeySchedule.RecordRead
module Mac = Atlas.KeySchedule.Finished
module X = Atlas.KeySchedule.Encoding
module I = Atlas.KeySchedule.ActiveInstallLaw
module IO = Atlas.KeySchedule.ActiveReadSchedule
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module More = Atlas.KeySchedule.ReadReplay
module W = TLS13.Impl.Server.Driver.BufferedWorkflow
module SZ = FStar.SizeT
module L = FStar.List.Tot

module Tr = Atlas.KeySchedule.ActiveTrafficFinished

noeq type decoder = {
  message:alg:C.aead_alg -> Tot (d:Decode.message_decoder{Decode.message_realizes In.capacity alg 0 d});
  expand:a:C.aead_alg -> Tot (f:Tr.expand a{forall s l. f s l == Tr.native a s l})
}

let decoders () : GTot decoder =
  let aes = Decode.message_concrete In.capacity C.AEAD_AES128_GCM 0 in
  let cha = Decode.message_concrete In.capacity C.AEAD_CHACHA20_POLY1305 0 in
  let ka = Tr.concrete C.AEAD_AES128_GCM in let kc = Tr.concrete C.AEAD_CHACHA20_POLY1305 in
  {message=(fun a -> match a with | C.AEAD_AES128_GCM -> aes | C.AEAD_CHACHA20_POLY1305 -> cha);
   expand=(fun a -> match a with | C.AEAD_AES128_GCM -> ka | C.AEAD_CHACHA20_POLY1305 -> kc)}

let selected (st:CS.connection_state) =
  let m = st.cs_model in let h = m.model_handshake in
  m.model_control = CS.ControlHandshaking CS.HsServerFinishedSent && m.model_config.config_role = CS.ServerEndpoint &&
  B.length h.hs_transcript <= TB.limit && S.structural st = Atlas.KeySchedule.ActivePairServerTail.meta &&
  (match h.hs_keys.ks_master_secret,h.hs_keys.ks_client_handshake_traffic with
   | Some k,Some v -> B.length k = 32 && B.length v.CS.traffic_secret = 32 | _ -> false)

let handled (d:decoder) (st:CS.connection_state) : b:bool{b <==>
    selected st /\ (exists (s:C.secret). S.reading st st.cs_model.model_record.record_read.alg 0 s)} =
  let r = st.cs_model.model_record.record_read in
  if not (selected st) then false else
  let Some t = st.cs_model.model_handshake.hs_keys.ks_client_handshake_traffic in
  let secret:C.secret = t.traffic_secret in let f = d.expand r.alg in
  let k = f secret Tr.RecordKey in let iv = f secret Tr.RecordIV in
  let ok = r.epoch = Rec.Handshake && r.seq = 0 && t.traffic_alg = r.alg && t.traffic_key = k && t.traffic_iv = iv &&
    r.key = Some k && r.static_iv = Some iv in
  if ok then (introduce exists (s:C.secret). S.reading st r.alg 0 s with secret and (); true) else false

private let finished (tables:I.tables TB.limit) (st:CS.connection_state{selected st}) (fin:C.digest32) (raw:B.bytes) :
  out:CS.connection_state{out == CM.received_client_finished_state st fin raw} =
  let m = st.cs_model in let h = m.model_handshake in let Some master = h.hs_keys.ks_master_secret in
  let v = tables CS.TrafficApplication CS.TrafficRead (CS.negotiated_aead_alg h) master h.hs_transcript in
  Mac.wire_realizes fin;
  X.bytes_inverse (TLS13.Wire.Spec.serialize_handshake (M.Finished fin));
  let h' = {h with CS.hs_client_finished=Some fin;hs_transcript=B.append h.hs_transcript (X.to_bytes (Mac.wire fin));
    hs_keys={h.hs_keys with CS.ks_client_application_traffic=Some v}} in
  let rec' = {m.model_record with CS.record_read=Rec.install_keys m.model_record.record_read Rec.Application v.traffic_alg v.traffic_key v.traffic_iv} in
  {CS.cs_model={m with CS.model_control=CS.ControlApplicationData;model_handshake=h';model_record=rec'};
   cs_wire_log={CL.raw_sent=B.append st.cs_wire_log.raw_sent B.empty;raw_received=B.append st.cs_wire_log.raw_received raw};
   cs_event_log=L.append st.cs_event_log [CS.ConnNetworkEvent {CL.message_direction=CL.Received;message_value=M.TlsHandshake (M.Finished fin)}]}

let step (tables:I.tables TB.limit) (d:decoder) (mac:Mac.builder{Mac.realizes TB.limit mac})
  (st:CS.connection_state{selected st}) (wire:B.bytes{B.length wire <= In.capacity}) :
  ST.server_status & nat & CS.connection_state =
  let m = st.cs_model in let h = m.model_handshake in let Some v = h.hs_keys.ks_client_handshake_traffic in
  let rd = d.message m.model_record.record_read.alg in let key = X.encode v.traffic_secret in
  let bytes = X.from_bytes wire in
  let status,n = S.dispatch More.record_more rd mac (S.structural st) 0 (X.from_bytes h.hs_transcript) key bytes in
  let used = min n (B.length wire) in let raw = B.take used wire in
  let after = if status = ST.DecodeError then CM.local_fail_state st CM.tls_decode_error
    else if n > B.length wire then st else match status,rd bytes key with
    | ST.StepOk,Some (_,M.TlsHandshake (M.Finished fin)) -> finished tables st fin raw
    | ST.StepOk,Some (_,M.TlsChangeCipherSpec) -> CM.received_change_cipher_spec_state st raw
    | ST.ConnectionFailed,Some (_,M.TlsAlert a) -> CM.received_alert_failure_state st a raw
    | _ -> st in
  status,used,after

let issue (tables:I.tables TB.limit) (d:decoder) (mac:Mac.builder{Mac.realizes TB.limit mac})
  (x:E.local{selected x.conn /\ (match x.pc with | E.Server (K.Read _) -> True | _ -> False)})
  (input:B.bytes) (cap:nat) (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0}) :
  q:N.quantum E.local N.Server (B.length input) cap{q.attempts == [] /\ q.draws == []} =
  let E.Server (K.Read n) = x.pc in let r = IO.receive input x.physical x.ahead In.capacity (SZ.v fuel) width in
  let pc,left,after = if r.left = 0 then K.Stop W.HandshakeExhausted,r.buffered,x.conn else
    let status,used,after = step tables d mac x.conn r.buffered in
    (if status = ST.StepOk then K.boundary (n-1) after else K.Stop W.HandshakeStepFailed),
      B.drop used r.buffered,after in
  {N.local'={E.conn=after;pc=E.Server pc;ahead=left;physical=r.physical};consumed=r.used;emitted=B.empty;
   draws=[];attempts=[];outcome=K.public_status pc;
   milestones=(if after.CS.cs_model.model_control = CS.ControlApplicationData then [N.VerifiedClientFinished] else [])}

private let exact (tables:I.tables TB.limit) (d:decoder) (mac:Mac.builder{Mac.realizes TB.limit mac})
  (alg:C.aead_alg) (traffic:C.secret) (st:CS.connection_state{selected st /\ S.reading st alg 0 traffic /\
    ST.server_end_to_end_invariant st})
  (wire:B.bytes{B.length wire <= In.capacity /\ not (TLS13.Wire.Spec.record_prefix_incomplete wire)}) :
  Lemma (step tables d mac st wire == IO.dispatch st wire) =
  Atlas.KeySchedule.ActivePairServerTailSteps.decoded alg traffic st wire TB.limit (d.message alg) mac 1 1;
  Decode.message_correspondence In.capacity alg 0 (d.message alg) wire traffic;
  let status,n,after = IO.dispatch st wire in
  let msg = d.message alg (X.from_bytes wire) (X.encode traffic) in
  assert (st.cs_model.model_record.record_read.alg == alg);
  assert (S.dispatch More.record_more (d.message alg) mac (S.structural st) 0 (X.from_bytes st.cs_model.model_handshake.hs_transcript)
    (X.encode traffic) (X.from_bytes wire) == (status,n));
  assert (msg == TLS13.Impl.Parser.DecoderWF.buffered_message st.cs_model.model_record.record_read wire);
  match status,msg with
  | ST.StepOk,Some (_,M.TlsHandshake (M.Finished _)) | ST.StepOk,Some (_,M.TlsChangeCipherSpec)
  | ST.ConnectionFailed,Some (_,M.TlsAlert _) | ST.DecodeError,_ | _ -> ()

private let ready (#o #h #b:B.bytes) (#cap #fuel:nat)
  (r:IO.reception o h b cap fuel{IO.consistent r /\ r.left > 0}) :
  Lemma (not (TLS13.Wire.Spec.record_prefix_incomplete r.buffered)) = ()

let native (tables:I.tables TB.limit) (d:decoder) (mac:Mac.builder{Mac.realizes TB.limit mac})
  (alg:C.aead_alg) (traffic:C.secret) (x:E.local{selected x.conn /\ E.reads x /\ S.reading x.conn alg 0 traffic /\
    (match x.pc with | E.Server (K.Read _) -> True | _ -> False)})
  (input:B.bytes) (cap:nat) (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0})
  (hist:TLS13.Crypto.RandomTrace.trace) (net app:B.bytes) :
  Lemma (issue tables d mac x input cap width fuel == E.read x hist input cap width fuel net app) =
  let E.Server (K.Read n) = x.pc in
  let r = IO.receive input x.physical x.ahead In.capacity (SZ.v fuel) width in
  let s,pc,left,used = IO.server_step x.conn input x.ahead fuel n net app r in
  let q = E.read x hist input cap width fuel net app in
  assert (q.local'.conn == s.after /\ q.local'.pc == E.Server pc /\ q.local'.ahead == left /\ q.consumed == used);
  if r.left > 0 then (ready r; exact tables d mac alg traffic x.conn r.buffered)
  else assert (r.left == 0 /\ s.after == x.conn /\ left == r.buffered)

module D = SSProve.Distribution

let probe (ep:E.local{match ep.pc with | E.Server (K.Tick t) -> t > 0 | _ -> False}) (n cap:nat) :
  q:N.quantum E.local N.Server n cap{q.attempts == []} =
  let E.Server (K.Tick t) = ep.pc in
  {N.local'={ep with E.pc=E.Server (K.Read t)};consumed=0;emitted=B.empty;draws=[];attempts=[];milestones=[];outcome=N.Running}

let kernel (tables:I.tables TB.limit) (d:decoder) (mac:Mac.builder{Mac.realizes TB.limit mac})
  (width:nat -> nat) (fuel:SZ.t{SZ.v fuel > 0}) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (dist:N.law (N.quantum E.local role (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (dist:N.law (N.quantum E.local r (B.length input) cap){
      D.supported dist (fun q -> L.length q.attempts <= work)}) with
    | N.Client -> tail.drive N.Client ep h input cap work
    | N.Server ->
      if work > 0 && handled d ep.conn then match ep.pc with
        | E.Server (K.Tick t) -> if t > 0 then D.Return (probe ep (B.length input) cap) else tail.drive N.Server ep h input cap work
        | E.Server (K.Read _) -> D.Return (issue tables d mac ep input cap width fuel)
        | _ -> tail.drive N.Server ep h input cap work
      else tail.drive N.Server ep h input cap work in
  {tail with N.drive=drive}
