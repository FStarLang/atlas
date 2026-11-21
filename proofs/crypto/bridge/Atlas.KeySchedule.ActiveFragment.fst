module Atlas.KeySchedule.ActiveFragment

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module C = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Bounds = TLS13.Impl.ConnectionState.Bounds
module I = Atlas.KeySchedule.ClientInput
module F = Atlas.KeySchedule.Finished
module E = Atlas.KeySchedule.Encoding
module P = TLS13.Impl.Parser
module DW = TLS13.Impl.Parser.DecoderWF
module DR = TLS13.Impl.Client.DrainReplay
module SZ = FStar.SizeT
module S = FStar.Seq
module T = TLS13.Types

type buffer = { bytes:B.bytes; parsed:nat }

let project (m:CS.connection_model) : buffer =
  let h = m.model_handshake.hs_buffers in
  {bytes=h.hb_encrypted_server_handshake_bytes;parsed=h.hb_encrypted_server_handshake_parsed}

let store (bytes:B.bytes) (parsed:nat) : buffer =
  if parsed < B.length bytes then {bytes;parsed} else {bytes=B.empty;parsed=0}

let leftover (b:buffer) : B.bytes =
  if b.parsed <= B.length b.bytes then S.slice b.bytes b.parsed (B.length b.bytes) else B.empty

type syntax = {prefix:option (M.handshake_msg & nat); whole:bool; rejected:bool}
let syntax_spec (x:B.bytes) : GTot syntax =
  {prefix=W.parse_handshake x;whole=Some? (W.parse_tls_message T.Handshake x);
   rejected=None? (LowParse.Spec.parse TLS13.Wire.Generated.Handshake.handshake_parser x)}
type parser = B.bytes -> Tot syntax
let parses (limit:nat) (p:parser) = forall x. B.length x <= limit ==> p x == syntax_spec x

let concrete (limit:nat) : GTot (p:parser{parses limit p}) =
  let tab = Atlas.KeySchedule.Finite.tabulate limit (fun bs -> syntax_spec (E.to_bytes bs))
    {prefix=None;whole=false;rejected=true} in
  let p (x:B.bytes) = tab (E.from_bytes x) in
  let eq (x:B.bytes) : Lemma (B.length x <= limit ==> p x == syntax_spec x) = E.bytes_inverse x in
  FStar.Classical.forall_intro eq; p

type path = | Direct | Head : M.handshake_msg -> nat -> path | Buffer
type ready = M.handshake_msg -> nat -> Tot bool

let route_info (info:syntax) (accept:ready) (meta:I.metadata) (sequence:nat) (b:buffer)
  (protected:bool) (pt:M.plaintext) : path =
  if not protected || pt.content_type <> T.Handshake then Direct else
  let fragment = pt.fragment in
  if info.whole then Direct else
  let head = match info.prefix with
    | Some (m,n) -> if (M.EncryptedExtensions? m || M.Certificate? m || M.CertificateVerify? m) &&
        B.length b.bytes = 0 && b.parsed = 0 && accept m n then Head m n else Direct
    | _ -> Direct in
  if not (Direct? head) then head else
  let len = B.length fragment in
  if meta.client && sequence < 18446744073709551615 &&
    (match meta.control with | CS.ControlHandshaking s -> CS.protected_handshake_buffering_stage s | _ -> false) &&
    0 < len && len <= Bounds.max_handshake_flight_len &&
    (if b.parsed >= B.length b.bytes then info.rejected
     else B.length b.bytes - b.parsed + len <= Bounds.max_handshake_flight_len)
  then Buffer else Direct

let route (p:parser) (accept:ready) (meta:I.metadata) (sequence:nat) (b:buffer)
  (protected:bool) (pt:M.plaintext) : path =
  route_info (p pt.fragment) accept meta sequence b protected pt

let gate (st:CS.connection_state) (mac:F.builder) (traffic:TLS.Secrets.secret) : ready =
  I.ready mac (I.structural st) st.cs_model.model_record.record_read.seq
    (E.from_bytes st.cs_model.model_handshake.hs_transcript) traffic

let agrees (st:CS.connection_state) (accept:ready) =
  forall m n. accept m n <==> TLS13.Impl.Handle.Handshake.protected_receive_ready st m n

let gate_exact (st:CS.connection_state) (limit:nat) (mac:F.builder{F.realizes limit mac})
  (traffic:TLS13.Crypto.Spec.secret)
  : Lemma (requires B.length st.cs_model.model_handshake.hs_transcript <= limit /\
      (match st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic with
       | None -> True | Some t -> t.traffic_secret == traffic))
    (ensures agrees st (gate st mac (E.encode traffic))) =
  FStar.Classical.forall_intro (fun m -> FStar.Classical.forall_intro (I.guard limit mac st traffic m))

let native_gate (st:CS.connection_state) : GTot (a:ready{agrees st a}) =
  let hs = st.cs_model.model_handshake in
  let limit = B.length hs.hs_transcript in
  let mac = F.concrete limit in
  // With no installed traffic secret, the Finished readiness check is false.
  let traffic:TLS13.Crypto.Spec.secret = match hs.hs_keys.ks_server_handshake_traffic with
    | Some t -> t.traffic_secret | None -> B.zeros 32 in
  gate_exact st limit mac traffic;
  gate st mac (E.encode traffic)

let next (b:buffer) (frag:B.bytes) (how:path) : buffer =
  match how with | Direct -> b | Buffer -> store (B.append (leftover b) frag) 0 | Head _ n -> store frag n

private let applied (before after:CS.connection_state) (op:CS.protected_handshake_step) (raw:B.bytes)
  : Lemma (requires CT.legal_delta before after (CS.ConnProtectedHandshake op) B.empty raw)
    (ensures project after.cs_model ==
      (if op.protected_handshake_buffering then
         store (B.append (leftover (project before.cs_model)) op.protected_handshake_fragment) 0
       else store op.protected_handshake_fragment (op.protected_handshake_offset + op.protected_handshake_consumed))) =
  if not op.protected_handshake_buffering then
    match CS.step_handshake_message before.cs_model TLS13.ConnectionLog.Received op.protected_handshake_message with
    | None -> false_elim () | Some _ -> (match op.protected_handshake_message with | M.Finished _ | _ -> ())

let dispatch (before after:CS.connection_state) (resp:CT.client_buffer_response)
  (input oldnet net oldapp app:B.bytes) (count:nat) (protected:bool) (pt:M.plaintext)
  (p:parser) (accept:ready)
  : Lemma (requires p pt.fragment == syntax_spec pt.fragment /\ agrees before accept /\
      DW.buffered_plaintext before.cs_model.model_record.record_read input == Some (count,protected,pt) /\
      C.coalesced_execution before after resp input oldnet net oldapp app)
    (ensures (let b = project before.cs_model in
      let how = route p accept (I.structural before) before.cs_model.model_record.record_read.seq b protected pt in
      match how with
      | Direct -> C.direct_execution before after resp input
      | _ -> project after.cs_model == next b pt.fragment how /\ SZ.v resp.consumed_len == count /\
        resp.response.status == CT.StepOk /\ S.equal net oldnet /\ S.equal app oldapp /\
        (let op = match how with | Head m n -> C.head_step pt.fragment m n | _ -> C.buffer_step pt.fragment in
         CT.legal_delta before after (CS.ConnProtectedHandshake op) B.empty
           (CT.network_consumed_prefix input resp.consumed_len)))) =
  let b = project before.cs_model in
  if B.length b.bytes = 0 then S.lemma_eq_intro b.bytes B.empty;
  let raw = CT.network_consumed_prefix input resp.consumed_len in
  let info = p pt.fragment in
  (match info.prefix with
   | Some (m,n) -> eliminate forall msg k. accept msg k <==>
       TLS13.Impl.Handle.Handshake.protected_receive_ready before msg k with m n
   | _ -> ());
  match route p accept (I.structural before) before.cs_model.model_record.record_read.seq b protected pt with
  | Direct -> ()
  | Buffer ->
    assert (C.protected_buffer_ready before pt.fragment);
    (match info.prefix with | Some (m,n) -> assert (~(C.protected_head_ready before m n)) | _ -> ());
    assert (C.coalesced_protected_response before after resp input oldnet net oldapp app count (C.buffer_step pt.fragment));
    applied before after (C.buffer_step pt.fragment) raw
  | Head m n -> applied before after (C.head_step pt.fragment m n) raw

type attempt = | Empty | Incomplete | Blocked | Deliver : M.handshake_msg -> nat -> attempt

let drain (p:parser) (accept:ready) (b:buffer) : attempt =
  if b.parsed >= B.length b.bytes then Empty else
  let rem = leftover b in
  if B.length rem > 16640 then Incomplete else
  match (p rem).prefix with
  | None -> Incomplete
  | Some (m,n) ->
    if (M.Certificate? m || M.CertificateVerify? m || M.Finished? m) && accept m n
    then Deliver m n else Blocked

let drain_status (a:attempt) : option CT.client_status =
  match a with | Empty -> None | Incomplete -> Some CT.NeedMoreInput
  | Blocked -> Some CT.IllegalTransition | Deliver _ _ -> Some CT.StepOk

let residual (b:buffer) (a:attempt) : buffer =
  match a with | Deliver _ n -> store b.bytes (b.parsed+n) | _ -> b

let drain_exact (st after:CS.connection_state) (response:option CT.client_response)
  (p:parser{parses 16640 p}) (accept:ready{agrees st accept})
  : Lemma (requires DR.operation st after response)
    (ensures (let b = project st.cs_model in let a = drain p accept b in
      drain_status a == (match response with | None -> None | Some r -> Some r.status) /\
      project after.cs_model == residual b a /\
      (match a with | Deliver m n -> CT.legal_delta st after (CS.ConnProtectedHandshake (C.pending_step st m n))
        B.empty B.empty | _ -> after == st))) =
  let b = project st.cs_model in
  let rem = leftover b in
  if b.parsed < B.length b.bytes && B.length rem <= 16640 then (
    assert (p rem == syntax_spec rem);
    assert (C.pending_prefix st == (p rem).prefix);
    match (p rem).prefix with
    | Some (m,n) ->
      eliminate forall msg k. accept msg k <==> TLS13.Impl.Handle.Handshake.protected_receive_ready st msg k with m n
    | None -> ());
  match response,drain p accept b with
  | Some r,Deliver m n ->
    assert (C.pending_prefix st == Some (m,n));
    assert (C.pending_dispatch_ready st);
    applied st after (C.pending_step st m n) B.empty
  | Some r,_ -> (match r.CT.status with | CT.StepOk | CT.NeedMoreInput | CT.IllegalTransition | _ -> ())
  | None,_ -> ()

let drained (p:parser) (accept:ready) (before:CS.connection_state) : GTot (option CS.connection_state) =
  match drain p accept (project before.cs_model) with
  | Deliver m n ->
    let ev = CS.ConnProtectedHandshake (C.pending_step before m n) in
    (match CS.step_model before.cs_model ev with
     | None -> None
     | Some model -> Some {before with cs_model=model;cs_event_log=FStar.List.Tot.append before.cs_event_log [ev]})
  | _ -> Some before

let completed (p:parser{parses 16640 p}) (before after:CS.connection_state) (accept:ready{agrees before accept})
  : Lemma (requires DR.completed before after)
    (ensures drained p accept before == Some after /\
      project after.cs_model == residual (project before.cs_model) (drain p accept (project before.cs_model))) =
  eliminate exists quiet. DR.completion before after quiet with (
    eliminate exists calls result. DR.receipt calls before after quiet result with (
      if calls = 1 then (
        drain_exact before after result p accept;
        match result with | None | Some _ -> ())
      else (
        eliminate exists response. DR.operation before after (Some response) /\ response.CT.status == CT.StepOk with (
          drain_exact before after (Some response) p accept;
          S.append_empty_r before.cs_wire_log.raw_received;
          S.append_empty_r before.cs_wire_log.raw_sent;
          match drain p accept (project before.cs_model) with | Deliver _ _ -> () | _ -> false_elim ()))))
