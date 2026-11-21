module Atlas.KeySchedule.ActiveClientRecord

module G = Atlas.KeySchedule.ActiveFragment
module I = Atlas.KeySchedule.ClientInput
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module M = TLS13.Messages
module C = TLS13.Crypto.Spec
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module CM = TLS13.Impl.ConnectionState.Model
module DW = TLS13.Impl.Parser.DecoderWF
module Read = Atlas.KeySchedule.ReadReplay
module FIFO = Atlas.KeySchedule.ActiveIngress
module SZ = FStar.SizeT
module S = FStar.Seq
module L = FStar.List.Tot
module DirectStep = Atlas.KeySchedule.ActiveDirect
module Side = TLS13.Impl.Client.HandshakeSideInput
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec

type opened = nat & bool & M.plaintext & G.syntax & option M.tls_message
type decoder = TLS.Types.bytes -> TLS.Secrets.secret -> Tot (option opened)

let opening (st:R.direction_state) (input:B.bytes) : GTot (option opened) =
  match DW.buffered_plaintext st input with
  | None -> None
  | Some (n,protected,pt) ->
    Some (n,protected,pt,G.syntax_spec pt.fragment,W.parse_tls_message pt.content_type pt.fragment)

type opener = TLS.Types.bytes -> Tot (option opened)

let opens (limit:nat) (st:R.direction_state) (f:opener) =
  forall x. L.length x <= limit ==> f x == opening st (E.to_bytes x)

let clear (limit:nat) : GTot (f:opener{opens limit R.initial_direction_state f}) =
  F.tabulate limit (fun x -> opening R.initial_direction_state (E.to_bytes x)) None

let specification (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (input:B.bytes) : GTot (option opened) =
  opening (Atlas.KeySchedule.Records.traffic_state R.Handshake alg sequence traffic) input

let realizes (limit:nat) (alg:C.aead_alg) (sequence:nat) (d:decoder) =
  forall x (t:SSProve.Word.word 256). L.length x <= limit ==>
    d x t == specification alg sequence (E.decode t) (E.to_bytes x)

let concrete (limit:nat) (alg:C.aead_alg) (sequence:nat)
  : GTot (d:decoder{realizes limit alg sequence d}) =
  let tab = F.tabulate2 limit 32 (fun wire t ->
    let key = E.to_bytes t in
    if B.length key = 32 then specification alg sequence key (E.to_bytes wire) else None) None in
  let d (x:TLS.Types.bytes) (t:TLS.Secrets.secret) = tab x (E.unbits t) in
  let one (x:TLS.Types.bytes) (t:SSProve.Word.word 256) : Lemma (L.length x <= limit ==>
    d x t == specification alg sequence (E.decode t) (E.to_bytes x)) = () in
  FStar.Classical.forall_intro (fun x -> FStar.Classical.forall_intro (one x)); d

let keyed (limit:nat) (alg:C.aead_alg) (sequence:nat) (traffic:C.secret)
  (d:decoder{realizes limit alg sequence d})
  : GTot (f:opener{opens limit (Atlas.KeySchedule.Records.traffic_state R.Handshake alg sequence traffic) f}) =
  E.decode_encode traffic;
  let f (x:TLS.Types.bytes) = d x (E.encode traffic) in
  let one (x:TLS.Types.bytes) : Lemma (L.length x <= limit ==>
    f x == specification alg sequence traffic (E.to_bytes x)) = () in
  FStar.Classical.forall_intro one; f

type decision =
  | Short
  | Malformed
  | Direct : nat -> M.plaintext -> option M.tls_message -> decision
  | Handled : nat -> CS.protected_handshake_step -> G.buffer -> decision

let choose (f:opener) (accept:G.ready) (meta:I.metadata) (seq:nat) (b:G.buffer)
  (input:TLS.Types.bytes) : decision =
  match f input with
  | None -> if Read.record_more input then Short else Malformed
  | Some (n,protected,pt,info,parsed) ->
    let how = G.route_info info accept meta seq b protected pt in
    match how with
    | G.Direct -> Direct n pt parsed
    | G.Buffer -> Handled n (Client.buffer_step pt.fragment) (G.next b pt.fragment how)
    | G.Head msg count -> Handled n (Client.head_step pt.fragment msg count) (G.next b pt.fragment how)

let read (offered history pending:B.bytes) (capacity:nat{B.length pending <= capacity})
  (width:nat -> nat) (fuel:nat) (f:opener) (accept:G.ready) (meta:I.metadata) (seq:nat)
  (b:G.buffer) : Read.result & option decision =
  let r = FIFO.receive offered history pending capacity width fuel in
  r,(if r.status = Read.ReadExhausted then None else Some (choose f accept meta seq b r.pending))

let matches (before after:CS.connection_state) (resp:CT.client_buffer_response)
  (input oldnet net oldapp app:B.bytes) (accept:G.ready) (decision:decision) : prop =
  match decision with
  | Short -> resp.response.status == CT.NeedMoreInput /\ resp.consumed_len == 0sz /\ after == before
  | Malformed -> resp.response.status == CT.DecodeError /\ resp.consumed_len == 0sz /\
    after == CM.local_fail_state before CM.tls_decode_error
  | Direct count pt parsed ->
    Client.direct_execution before after resp input /\
    parsed == W.parse_tls_message pt.content_type pt.fragment /\
    (Side.active before ==>
      (let s = DirectStep.status (I.structural before) accept (DirectStep.hello before) parsed (B.length pt.fragment) in
       resp.response.status == s /\ SZ.v resp.consumed_len == DirectStep.consumed s count /\
       resp.response.network_out_len == 0sz /\ resp.response.app_out_len == 0sz /\
       (if count <= B.length input then after == DirectStep.next before s parsed (S.slice input 0 count) else False))) /\
    (exists prot. DW.buffered_plaintext before.cs_model.model_record.record_read input == Some (count,prot,pt))
  | Handled count step b ->
    count <= B.length input /\ G.project after.cs_model == b /\
    SZ.v resp.consumed_len == count /\ resp.response.status == CT.StepOk /\
    S.equal net oldnet /\ S.equal app oldapp /\
    CT.legal_delta before after (CS.ConnProtectedHandshake step) B.empty (CT.network_consumed_prefix input resp.consumed_len)

let exact (limit:nat) (before after:CS.connection_state)
  (f:opener{opens limit before.cs_model.model_record.record_read f})
  (accept:G.ready{G.agrees before accept}) (resp:CT.client_buffer_response)
  (input:B.bytes{B.length input <= limit}) (oldnet net oldapp app:B.bytes)
  : Lemma (requires Client.coalesced_execution before after resp input oldnet net oldapp app)
    (ensures matches before after resp input oldnet net oldapp app accept
      (choose f accept (I.structural before) before.cs_model.model_record.record_read.seq
         (G.project before.cs_model) (E.from_bytes input))) =
  E.bytes_inverse input; Read.record_more_realizes ();
  let seq = before.cs_model.model_record.record_read.seq in
  let wire = E.from_bytes input in
  assert (f wire == opening before.cs_model.model_record.record_read input);
  match DW.buffered_plaintext before.cs_model.model_record.record_read input with
  | None -> ()
  | Some (count,prot,pt) ->
    (match W.parse_record_wire input with | Some _ -> () | None -> false_elim ());
    let info = G.syntax_spec pt.fragment in
    let constant (_:B.bytes) : G.syntax = info in
    G.dispatch before after resp input oldnet net oldapp app count prot pt constant accept;
    match G.route constant accept (I.structural before) seq (G.project before.cs_model) prot pt with
    | G.Direct ->
      let parsed = W.parse_tls_message pt.content_type pt.fragment in
      if Side.active before then
        DirectStep.exact before after resp.response parsed (B.length pt.fragment) (S.slice input 0 count) accept;
      introduce exists v. DW.buffered_plaintext before.cs_model.model_record.record_read input ==
        Some (count,v,pt) with prot and ()
    | G.Buffer | G.Head _ _ -> ()

module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module DS = TLS13.Impl.Client.Driver.State
module BS = Common.BufferedStream
module DR = TLS13.Impl.Client.DrainReplay
module Ingress = Atlas.KeySchedule.ActiveClientIngress

let native (limit:nat{Ingress.capacity <= limit}) (before after:CS.connection_state)
  (f:opener{opens limit before.cs_model.model_record.record_read f})
  (accept:G.ready{G.agrees before accept}) (offered:B.bytes) (pending:B.bytes{B.length pending <= Ingress.capacity})
  (oldnet net oldapp app:B.bytes) (op:BN.completed_drive)
  : Lemma (requires (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      BN.completed_drive_correct before after oldnet net oldapp app op /\
      BN.completed_drive_input pending op /\ B.length (BS.received_after pending chunks) <= Ingress.capacity /\
      (exists tail. offered == B.append (BS.received_after B.empty chunks) tail)))
    (ensures (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      let bytes,out = read offered (Ghost.reveal op.completed_drive_read_start) pending Ingress.capacity
        (FIFO.widths chunks) (SZ.v (Ghost.reveal op.completed_drive_read_fuel)) f accept (I.structural before)
        before.cs_model.model_record.record_read.seq (G.project before.cs_model) in
      bytes.chunks == L.map E.from_bytes chunks /\
      (match op.completed_drive_outcome with
       | BS.DriveExhausted -> out == None /\ after == before
       | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ ->
         let input = BN.result_input r in
         let resp = r.DS.buffered_network_read.DS.network_read_buffer_resp in
         E.to_bytes bytes.pending == input /\ (exists mid how. out == Some how /\
           matches before mid resp input oldnet net oldapp app accept how /\ DR.completed mid after)
       | _ -> False))) =
  Ingress.exact before after offered pending oldnet net oldapp app op;
  match op.completed_drive_outcome with
  | BS.DriveExhausted -> ()
  | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ ->
    let input = BN.result_input r in
    let resp = r.DS.buffered_network_read.DS.network_read_buffer_resp in
    eliminate exists mid.
      CT.coalesced_network_bytes_end_to_end_correct before mid resp input oldnet net oldapp app /\
      Client.coalesced_execution before mid resp input oldnet net oldapp app /\ DR.completed mid after
    with (
      exact limit before mid f accept resp input oldnet net oldapp app;
      let seq = before.cs_model.model_record.record_read.seq in
      let how = choose f accept (I.structural before) seq (G.project before.cs_model)
        (E.from_bytes input) in
      let bytes,out = read offered (Ghost.reveal op.completed_drive_read_start) pending Ingress.capacity
        (FIFO.widths (Ghost.reveal op.completed_drive_read_chunks)) (SZ.v (Ghost.reveal op.completed_drive_read_fuel))
        f accept (I.structural before) seq (G.project before.cs_model) in
      E.bytes_roundtrip bytes.pending;
      introduce exists x h. out == Some h /\ matches before x resp input oldnet net oldapp app accept h /\ DR.completed x after
      with mid how and ())
  | _ -> false_elim ()

let outcome (meta:I.metadata) (accept:G.ready) (sh:nat -> bool) (how:decision) : CT.client_status & nat =
  match how with
  | Short -> CT.NeedMoreInput,0
  | Malformed -> CT.DecodeError,0
  | Direct n pt parsed ->
    let s = DirectStep.status meta accept sh parsed (B.length pt.fragment) in s,DirectStep.consumed s n
  | Handled n _ _ -> CT.StepOk,n

let advance (st:CS.connection_state) (accept:G.ready) (input:B.bytes) (how:decision)
  : GTot (option CS.connection_state) =
  match how with
  | Short -> Some st
  | Malformed -> Some (CM.local_fail_state st CM.tls_decode_error)
  | Direct n pt parsed -> if n > B.length input then None else
    let s,_ = outcome (I.structural st) accept (DirectStep.hello st) how in
    Some (DirectStep.next st s parsed (S.slice input 0 n))
  | Handled n step _ -> if n > B.length input then None else
    let ev = CS.ConnProtectedHandshake step in
    (match CS.step_model st.cs_model ev with
     | None -> None
     | Some m -> Some {CS.cs_model=m; cs_event_log=st.cs_event_log @ [ev];
       cs_wire_log={TLS13.ConnectionLog.raw_received=B.append st.cs_wire_log.raw_received (S.slice input 0 n);
                    raw_sent=B.append st.cs_wire_log.raw_sent B.empty}})

let advances (before mid:CS.connection_state) (resp:CT.client_buffer_response)
  (input oldnet net oldapp app:B.bytes) (accept:G.ready) (how:decision)
  : Lemma (requires Side.active before /\
      matches before mid resp input oldnet net oldapp app accept how)
    (ensures outcome (I.structural before) accept (DirectStep.hello before) how ==
        (resp.response.status,SZ.v resp.consumed_len) /\ advance before accept input how == Some mid) =
  match how with
  | Handled n step _ ->
    let ev = CS.ConnProtectedHandshake step in
    let raw = S.slice input 0 n in
    assert (CT.legal_delta before mid ev B.empty raw);
    assert (CS.step_model before.cs_model ev == Some mid.cs_model);
    assert (mid.cs_wire_log == {TLS13.ConnectionLog.raw_received=B.append before.cs_wire_log.raw_received raw;
                                raw_sent=B.append before.cs_wire_log.raw_sent B.empty});
    assert (mid.cs_event_log == before.cs_event_log @ [ev])
  | Short | Malformed | Direct _ _ _ -> ()

let completed_state (p:G.parser) (gate:CS.connection_state -> GTot G.ready)
  (before:CS.connection_state) (input:B.bytes) (how:decision) : GTot (option CS.connection_state) =
  match advance before (gate before) input how with
  | None -> None
  | Some mid -> G.drained p (gate mid) mid

let completion (p:G.parser{G.parses 16640 p})
  (gate:CS.connection_state -> GTot G.ready) (before mid after:CS.connection_state)
  (resp:CT.client_buffer_response) (input oldnet net oldapp app:B.bytes) (how:decision)
  : Lemma (requires Side.active before /\ G.agrees mid (gate mid) /\
      DR.completed mid after /\
      matches before mid resp input oldnet net oldapp app (gate before) how)
    (ensures completed_state p gate before input how == Some after) =
  advances before mid resp input oldnet net oldapp app (gate before) how;
  G.completed p mid after (gate mid)

let run (offered history pending:B.bytes) (capacity:nat{B.length pending <= capacity})
  (width:nat -> nat) (fuel:nat) (f:opener) (p:G.parser) (gate:CS.connection_state -> GTot G.ready)
  (before:CS.connection_state)
  : GTot (Read.result & option (CT.client_status & nat) & option CS.connection_state) =
  let bytes,out = read offered history pending capacity width fuel f (gate before) (I.structural before)
    before.cs_model.model_record.record_read.seq (G.project before.cs_model) in
  match out with
  | None -> bytes,None,Some before
  | Some how -> bytes,Some (outcome (I.structural before) (gate before) (DirectStep.hello before) how),
      completed_state p gate before (E.to_bytes bytes.pending) how

let run_native (before after:CS.connection_state) (p:G.parser{G.parses 16640 p})
  (gate:(s:CS.connection_state -> GTot (a:G.ready{G.agrees s a})))
  (f:opener{opens Ingress.capacity before.cs_model.model_record.record_read f})
  (offered:B.bytes) (pending:B.bytes{B.length pending <= Ingress.capacity})
  (oldnet net oldapp app:B.bytes) (op:BN.completed_drive)
  : Lemma (requires (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      Side.active before /\ BN.completed_drive_correct before after oldnet net oldapp app op /\
      BN.completed_drive_input pending op /\ B.length (BS.received_after pending chunks) <= Ingress.capacity /\
      (exists tail. offered == B.append (BS.received_after B.empty chunks) tail)))
    (ensures (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      let bytes,status,state = run offered (Ghost.reveal op.completed_drive_read_start) pending Ingress.capacity
        (FIFO.widths chunks) (SZ.v (Ghost.reveal op.completed_drive_read_fuel)) f p gate before in
      bytes.chunks == L.map E.from_bytes chunks /\ state == Some after /\
      (match op.completed_drive_outcome with
       | BS.DriveExhausted -> status == None
       | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ ->
         let resp = r.DS.buffered_network_read.DS.network_read_buffer_resp in
         status == Some (resp.response.status,SZ.v resp.consumed_len)
       | _ -> False))) =
  native Ingress.capacity before after f (gate before) offered pending oldnet net oldapp app op;
  let bytes,out = read offered (Ghost.reveal op.completed_drive_read_start) pending Ingress.capacity
    (FIFO.widths (Ghost.reveal op.completed_drive_read_chunks)) (SZ.v (Ghost.reveal op.completed_drive_read_fuel))
    f (gate before) (I.structural before) before.cs_model.model_record.record_read.seq (G.project before.cs_model) in
  match op.completed_drive_outcome with
  | BS.DriveExhausted -> ()
  | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ ->
    let resp = r.DS.buffered_network_read.DS.network_read_buffer_resp in
    let input = BN.result_input r in
    eliminate exists mid how. out == Some how /\
      matches before mid resp input oldnet net oldapp app (gate before) how /\ DR.completed mid after
    with (
      advances before mid resp input oldnet net oldapp app (gate before) how;
      completion p gate before mid after resp input oldnet net oldapp app how)
  | _ -> false_elim ()
