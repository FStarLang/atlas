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

type opened = nat & bool & M.plaintext & G.syntax
type decoder = TLS.Types.bytes -> TLS.Secrets.secret -> Tot (option opened)

let specification (alg:C.aead_alg) (sequence:nat) (traffic:C.secret) (input:B.bytes) : GTot (option opened) =
  let st = Atlas.KeySchedule.Records.traffic_state TLS13.Record.Spec.Handshake alg sequence traffic in
  match DW.buffered_plaintext st input with
  | None -> None
  | Some (n,protected,pt) -> Some (n,protected,pt,G.syntax_spec pt.fragment)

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

type decision =
  | Short
  | Malformed
  | Direct : nat -> M.plaintext -> decision
  | Handled : nat -> CS.protected_handshake_step -> G.buffer -> decision

let choose (d:decoder) (accept:G.ready) (meta:I.metadata) (seq:nat) (b:G.buffer)
  (traffic:TLS.Secrets.secret) (input:TLS.Types.bytes) : decision =
  match d input traffic with
  | None -> if Read.record_more input then Short else Malformed
  | Some (n,protected,pt,info) ->
    let how = G.route_info info accept meta seq b protected pt in
    match how with
    | G.Direct -> Direct n pt
    | G.Buffer -> Handled n (Client.buffer_step pt.fragment) (G.next b pt.fragment how)
    | G.Head msg count -> Handled n (Client.head_step pt.fragment msg count) (G.next b pt.fragment how)

let read (offered history pending:B.bytes) (capacity:nat{B.length pending <= capacity})
  (width:nat -> nat) (fuel:nat) (d:decoder) (accept:G.ready) (meta:I.metadata) (seq:nat)
  (b:G.buffer) (traffic:TLS.Secrets.secret) : Read.result & option decision =
  let r = FIFO.receive offered history pending capacity width fuel in
  r,(if r.status = Read.ReadExhausted then None else Some (choose d accept meta seq b traffic r.pending))

let matches (before after:CS.connection_state) (resp:CT.client_buffer_response)
  (input oldnet net oldapp app:B.bytes) (decision:decision) : prop =
  match decision with
  | Short -> resp.response.status == CT.NeedMoreInput /\ resp.consumed_len == 0sz /\ after == before
  | Malformed -> resp.response.status == CT.DecodeError /\ resp.consumed_len == 0sz /\
    after == CM.local_fail_state before CM.tls_decode_error
  | Direct count pt ->
    Client.direct_execution before after resp input /\
    (exists prot. DW.buffered_plaintext before.cs_model.model_record.record_read input == Some (count,prot,pt))
  | Handled count step b ->
    G.project after.cs_model == b /\ SZ.v resp.consumed_len == count /\ resp.response.status == CT.StepOk /\
    S.equal net oldnet /\ S.equal app oldapp /\
    CT.legal_delta before after (CS.ConnProtectedHandshake step) B.empty (CT.network_consumed_prefix input resp.consumed_len)

let exact (limit:nat) (alg:C.aead_alg) (seq:nat) (traffic:C.secret) (d:decoder{realizes limit alg seq d})
  (before after:CS.connection_state) (accept:G.ready{G.agrees before accept}) (resp:CT.client_buffer_response)
  (input:B.bytes{B.length input <= limit}) (oldnet net oldapp app:B.bytes)
  : Lemma (requires I.reading before alg seq traffic /\ Client.coalesced_execution before after resp input oldnet net oldapp app)
    (ensures matches before after resp input oldnet net oldapp app
      (choose d accept (I.structural before) seq (G.project before.cs_model) (E.encode traffic) (E.from_bytes input))) =
  E.bytes_inverse input; E.decode_encode traffic; Read.record_more_realizes ();
  let wire = E.from_bytes input in
  assert (d wire (E.encode traffic) == specification alg seq traffic input);
  match DW.buffered_plaintext before.cs_model.model_record.record_read input with
  | None -> ()
  | Some (count,prot,pt) ->
    let info = G.syntax_spec pt.fragment in
    let constant (_:B.bytes) : G.syntax = info in
    G.dispatch before after resp input oldnet net oldapp app count prot pt constant accept;
    match G.route constant accept (I.structural before) seq (G.project before.cs_model) prot pt with
    | G.Direct -> introduce exists v. DW.buffered_plaintext before.cs_model.model_record.record_read input ==
        Some (count,v,pt) with prot and ()
    | G.Buffer | G.Head _ _ -> ()

module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module DS = TLS13.Impl.Client.Driver.State
module BS = Common.BufferedStream
module DR = TLS13.Impl.Client.DrainReplay
module Ingress = Atlas.KeySchedule.ActiveClientIngress

let native (limit:nat{Ingress.capacity <= limit}) (alg:C.aead_alg) (seq:nat) (traffic:C.secret)
  (d:decoder{realizes limit alg seq d}) (before after:CS.connection_state)
  (accept:G.ready{G.agrees before accept}) (offered:B.bytes) (pending:B.bytes{B.length pending <= Ingress.capacity})
  (oldnet net oldapp app:B.bytes) (op:BN.completed_drive)
  : Lemma (requires (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      I.reading before alg seq traffic /\ BN.completed_drive_correct before after oldnet net oldapp app op /\
      BN.completed_drive_input pending op /\ B.length (BS.received_after pending chunks) <= Ingress.capacity /\
      (exists tail. offered == B.append (BS.received_after B.empty chunks) tail)))
    (ensures (let chunks = Ghost.reveal op.completed_drive_read_chunks in
      let bytes,out = read offered (Ghost.reveal op.completed_drive_read_start) pending Ingress.capacity
        (FIFO.widths chunks) (SZ.v (Ghost.reveal op.completed_drive_read_fuel)) d accept (I.structural before)
        seq (G.project before.cs_model) (E.encode traffic) in
      bytes.chunks == L.map E.from_bytes chunks /\
      (match op.completed_drive_outcome with
       | BS.DriveExhausted -> out == None /\ after == before
       | BS.DriveYield r _ _ _ | BS.DriveReject r _ _ ->
         let input = BN.result_input r in
         let resp = r.DS.buffered_network_read.DS.network_read_buffer_resp in
         E.to_bytes bytes.pending == input /\ (exists mid how. out == Some how /\
           matches before mid resp input oldnet net oldapp app how /\ DR.completed mid after)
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
      exact limit alg seq traffic d before mid accept resp input oldnet net oldapp app;
      let how = choose d accept (I.structural before) seq (G.project before.cs_model) (E.encode traffic)
        (E.from_bytes input) in
      let bytes,out = read offered (Ghost.reveal op.completed_drive_read_start) pending Ingress.capacity
        (FIFO.widths (Ghost.reveal op.completed_drive_read_chunks)) (SZ.v (Ghost.reveal op.completed_drive_read_fuel))
        d accept (I.structural before) seq (G.project before.cs_model) (E.encode traffic) in
      E.bytes_roundtrip bytes.pending;
      introduce exists x h. out == Some h /\ matches before x resp input oldnet net oldapp app h /\ DR.completed x after
      with mid how and ())
  | _ -> false_elim ()
