module Atlas.KeySchedule.ClientCertificate

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module CM = TLS13.Impl.ConnectionState.Model
module Client = TLS13.Impl.Client
module HT = TLS13.Impl.Client.HandshakeTrace
module AT = TLS13.Impl.Client.ActionTrace
module HL = TLS13.Impl.Handle.Local
module X = TLS13.X509.Spec
module XD = TLS13.X509.Spec.Def
module Sem = TLS13.Wire.Semantics
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Receive = Atlas.KeySchedule.ClientReceive
module L = FStar.List.Tot
module Seq = FStar.Seq
module ID = FStar.IndefiniteDescription
module SZ = FStar.SizeT
module Cert = TLS13.Wire.Generated.Certificate
module Entry = TLS13.Wire.Generated.CertificateEntry
module Chain = TLS13.Wire.Generated.Certificate_certificate_list

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let rec entries_bounds (entries:list Entry.certificateEntry)
  : Lemma
      (L.length (Sem.cert_entries_data entries) <=
         Chain.certificate_certificate_list_list_bytesize entries /\
       L.for_all (fun item -> B.length item <= wire_bound) (Sem.cert_entries_data entries))
      (decreases entries)
  = match entries with
    | [] -> ()
    | entry::rest ->
      Chain.certificate_certificate_list_list_bytesize_cons entry rest;
      Entry.certificateEntry_bytesize_eqn entry;
      Entry.certificateEntry_cert_data_bytesize_eqn entry.Entry.cert_data;
      entries_bounds rest

let bounds cert = entries_bounds cert.Cert.certificate_list

private let rec tabulate_list (#a:Type0) (count_limit item_limit:nat)
  (f:list TLS.Types.bytes -> GTot a) (fallback:a)
  : GTot (g:(list TLS.Types.bytes -> Tot a){
      forall xs. L.length xs <= count_limit /\
        L.for_all (fun x -> L.length x <= item_limit) xs ==> g xs == f xs})
      (decreases count_limit) =
  let empty = f [] in
  if count_limit = 0 then
    (fun xs -> match xs with [] -> empty | _ -> fallback)
  else
    let tail = F.tabulate item_limit
      (fun x -> tabulate_list (count_limit-1) item_limit
        (fun rest -> f (x::rest)) fallback)
      (fun _ -> fallback) in
    let g (xs:list TLS.Types.bytes) : Tot a =
      match xs with [] -> empty | x::rest -> tail x rest in
    let agrees (xs:list TLS.Types.bytes) : Lemma
        (L.length xs <= count_limit /\
          L.for_all (fun x -> L.length x <= item_limit) xs ==> g xs == f xs) =
      match xs with [] -> () | _::_ -> () in
    FStar.Classical.forall_intro agrees;
    g

let concrete count_limit item_limit hostname anchors time capacity =
  tabulate_list count_limit item_limit
    (fun chain -> decision hostname anchors time capacity (L.map E.to_bytes chain))
    false

private let rec chain_encoding (limit:nat) (chain:list B.bytes)
  : Lemma
      (L.map E.to_bytes (encode_chain chain) == chain /\
       L.length (encode_chain chain) == L.length chain /\
       (L.for_all (fun item -> B.length item <= limit) chain <==>
        L.for_all (fun item -> L.length item <= limit) (encode_chain chain)))
      (decreases chain)
  = match chain with
    | [] -> ()
    | item::rest -> E.bytes_inverse item; chain_encoding limit rest

let correspondence count_limit item_limit hostname anchors time capacity verify chain =
  chain_encoding item_limit chain

private let installed_projection (before:CS.connection_state) (identity:X.peer_identity)
  : Lemma
      (Receive.project (CM.validated_certificate_state before identity) ==
        advance (Receive.project before) true)
  = ()

private let zero_write (written requested:SZ.t)
  : Lemma
      (requires requested == 0sz /\ SZ.v written <= SZ.v requested)
      (ensures written == 0sz)
  = assert_norm (SZ.v 0sz == 0)

let selected count_limit item_limit hostname anchors time capacity verify cert leaf step =
  reveal_opaque (`%AT.certificate_checked) AT.certificate_checked;
  correspondence count_limit item_limit hostname anchors time capacity verify
    (Sem.certificate_entries cert);
  match step.HT.action with
  | HT.Local result network application ->
    assert (result.ready_local_action.next_local_ready);
    assert (Client.local_action_enabled step.before (B.length network) 0 CT.LocalValidateCertificate);
    assert (SZ.v result.ready_local_written <= SZ.v result.ready_local_resp.network_out_len);
    if result.ready_local_processed then (
      let payload = ID.indefinite_description_ghost B.bytes
        (fun payload -> CT.local_event_end_to_end_correct step.before step.after
          result.ready_local_resp CT.LocalValidateCertificate payload network application) in
      assert (CT.local_input_wf step.before CT.LocalValidateCertificate payload);
      XD.validate_chain_def hostname {X.seconds_since_epoch=time} {X.anchors=anchors}
        (Sem.certificate_entries cert);
      assert (payload == leaf);
      assert (HL.validation_peer step.before == Some (peer hostname leaf));
      assert (HL.validation_ready step.before);
      assert (result.ready_local_resp.status == CT.StepOk);
      assert (result.ready_local_resp.network_out_len == 0sz);
      zero_write result.ready_local_written result.ready_local_resp.network_out_len;
      assert (HT.write_complete step.action);
      installed_projection step.before (peer hostname leaf);
      Seq.append_empty_r step.before.cs_wire_log.raw_sent;
      HT.step_sent_complete step
    )
  | _ -> false_elim ()
