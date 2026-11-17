module TLS13.Impl.Parser.DecoderWF

(**
  Pure builder lemmas that construct [TLS13.Impl.Client.Types.network_input_wf]
  (and the [decoder_fragment_relation] / [protected_decoder_fragment_relation]
  facts it requires) from the record-parse, record-open and inner-plaintext
  facts that the record decoders in [TLS13.Impl.Parser] hold in hand.

  These are kept separate from the (very large) Client.Types module so the
  decoder proofs can iterate quickly, mirroring the existing
  [TLS13.Impl.Parser.*] helper modules.
*)

module B = TLS13.Bytes
module CL = TLS13.ConnectionLog
module CS = TLS13.Spec.StateMachine
module CSL = TLS13.ConnectionState.Lemmas
module CT = TLS13.Impl.Client.Types
module ID = FStar.IndefiniteDescription
module L = TLS13.Impl.Messages
module M = TLS13.Messages
module R = TLS13.Record.Spec
module RV = TLS13.Wire.Spec.RevealDecode
module Seq = FStar.Seq
module T = TLS13.Types
module U8 = FStar.UInt8
module WS = TLS13.Wire.Spec

#set-options "--fuel 1 --ifuel 2 --z3rlimit 30"

#push-options "--z3rlimit 10"
let inner_plaintext (input:B.bytes) : GTot (option M.plaintext) =
  match WS.parse_plaintext input with
  | Some pt -> if pt.M.content_type = T.Invalid then None else Some pt
  | None -> None

let opened_plaintext (state:R.direction_state) (aad cipher:B.bytes) : GTot (option M.plaintext) =
  match R.open_record state aad cipher with
  | Some (opened, _) -> inner_plaintext opened
  | None -> None

let protected_plaintext (state:R.direction_state) (wire:B.bytes) : GTot (option M.plaintext) =
  match WS.parse_record wire with
  | Some (T.Application_data, cipher, consumed) ->
    if consumed = B.length wire then opened_plaintext state (CT.record_header_aad wire) cipher
    else None
  | _ -> None

let protected_input_rejected (state:R.direction_state) (input:B.bytes) : prop =
  match WS.parse_record_wire input with
  | Some (T.Application_data, _, consumed) ->
    if consumed <= B.length input then
      protected_plaintext state (Seq.slice input 0 consumed) == None
    else False
  | _ -> False

let supported_header (input:B.bytes) : bool =
  if B.length input < 5 then false
  else
    let b0 = Seq.index input 0 in
    let b1 = Seq.index input 1 in
    let b2 = Seq.index input 2 in
    let length = 256 * U8.v (Seq.index input 3) + U8.v (Seq.index input 4) in
    b1 = 0x03uy && (b2 = 0x03uy || (b0 = 0x16uy && b2 = 0x01uy)) &&
    length <= 16640 &&
    (b0 = 0x14uy || b0 = 0x15uy || b0 = 0x16uy || b0 = 0x17uy)

let message_allowed (protected canonical:bool) (outer:T.content_type) (message:M.tls_message) : bool =
  if protected then not (CS.network_message_is_cleartext CL.Received message)
  else
    match message with
    | M.TlsHandshake (M.ClientHello _) -> outer = T.Handshake
    | M.TlsHandshake (M.ServerHello _) | M.TlsHandshake M.HelloRetryRequest ->
      canonical && outer = T.Handshake
    | M.TlsChangeCipherSpec -> canonical && outer = T.Change_cipher_spec
    | _ -> false

let plaintext_message (protected canonical:bool) (outer:T.content_type) (pt:M.plaintext)
  : GTot (option M.tls_message) =
  match WS.parse_tls_message pt.M.content_type pt.M.fragment with
  | Some message -> if message_allowed protected canonical outer message then Some message else None
  | None -> None

let buffered_message (state:R.direction_state) (input:B.bytes) : GTot (option (nat & M.tls_message)) =
  if not (supported_header input) then None
  else
    match WS.parse_record_wire input with
    | Some (outer, fragment, consumed) ->
      if consumed <= B.length input && B.length input >= 5 then
        let protected = outer = T.Application_data in
        let plaintext =
          if protected then protected_plaintext state (Seq.slice input 0 consumed)
          else Some {M.content_type=outer; M.fragment=fragment} in
        (match plaintext with
         | Some pt ->
           (match plaintext_message protected (Seq.index input 2 = 0x03uy) outer pt with
            | Some message -> Some (consumed, message)
            | None -> None)
         | None -> None)
      else None
    | None -> None

let plaintext_allowed (protected canonical:bool) (outer:T.content_type) (pt:M.plaintext) : GTot bool =
  match WS.parse_tls_message pt.M.content_type pt.M.fragment with
  | None -> true
  | Some message -> message_allowed protected canonical outer message

let buffered_plaintext (state:R.direction_state) (input:B.bytes)
  : GTot (option (nat & bool & M.plaintext)) =
  if not (supported_header input) then None
  else
    match WS.parse_record_wire input with
    | Some (outer, fragment, consumed) ->
      if consumed <= B.length input && B.length input >= 5 then
        let protected = outer = T.Application_data in
        let plaintext =
          if protected then protected_plaintext state (Seq.slice input 0 consumed)
          else Some {M.content_type=outer; M.fragment=fragment} in
        (match plaintext with
         | Some pt ->
           if plaintext_allowed protected (Seq.index input 2 = 0x03uy) outer pt
           then Some (consumed, protected, pt)
           else None
         | None -> None)
      else None
    | None -> None

let buffered_message_rejected (state:R.direction_state) (input:B.bytes)
  : Lemma
      (requires protected_input_rejected state input)
      (ensures buffered_message state input == None)
  = match WS.parse_record_wire input with | Some (outer, _, _) -> () | None -> ()

let buffer_not_rejected (state:R.direction_state) (input prefix:B.bytes) (protected:bool)
  : Lemma
      (requires B.length prefix <= B.length input /\
        Seq.equal prefix (Seq.slice input 0 (B.length prefix)) /\
        (exists ct fragment.
          WS.parse_record_wire prefix == Some (ct, fragment, B.length prefix) /\
          (protected <==> ct == T.Application_data)) /\
        (protected ==> Some? (protected_plaintext state prefix)))
      (ensures not (protected_input_rejected state input))
  =
  Seq.lemma_eq_elim prefix (Seq.slice input 0 (B.length prefix));
  match WS.parse_record_wire prefix with
  | Some (ct, fragment, _) ->
    RV.lemma_parse_record_wire_from_prefix input ct fragment (B.length prefix)
  | None -> ()

let inner_plaintext_supported (input:B.bytes)
  : Lemma
      (Some? (inner_plaintext input) <==>
       (B.length input > 0 /\
        (let b = U8.v (Seq.index input (B.length input - 1)) in
         b = 0x14 \/ b = 0x15 \/ b = 0x16 \/ b = 0x17)))
  = RV.lemma_parse_plaintext_supported input

let opened_plaintext_short (state:R.direction_state) (aad cipher:B.bytes)
  : Lemma
      (requires B.length cipher < 16)
      (ensures opened_plaintext state aad cipher == None)
  = match state.R.key, state.R.static_iv with | _, _ -> ()
#pop-options

(* The content-type byte determines the decoded content type. *)
let lemma_content_type_matches_injective (wire:U8.t) (c1 c2:T.content_type)
  : Lemma
    (requires L.content_type_matches wire c1 /\ L.content_type_matches wire c2)
    (ensures c1 == c2)
= ()

#push-options "--z3rlimit 10 --fuel 2 --ifuel 1"
let fragment_type (wire:U8.t) : T.content_type =
  if wire = 0x14uy then T.Change_cipher_spec
  else if wire = 0x15uy then T.Alert
  else if wire = 0x16uy then T.Handshake
  else if wire = 0x17uy then T.Application_data
  else T.Invalid

let fragment_type_matches (wire:U8.t) (ct:T.content_type)
  : Lemma
      (requires L.content_type_matches wire ct)
      (ensures fragment_type wire == ct)
  = ()

let protected_plaintext_exact
  (st:CS.connection_state) (raw:B.bytes) (wire:U8.t) (fragment:B.bytes)
  : Lemma
      (requires CT.protected_decoder_fragment_relation st wire fragment raw /\
        (exists cipher. WS.parse_record raw == Some (T.Application_data, cipher, B.length raw)) /\
        Some? (protected_plaintext st.CS.cs_model.CS.model_record.CS.record_read raw))
      (ensures protected_plaintext st.CS.cs_model.CS.model_record.CS.record_read raw ==
        Some {M.content_type=fragment_type wire; M.fragment=fragment})
  =
  WS.lemma_parse_record_implies_parse_record_wire raw;
  match WS.parse_record raw with
  | Some (_, cipher, _) ->
    (match R.open_record st.CS.cs_model.CS.model_record.CS.record_read (CT.record_header_aad raw) cipher with
     | Some (opened, _) ->
       (match WS.parse_plaintext opened with
        | Some pt ->
          assert (CT.decoder_fragment_matches_plaintext wire fragment pt);
          fragment_type_matches wire pt.M.content_type;
          Seq.lemma_eq_elim fragment pt.M.fragment
        | None -> ())
     | None -> ())
  | None -> ()

let buffered_fragment
  (st:CS.connection_state) (input raw fragment:B.bytes) (wire:U8.t) (protected:bool)
  : Lemma
      (requires supported_header input /\ B.length input >= 5 /\
        B.length raw <= B.length input /\ Seq.equal raw (Seq.slice input 0 (B.length raw)) /\
        (exists outer cipher.
          WS.parse_record_wire raw == Some (outer, cipher, B.length raw) /\
          (protected <==> outer == T.Application_data)) /\
        CT.decoder_fragment_relation st wire fragment raw /\
        (protected ==>
          Some? (protected_plaintext st.CS.cs_model.CS.model_record.CS.record_read raw) /\
          (exists cipher. WS.parse_record raw == Some (T.Application_data, cipher, B.length raw))))
      (ensures L.content_type_matches wire (fragment_type wire) /\
        buffered_message st.CS.cs_model.CS.model_record.CS.record_read input ==
        (match plaintext_message protected (Seq.index input 2 = 0x03uy)
          (if protected then T.Application_data else fragment_type wire)
          {M.content_type=fragment_type wire; M.fragment=fragment} with
         | Some message -> Some (B.length raw, message)
         | None -> None) /\
        buffered_plaintext st.CS.cs_model.CS.model_record.CS.record_read input ==
         (if plaintext_allowed protected (Seq.index input 2 = 0x03uy)
               (if protected then T.Application_data else fragment_type wire)
               {M.content_type=fragment_type wire; M.fragment=fragment}
          then Some (B.length raw, protected,
            {M.content_type=fragment_type wire; M.fragment=fragment})
          else None))
  =
  Seq.lemma_eq_elim raw (Seq.slice input 0 (B.length raw));
  match WS.parse_record_wire raw with
  | Some (outer, cipher, _) ->
    RV.lemma_parse_record_wire_from_prefix input outer cipher (B.length raw);
    if protected then protected_plaintext_exact st raw wire fragment
    else (
      fragment_type_matches wire outer;
      Seq.lemma_eq_elim fragment cipher)
  | None -> ()
#pop-options

(* parse_tls_message is deterministic and content_type_matches is injective in
   the byte, so wire_parse_success pins a unique message. *)
let lemma_wire_parse_unique
  (content_type:U8.t) (fragment:B.bytes) (m1 m2:M.tls_message)
  : Lemma
    (requires
      CT.wire_parse_success content_type fragment m1 /\
      CT.wire_parse_success content_type fragment m2)
    (ensures m1 == m2)
=
  assert (exists ct1.
    L.content_type_matches content_type ct1 /\
    WS.parse_tls_message ct1 fragment == Some m1);
  assert (exists ct2.
    L.content_type_matches content_type ct2 /\
    WS.parse_tls_message ct2 fragment == Some m2);
  let ct1 =
    ID.indefinite_description_ghost T.content_type
      (fun ct -> L.content_type_matches content_type ct /\
              WS.parse_tls_message ct fragment == Some m1) in
  let ct2 =
    ID.indefinite_description_ghost T.content_type
      (fun ct -> L.content_type_matches content_type ct /\
              WS.parse_tls_message ct fragment == Some m2) in
  lemma_content_type_matches_injective content_type ct1 ct2

(* The L-side classification of a received message agrees with the model's
   notion of "cleartext when received". *)
let l_is_received_cleartext (l:L.tls_message) : bool =
  match l with
  | L.LTlsHandshake (L.LClientHello _) -> true
  | L.LTlsHandshake (L.LServerHello _) -> true
  | L.LTlsHandshake L.LHelloRetryRequest -> true
  | L.LTlsChangeCipherSpec -> true
  | _ -> false

let l_is_client_hello (l:L.tls_message) : bool =
  match l with
  | L.LTlsHandshake (L.LClientHello _) -> true
  | _ -> false

// This lemma states that the local representation and spec representation agree
// on what constitutes "cleartext when received"
#push-options "--z3rlimit 10 --fuel 1 --ifuel 1"
let lemma_l_received_cleartext_matches
  (content_type:U8.t) (fragment:B.bytes) (l:L.tls_message) (m:M.tls_message)
  : Lemma
    (requires CT.parsed_message_wire_success_for content_type fragment l m)
    (ensures CS.network_message_is_cleartext CL.Received m == l_is_received_cleartext l)
= ()
#pop-options

(* The outer record content type must agree with the message's own content type
   for the cleartext-raw relation to hold. *)
let cleartext_outer_ct_ok (outer_ct:T.content_type) (m:M.tls_message) : prop =
  match m with
  | M.TlsHandshake (M.ClientHello _) -> outer_ct == T.Handshake
  | M.TlsHandshake (M.ServerHello _) -> outer_ct == T.Handshake
  | M.TlsHandshake M.HelloRetryRequest -> outer_ct == T.Handshake
  | M.TlsChangeCipherSpec -> outer_ct == T.Change_cipher_spec
  | _ -> True

(* Runtime-decidable gate on the L-level message and the outer content-type
   byte that the decoder checks before accepting a cleartext record. *)
let cleartext_consistent (content_type:U8.t) (l:L.tls_message) : bool =
  match l with
  | L.LTlsHandshake (L.LClientHello _) -> U8.eq content_type 0x16uy
  | L.LTlsHandshake (L.LServerHello _) -> U8.eq content_type 0x16uy
  | L.LTlsHandshake L.LHelloRetryRequest -> U8.eq content_type 0x16uy
  | L.LTlsChangeCipherSpec -> U8.eq content_type 0x14uy
  | _ -> false

#push-options "--z3rlimit 10 --fuel 2 --ifuel 1"
let lemma_message_allowed_exact
  (protected canonical:bool) (outer:T.content_type)
  (content_type:U8.t) (fragment:B.bytes) (l:L.tls_message) (m:M.tls_message)
  : Lemma
      (requires CT.parsed_message_wire_success_for content_type fragment l m /\
        (not protected ==> L.content_type_matches content_type outer))
      (ensures WS.parse_tls_message (fragment_type content_type) fragment == Some m /\
        message_allowed protected canonical outer m ==
        (if protected then not (l_is_received_cleartext l)
         else cleartext_consistent content_type l && (canonical || l_is_client_hello l)))
  =
  let ct = ID.indefinite_description_ghost T.content_type
    (fun ct -> L.content_type_matches content_type ct /\
      WS.parse_tls_message ct fragment == Some m) in
  fragment_type_matches content_type ct
#pop-options

let lemma_cleartext_consistent_implies
  (content_type:U8.t) (outer_ct:T.content_type)
  (fragment:B.bytes) (l:L.tls_message) (m:M.tls_message)
  : Lemma
    (requires
      CT.parsed_message_wire_success_for content_type fragment l m /\
      L.content_type_matches content_type outer_ct /\
      cleartext_consistent content_type l)
    (ensures l_is_received_cleartext l /\ cleartext_outer_ct_ok outer_ct m)
= ()

let received_cleartext_record_compatible
  (raw:B.bytes) (outer_ct:T.content_type) (fragment:B.bytes) (m:M.tls_message)
  : prop =
  WS.parse_record raw == Some (outer_ct, fragment, B.length raw) \/
  (match m with
  | M.TlsHandshake (M.ClientHello _) -> True
  | _ -> False)

let lemma_l_client_hello_compatible
  (raw:B.bytes) (outer_ct:T.content_type) (fragment:B.bytes)
  (content_type:U8.t) (l:L.tls_message) (m:M.tls_message)
  : Lemma
    (requires
      CT.parsed_message_wire_success_for content_type fragment l m /\
      l_is_client_hello l)
    (ensures received_cleartext_record_compatible raw outer_ct fragment m)
=
  match l, m with
  | L.LTlsHandshake (L.LClientHello _), M.TlsHandshake (M.ClientHello _) -> ()
  | _, _ -> assert False

let lemma_parse_record_full_eq_serialize
  (raw:B.bytes) (outer_ct:T.content_type) (fragment:B.bytes)
  : Lemma
   (requires WS.parse_record raw == Some (outer_ct, fragment, B.length raw))
   (ensures Seq.equal raw (WS.serialize_record outer_ct fragment))
=
  WS.lemma_parse_record_serializes raw;
  assert (Seq.equal
   (WS.serialize_record outer_ct fragment)
   (Seq.slice raw 0 (B.length raw)));
  assert (B.length (Seq.slice raw 0 (B.length raw)) == B.length raw);
  assert (forall (i:nat{i < B.length raw}).
   Seq.index raw i == Seq.index (Seq.slice raw 0 (B.length raw)) i);
  Seq.lemma_eq_intro raw (Seq.slice raw 0 (B.length raw));
  Seq.lemma_eq_elim raw (Seq.slice raw 0 (B.length raw));
  Seq.lemma_eq_elim
   (WS.serialize_record outer_ct fragment)
   (Seq.slice raw 0 (B.length raw));
  Seq.lemma_eq_intro raw (WS.serialize_record outer_ct fragment)

(* From an exact outer-record parse and the wire-success round trip, recover the
   model's received-cleartext raw relation. *)
#push-options "--z3rlimit 50 --fuel 2 --ifuel 2"
let lemma_cleartext_tls_message_raw_of_parse
  (content_type:U8.t) (outer_ct:T.content_type)
  (fragment:B.bytes) (raw:B.bytes)
  (l:L.tls_message) (m:M.tls_message)
  : Lemma
    (requires
      WS.parse_record_wire raw == Some (outer_ct, fragment, B.length raw) /\
      received_cleartext_record_compatible raw outer_ct fragment m /\
      L.content_type_matches content_type outer_ct /\
      CT.parsed_message_wire_success_for content_type fragment l m /\
      CS.network_message_is_cleartext CL.Received m /\
      cleartext_outer_ct_ok outer_ct m)
    (ensures CS.received_cleartext_tls_message_raw m raw)
=
  match m with
  | M.TlsHandshake (M.ServerHello sh) ->
    assert (outer_ct == T.Handshake);
    assert (WS.parse_record raw == Some (outer_ct, fragment, B.length raw));
    lemma_parse_record_full_eq_serialize raw outer_ct fragment;
    assert (Seq.equal fragment (WS.serialize_handshake (M.ServerHello sh)));
    Seq.lemma_eq_elim fragment (WS.serialize_handshake (M.ServerHello sh));
    RV.lemma_serialize_tls_message_handshake (M.ServerHello sh);
    assert (CS.serialized_cleartext_tls_message m ==
      WS.serialize_record T.Handshake (WS.serialize_handshake (M.ServerHello sh)));
    assert (CS.serialized_cleartext_tls_message m ==
      WS.serialize_record outer_ct fragment);
    Seq.lemma_eq_intro raw (CS.serialized_cleartext_tls_message m)
  | M.TlsHandshake M.HelloRetryRequest ->
    assert (outer_ct == T.Handshake);
    assert (WS.parse_record raw == Some (outer_ct, fragment, B.length raw));
    CSL.lemma_parse_record_full_raw_records_exactly raw outer_ct fragment
  | M.TlsChangeCipherSpec ->
    assert (outer_ct == T.Change_cipher_spec);
    assert (WS.parse_record raw == Some (outer_ct, fragment, B.length raw));
    lemma_parse_record_full_eq_serialize raw outer_ct fragment;
    assert (CT.wire_parse_success content_type fragment m);
    assert (exists ct.
      L.content_type_matches content_type ct /\
      WS.parse_tls_message ct fragment == Some m);
    let ct =
      ID.indefinite_description_ghost T.content_type
        (fun ct -> L.content_type_matches content_type ct /\
                   WS.parse_tls_message ct fragment == Some m) in
    lemma_content_type_matches_injective content_type ct outer_ct;
    assert (ct == T.Change_cipher_spec);
    RV.lemma_parse_tls_message_change_cipher_spec fragment;
    Seq.lemma_eq_elim fragment (snd (WS.serialize_tls_message M.TlsChangeCipherSpec));
    RV.lemma_serialize_tls_message_change_cipher_spec ();
    assert (CS.serialized_cleartext_tls_message m ==
      WS.serialize_record outer_ct fragment);
    Seq.lemma_eq_intro raw (CS.serialized_cleartext_tls_message m)
  | M.TlsHandshake (M.ClientHello ch) ->
    assert (outer_ct == T.Handshake);
    assert (CT.wire_parse_success content_type fragment m);
    assert (exists ct.
      L.content_type_matches content_type ct /\
      WS.parse_tls_message ct fragment == Some m);
    let ct =
      ID.indefinite_description_ghost T.content_type
        (fun ct -> L.content_type_matches content_type ct /\
                   WS.parse_tls_message ct fragment == Some m) in
    lemma_content_type_matches_injective content_type ct outer_ct;
    assert (ct == T.Handshake);
    assert (WS.parse_tls_message T.Handshake fragment == Some m)
  | _ -> ()
#pop-options
(* decoder_fragment_relation, cleartext (non-ApplicationData outer) branch. *)
let lemma_mk_cleartext_decoder_fragment_relation
  (st0:CS.connection_state) (content_type:U8.t) (outer_ct:T.content_type)
  (fragment:B.bytes) (raw:B.bytes)
  : Lemma
    (requires
      WS.parse_record_wire raw == Some (outer_ct, fragment, B.length raw) /\
      ~(outer_ct == T.Application_data) /\
      L.content_type_matches content_type outer_ct)
    (ensures CT.decoder_fragment_relation st0 content_type fragment raw)
=
  ()

(* network_input_wf for a successfully-parsed received cleartext message. *)
let lemma_mk_cleartext_network_input_wf
  (st0:CS.connection_state) (content_type:U8.t) (outer_ct:T.content_type)
  (fragment:B.bytes) (raw:B.bytes)
  (l:L.tls_message) (m:M.tls_message)
  : Lemma
    (requires
      WS.parse_record_wire raw == Some (outer_ct, fragment, B.length raw) /\
      received_cleartext_record_compatible raw outer_ct fragment m /\
      ~(outer_ct == T.Application_data) /\
      L.content_type_matches content_type outer_ct /\
      CT.parsed_message_wire_success_for content_type fragment l m /\
      l_is_received_cleartext l /\
      cleartext_outer_ct_ok outer_ct m)
    (ensures CT.network_input_wf st0 content_type fragment raw)
=
  WS.lemma_parse_record_implies_parse_record_wire raw;
  lemma_mk_cleartext_decoder_fragment_relation st0 content_type outer_ct fragment raw;
  introduce forall msg.
    CT.wire_parse_success content_type fragment msg ==>
    CT.received_tls_raw_delta_legal st0 msg raw
  with introduce _ ==> _
  with (
    lemma_wire_parse_unique content_type fragment msg m;
    lemma_l_received_cleartext_matches content_type fragment l m;
    lemma_cleartext_tls_message_raw_of_parse content_type outer_ct fragment raw l m
  )

(* As above, but the caller supplies the runtime-decidable [cleartext_consistent]
   gate instead of the ghost message-shape facts. *)
let lemma_mk_cleartext_network_input_wf_consistent
  (st0:CS.connection_state) (content_type:U8.t) (outer_ct:T.content_type)
  (fragment:B.bytes) (raw:B.bytes)
  (l:L.tls_message) (m:M.tls_message)
  : Lemma
    (requires
      WS.parse_record_wire raw == Some (outer_ct, fragment, B.length raw) /\
      received_cleartext_record_compatible raw outer_ct fragment m /\
      ~(outer_ct == T.Application_data) /\
      L.content_type_matches content_type outer_ct /\
      CT.parsed_message_wire_success_for content_type fragment l m /\
      cleartext_consistent content_type l)
    (ensures CT.network_input_wf st0 content_type fragment raw)
=
  lemma_cleartext_consistent_implies content_type outer_ct fragment l m;
  lemma_mk_cleartext_network_input_wf st0 content_type outer_ct fragment raw l m

(* network_input_wf for a cleartext record whose fragment fails to parse. *)
let lemma_mk_cleartext_network_input_wf_none
  (st0:CS.connection_state) (content_type:U8.t) (outer_ct:T.content_type)
  (fragment:B.bytes) (raw:B.bytes)
  : Lemma
    (requires
      WS.parse_record_wire raw == Some (outer_ct, fragment, B.length raw) /\
      ~(outer_ct == T.Application_data) /\
      L.content_type_matches content_type outer_ct /\
      CT.wire_parse_failure content_type fragment)
    (ensures CT.network_input_wf st0 content_type fragment raw)
=
  lemma_mk_cleartext_decoder_fragment_relation st0 content_type outer_ct fragment raw;
  introduce forall msg.
    CT.wire_parse_success content_type fragment msg ==>
    CT.received_tls_raw_delta_legal st0 msg raw
  with introduce _ ==> _
  with (
    assert (exists ct.
      L.content_type_matches content_type ct /\
      WS.parse_tls_message ct fragment == Some msg);
    let ct =
      ID.indefinite_description_ghost T.content_type
        (fun ct -> L.content_type_matches content_type ct /\
                WS.parse_tls_message ct fragment == Some msg) in
    assert (WS.parse_tls_message ct fragment == None)
  )

(* Construct protected_decoder_fragment_relation from the open-record and inner
   plaintext facts the decoder establishes after decryption. *)
let lemma_mk_protected_decoder_fragment_relation
  (st0:CS.connection_state) (content_type:U8.t) (fragment:B.bytes) (raw:B.bytes)
  (outer_fragment:B.bytes) (opened:B.bytes) (plaintext:M.plaintext)
  : Lemma
    (requires
      WS.parse_record raw == Some (T.Application_data, outer_fragment, B.length raw) /\
      (exists read_state'.
        R.open_record
          st0.CS.cs_model.CS.model_record.CS.record_read
          (CT.record_header_aad raw)
          outer_fragment == Some (opened, read_state')) /\
      WS.parse_plaintext opened == Some plaintext /\
      L.content_type_matches content_type plaintext.M.content_type /\
      Seq.equal fragment plaintext.M.fragment)
    (ensures CT.protected_decoder_fragment_relation st0 content_type fragment raw)
=
  WS.lemma_parse_record_implies_parse_record_wire raw

(* network_input_wf for a successfully-parsed received protected message. *)
let lemma_mk_protected_network_input_wf
  (st0:CS.connection_state) (content_type:U8.t) (fragment:B.bytes) (raw:B.bytes)
  (outer_fragment:B.bytes) (l:L.tls_message) (m:M.tls_message)
  : Lemma
    (requires
      WS.parse_record raw == Some (T.Application_data, outer_fragment, B.length raw) /\
      CT.protected_decoder_fragment_relation st0 content_type fragment raw /\
      CT.parsed_message_wire_success_for content_type fragment l m /\
      ~(l_is_received_cleartext l))
    (ensures CT.network_input_wf st0 content_type fragment raw)
=
  assert (CT.decoder_fragment_relation st0 content_type fragment raw);
  introduce forall msg.
    CT.wire_parse_success content_type fragment msg ==>
    CT.received_tls_raw_delta_legal st0 msg raw
  with introduce _ ==> _
  with (
    lemma_wire_parse_unique content_type fragment msg m;
    lemma_l_received_cleartext_matches content_type fragment l m;
    CSL.lemma_parse_record_full_raw_records_exactly raw T.Application_data outer_fragment
  )

(* network_input_wf for a protected record whose inner plaintext fails to parse. *)
let lemma_mk_protected_network_input_wf_none
  (st0:CS.connection_state) (content_type:U8.t) (fragment:B.bytes) (raw:B.bytes)
  : Lemma
    (requires
      CT.protected_decoder_fragment_relation st0 content_type fragment raw /\
      CT.wire_parse_failure content_type fragment)
    (ensures CT.network_input_wf st0 content_type fragment raw)
=
  assert (CT.decoder_fragment_relation st0 content_type fragment raw);
  introduce forall msg.
    CT.wire_parse_success content_type fragment msg ==>
    CT.received_tls_raw_delta_legal st0 msg raw
  with introduce _ ==> _
  with (
    assert (exists ct.
      L.content_type_matches content_type ct /\
      WS.parse_tls_message ct fragment == Some msg);
    let ct =
      ID.indefinite_description_ghost T.content_type
        (fun ct -> L.content_type_matches content_type ct /\
                WS.parse_tls_message ct fragment == Some msg) in
    assert (WS.parse_tls_message ct fragment == None)
  )

(* For [decode_network_buffer]: establish [WS.parse_record] on the consumed
   record prefix [prefix == Seq.slice raw 0 (5 + flen)] from the header bytes
   validated on the full input buffer [raw].  The five header indices of the
   prefix coincide with those of [raw] (it is a length-(5+flen) prefix), so the
   header lemma applies and the prefix is consumed exactly. *)
let lemma_parse_record_buffer_prefix
  (raw:B.bytes) (prefix:B.bytes) (flen:nat)
  : Lemma
    (requires
      flen <= 16640 /\
      5 + flen <= B.length raw /\
      B.length prefix == 5 + flen /\
      prefix == Seq.slice raw 0 (5 + flen) /\
      (let b0 = U8.v (Seq.index raw 0) in
       b0 = 0x14 \/ b0 = 0x15 \/ b0 = 0x16 \/ b0 = 0x17) /\
      U8.v (Seq.index raw 1) = 0x03 /\
      U8.v (Seq.index raw 2) = 0x03 /\
      U8.v (Seq.index raw 3) * 256 + U8.v (Seq.index raw 4) == flen)
    (ensures
      (match WS.parse_record prefix with
       | None -> False
       | Some (ct, frag, consumed) ->
         consumed == 5 + flen /\
         Seq.equal frag (Seq.slice prefix 5 (5 + flen)) /\
         (U8.v (Seq.index raw 0) = 0x14 ==> ct == T.Change_cipher_spec) /\
         (U8.v (Seq.index raw 0) = 0x15 ==> ct == T.Alert) /\
         (U8.v (Seq.index raw 0) = 0x16 ==> ct == T.Handshake) /\
         (U8.v (Seq.index raw 0) = 0x17 ==> ct == T.Application_data)))
=
  Seq.lemma_index_slice raw 0 (5 + flen) 0;
  Seq.lemma_index_slice raw 0 (5 + flen) 1;
  Seq.lemma_index_slice raw 0 (5 + flen) 2;
  Seq.lemma_index_slice raw 0 (5 + flen) 3;
  Seq.lemma_index_slice raw 0 (5 + flen) 4;
  RV.lemma_parse_record_from_header prefix

let lemma_parse_record_wire_buffer_prefix
  (raw:B.bytes) (prefix:B.bytes) (flen:nat)
  : Lemma
    (requires
      flen <= 16640 /\
      5 + flen <= B.length raw /\
      B.length prefix == 5 + flen /\
      prefix == Seq.slice raw 0 (5 + flen) /\
      (let b0 = U8.v (Seq.index raw 0) in
       b0 = 0x14 \/ b0 = 0x15 \/ b0 = 0x16 \/ b0 = 0x17) /\
      U8.v (Seq.index raw 1) = 0x03 /\
      (let b0 = U8.v (Seq.index raw 0) in
       U8.v (Seq.index raw 2) = 0x03 \/
       (b0 = 0x16 /\ U8.v (Seq.index raw 2) = 0x01)) /\
      U8.v (Seq.index raw 3) * 256 + U8.v (Seq.index raw 4) == flen)
    (ensures
      (match WS.parse_record_wire prefix with
       | None -> False
       | Some (ct, frag, consumed) ->
         consumed == 5 + flen /\
         Seq.equal frag (Seq.slice prefix 5 (5 + flen)) /\
         (U8.v (Seq.index raw 0) = 0x14 ==> ct == T.Change_cipher_spec) /\
         (U8.v (Seq.index raw 0) = 0x15 ==> ct == T.Alert) /\
         (U8.v (Seq.index raw 0) = 0x16 ==> ct == T.Handshake) /\
         (U8.v (Seq.index raw 0) = 0x17 ==> ct == T.Application_data)))
=
  Seq.lemma_index_slice raw 0 (5 + flen) 0;
  Seq.lemma_index_slice raw 0 (5 + flen) 1;
  Seq.lemma_index_slice raw 0 (5 + flen) 2;
  Seq.lemma_index_slice raw 0 (5 + flen) 3;
  Seq.lemma_index_slice raw 0 (5 + flen) 4;
  if U8.v (Seq.index raw 2) == 0x03 then (
    lemma_parse_record_buffer_prefix raw prefix flen;
    WS.lemma_parse_record_implies_parse_record_wire prefix
  ) else (
    RV.lemma_parse_record_wire_from_header prefix
  )
