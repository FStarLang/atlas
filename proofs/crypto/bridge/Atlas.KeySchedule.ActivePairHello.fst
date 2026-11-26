module Atlas.KeySchedule.ActivePairHello

module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Send = TLS13.Impl.Server.Send
module B = TLS13.Bytes
module M = TLS13.Messages
module Wire = TLS13.Wire.Spec
module C = TLS13.Crypto.Spec
module CL = TLS13.ConnectionLog
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module X = Atlas.KeySchedule.X25519
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveServerClock
module W = TLS13.Impl.Server.Driver.BufferedWorkflow
module Enc = Atlas.KeySchedule.Encoding
module Fin = Atlas.KeySchedule.Finite
module L = FStar.List.Tot
module Seq = FStar.Seq

type header = { prior:B.bytes; session_id:B.bytes; suite:TLS13.Types.cipher_suite }
let header_of (st:CS.connection_state) : GTot header =
  {prior=st.cs_model.model_handshake.hs_transcript; session_id=CM.stored_client_hello_session_id st; suite=CM.server_selected_suite st}

type result = { transcript:B.bytes; wire:B.bytes }
let produce (v:header) (random pk:C.secret) : GTot result =
  let msg = M.ServerHello (Send.mk_server_hello_witness (CM.named_group_of_kex_group C.KexX25519) random pk v.session_id v.suite) in
  {transcript=B.append v.prior (Wire.serialize_handshake msg); wire=CS.serialized_cleartext_tls_message (M.TlsHandshake msg)}

let bytes (out:result) (cap:nat) = Seq.slice out.wire 0 (min cap (B.length out.wire))
let status (out:result) (cap:nat) (fuel:pos) =
  if cap < B.length out.wire || fuel = 1 then N.Failure else N.Running

let classical (st:CS.connection_state) (x:C.x25519_private) =
  Some? st.cs_model.model_config.config_server /\ (match st.cs_model.model_handshake.hs_client_hello with
   | Some ch -> CM.client_hello_kex_group_for ch == C.KexX25519 /\
     CS.client_hello_kex ch C.KexX25519 == Some (C.x25519_public_from_private x)
   | _ -> False)

let live_cursor (st:CS.connection_state) (v:B.bytes_of_len 128) (fuel:pos) (av cap:nat) :
  Lemma (ensures (match SH.quantum st v fuel av cap with
    | Some (pc,q) -> q.outcome == N.Running ==> fuel > 1 /\ pc == K.Tick (fuel-1)
    | None -> True)) =
  match SH.produce st v with | None -> () | Some (after,wire) ->
    if min cap (B.length wire) <> B.length wire || fuel = 1 then () else
    match after.cs_model.model_control with | CS.ControlApplicationData | CS.ControlFailed _ | _ -> ()

let peer_selected (st:CS.connection_state) (peer:C.x25519_public) =
  Some? st.cs_model.model_config.config_server /\ (match st.cs_model.model_handshake.hs_client_hello with
   | Some ch -> CM.client_hello_kex_group_for ch == C.KexX25519 /\
     CS.client_hello_kex ch C.KexX25519 == Some peer
   | _ -> False)

let accepted_peer (st:CS.connection_state) (peer:C.x25519_public) (f:X.functions{X.realizes f})
  (material:B.bytes_of_len 128) (cap available:nat) (fuel:pos) :
  Lemma (requires peer_selected st peer /\ Some? (f.shared (CL.raw_slice material 32 64) peer))
    (ensures (let r = CL.raw_slice material 0 32 in let pk = f.public (CL.raw_slice material 32 64) in
      let out = produce (header_of st) r pk in
      match SH.quantum st material fuel available cap with
      | Some (pc,q) -> q.local'.cs_model.model_handshake.hs_transcript == out.transcript /\
        q.emitted == bytes out cap /\ q.outcome == status out cap fuel /\ q.consumed == 0 /\
        q.draws == [(128,true)] /\ q.attempts == [] /\ q.milestones == [] /\
        (cap < B.length out.wire ==> pc == K.Stop W.HandshakeTransportFailed)
      | None -> False)) =
  let seed = CL.raw_slice material 32 64 in let ch = Some?.v st.cs_model.model_handshake.hs_client_hello in
  assert (Some? (C.x25519_shared seed peer));
  let Some sel = SH.selection st material in let selected = CM.selected_server_parameters_state st sel in
  let secret = Some?.v (C.x25519_shared seed peer) in
  let derived = CM.derived_shared_secret_state selected secret in
  assert (SH.derive st material == Some derived);
  assert (derived.cs_model.model_handshake.hs_client_hello == Some ch);
  assert (header_of derived == header_of st);
  assert (CM.stored_client_hello_kex_group derived == C.KexX25519);
  let v = header_of st in let r = CL.raw_slice material 0 32 in let pk = f.public seed in
  let sh = Send.mk_server_hello_witness (CM.named_group_of_kex_group C.KexX25519) r pk v.session_id v.suite in
  let out = produce v r pk in let sent = CM.sent_server_hello_state derived sh out.wire in
  assert (SH.produce st material == Some (sent,out.wire));
  assert (sent.cs_model.model_control == CS.ControlHandshaking CS.HsServerHelloSent);
  assert (sent.cs_model.model_handshake.hs_transcript == out.transcript)

let rejected_peer (st:CS.connection_state) (peer:C.x25519_public) (f:X.functions{X.realizes f})
  (material:B.bytes_of_len 128) (cap available:nat) (fuel:pos) :
  Lemma (requires peer_selected st peer /\ None? (f.shared (CL.raw_slice material 32 64) peer))
    (ensures SH.derive st material == None /\ SH.quantum st material fuel available cap == None) =
  assert (C.x25519_shared (CL.raw_slice material 32 64) peer == None)

let native (st:CS.connection_state) (x:C.x25519_private) (f:X.functions{X.realizes f})
  (material:B.bytes_of_len 128) (cap available:nat) (fuel:pos) :
  Lemma (requires classical st x)
    (ensures (let r = CL.raw_slice material 0 32 in let pk = f.public (CL.raw_slice material 32 64) in
      let out = produce (header_of st) r pk in
      match SH.quantum st material fuel available cap with
      | Some (pc,q) -> q.local'.cs_model.model_handshake.hs_transcript == out.transcript /\
        q.emitted == bytes out cap /\ q.outcome == status out cap fuel /\ q.consumed == 0 /\
        q.draws == [(128,true)] /\ q.attempts == [] /\ q.milestones == [] /\
        (cap < B.length out.wire ==> pc == K.Stop W.HandshakeTransportFailed)
      | None -> False)) =
  X.accepts f (CL.raw_slice material 32 64) x;
  accepted_peer st (f.public x) f material cap available fuel

// Only the bounded random and public-share inputs are tabulated. This
// realizes an ordinary game continuation, not a claim of efficient code.
let builder (v:header) : GTot (g:(C.secret -> C.secret -> Tot result){forall r pk. g r pk == produce v r pk}) =
  let empty = {wire=B.empty;transcript=B.empty} in
  let table = Fin.tabulate2 32 32 (fun r pk ->
    if L.length r = 32 && L.length pk = 32 then produce v (Enc.to_bytes r) (Enc.to_bytes pk) else empty) empty in
  let g (r pk:C.secret) = table (Enc.from_bytes r) (Enc.from_bytes pk) in
  let ok (r pk:C.secret) : Lemma (g r pk == produce v r pk) = Enc.bytes_inverse r; Enc.bytes_inverse pk in
  FStar.Classical.forall_intro_2 ok; g
