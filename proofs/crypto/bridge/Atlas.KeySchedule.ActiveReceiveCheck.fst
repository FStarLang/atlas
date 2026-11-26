module Atlas.KeySchedule.ActiveReceiveCheck

module I = Atlas.KeySchedule.ClientInput
module G = Atlas.KeySchedule.ActiveFragment
module A = Atlas.KeySchedule.ActiveDirect
module Rd = Atlas.KeySchedule.ActiveClientRecord
module F = Atlas.KeySchedule.Finished
module E = Atlas.KeySchedule.Encoding
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module MAC = Atlas.KeySchedule.ActiveFinished
module K = TLS13.Keys
module C = TLS13.Crypto.Spec
module M = TLS13.Messages
module CS = TLS13.Spec.StateMachine
module CT = TLS13.Impl.Client.Types
module DR = TLS13.Impl.Client.DrainReplay
module Client = TLS13.Impl.Client
module B = TLS13.Bytes
module L = FStar.List.Tot

noeq type decision (a:Type0) =
  | Done : a -> decision a
  | Check : MAC.word -> (bool -> a) -> decision a

let map (#a #b:Type0) (d:decision a) (f:a -> b) = match d with
  | Done v -> Done (f v)
  | Check tag next -> Check tag (fun ok -> f (next ok))

let eval (#a:Type0) (d:decision a) (test:MAC.word -> bool) : a =
  match d with | Done v -> v | Check tag next -> next (test tag)

let gate (meta:I.metadata) (seq len:nat) (msg:M.handshake_msg) (n:nat) : decision bool =
  if not (I.structurally_ready meta seq len msg n) then Done false else
  match msg with | M.Finished tag -> Check tag (fun ok -> ok) | _ -> Done true

let verified (mac:MAC.mac) (key:MAC.word) (digest:MAC.word) (tag:MAC.word) = mac key digest = tag

let lookup (meta:I.metadata) (seq len:nat) (test:MAC.word -> bool) : G.ready =
  fun m n -> eval (gate meta seq len m n) test

let agrees (st:CS.connection_state) (hash:Hash.hash{Hash.realizes hash}) (mac:MAC.mac{MAC.realizes mac})
  (s:C.secret)
  : Lemma (requires (let hs = st.cs_model.model_handshake in B.length hs.hs_transcript <= Atlas.KeySchedule.ActiveTranscriptBounds.limit /\
    (match hs.hs_keys.ks_server_handshake_traffic with | Some t -> t.traffic_secret == s | None -> True)))
    (ensures (let hs = st.cs_model.model_handshake in
      let test = verified mac (K.finished_key s) (hash hs.hs_transcript) in
      G.agrees st (lookup (I.structural st) st.cs_model.model_record.record_read.seq (B.length hs.hs_transcript) test))) =
  let t = st.cs_model.model_handshake.hs_transcript in let seq = st.cs_model.model_record.record_read.seq in
  let f = F.concrete (B.length t) in
  let one (m:M.handshake_msg) (n:nat) : Lemma (
    eval (gate (I.structural st) seq (B.length t) m n) (verified mac (K.finished_key s) (hash t)) <==>
      TLS13.Impl.Handle.Handshake.protected_receive_ready st m n) =
    I.guard (B.length t) f st s m n;
    match m with | M.Finished v ->
      F.wire_realizes v; F.check_finished (B.length t) f t s v;
      let expected = K.finished_verify_data s (C.sha256 t) in
      if FStar.Seq.equal v expected then FStar.Seq.lemma_eq_elim v expected
    | _ -> () in
  FStar.Classical.forall_intro (fun m -> FStar.Classical.forall_intro (one m))

let direct (meta:I.metadata) (seq len:nat) (sh:nat -> bool) (parsed:option M.tls_message) (n:nat) =
  match parsed with
  | Some (M.TlsHandshake (M.Finished tag)) ->
    map (gate meta seq len (M.Finished tag) n) (fun ok -> if ok then CT.StepOk else CT.IllegalTransition)
  | _ -> Done (A.status meta (I.structurally_ready meta seq len) sh parsed n)

let drain (p:G.parser) (meta:I.metadata) (seq len:nat) (b:G.buffer) : decision G.attempt =
  if b.parsed >= B.length b.bytes then Done G.Empty else
  let rem = G.leftover b in if B.length rem > 16640 then Done G.Incomplete else
  match (p rem).prefix with
  | None -> Done G.Incomplete
  | Some (m,n) -> if M.Certificate? m || M.CertificateVerify? m || M.Finished? m then
      map (gate meta seq len m n) (fun ok -> if ok then G.Deliver m n else G.Blocked)
    else Done G.Blocked

let direct_exact (meta:I.metadata) (seq len:nat) (sh:nat -> bool) (parsed:option M.tls_message)
  (n:nat) (test:MAC.word -> bool) : Lemma (
  eval (direct meta seq len sh parsed n) test ==
    A.status meta (fun m k -> eval (gate meta seq len m k) test) sh parsed n) =
  match parsed with
  | Some (M.TlsHandshake m) -> (match m with | M.Finished _ | M.EncryptedExtensions _ | M.Certificate _
    | M.CertificateVerify _ | M.HelloRetryRequest | M.ServerHello _ | M.ClientHello _ -> ())
  | _ -> ()

// Partial-record head dispatch never selects Finished. It can decide whether
// to buffer before a MAC query (even when the prefix parses as Finished).
let choose_exact (f:Rd.opener) (meta:I.metadata) (seq len:nat) (b:G.buffer)
  (wire:TLS.Types.bytes) (test:MAC.word -> bool) : Lemma (
  Rd.choose f (I.structurally_ready meta seq len) meta seq b wire ==
    Rd.choose f (lookup meta seq len test) meta seq b wire) =
  match f wire with
  | None -> ()
  | Some (_,_,_,info,_) -> (match info.prefix with
    | Some (m,_) -> (match m with | M.Finished _ | M.EncryptedExtensions _ | M.Certificate _
      | M.CertificateVerify _ | M.HelloRetryRequest | M.ServerHello _ | M.ClientHello _ -> ())
    | None -> ())

let drain_exact (p:G.parser) (meta:I.metadata) (seq len:nat) (b:G.buffer) (test:MAC.word -> bool)
  : Lemma (eval (drain p meta seq len b) test == G.drain p (lookup meta seq len test) b) =
  if b.parsed < B.length b.bytes && B.length (G.leftover b) <= 16640 then
    match (p (G.leftover b)).prefix with | None -> () | Some (m,n) ->
      (match gate meta seq len m n with | Done _ | Check _ _ -> ())

let receive (meta:I.metadata) (seq len:nat) (sh:nat -> bool) (how:Rd.decision)
  : decision (CT.client_status & nat) = match how with
  | Rd.Short -> Done (CT.NeedMoreInput,0)
  | Rd.Malformed -> Done (CT.DecodeError,0)
  | Rd.Handled n _ _ -> Done (CT.StepOk,n)
  | Rd.Direct n pt parsed ->
    map (direct meta seq len sh parsed (B.length pt.fragment)) (fun s -> s,(A.consumed s n <: nat))

let receive_exact (meta:I.metadata) (seq len:nat) (sh:nat -> bool) (how:Rd.decision)
  (test:MAC.word -> bool) : Lemma (eval (receive meta seq len sh how) test ==
    Rd.outcome meta (lookup meta seq len test) sh how) =
  match how with
  | Rd.Direct _ pt parsed -> direct_exact meta seq len sh parsed (B.length pt.fragment) test;
    (match direct meta seq len sh parsed (B.length pt.fragment) with | Done _ | Check _ _ -> ())
  | _ -> ()

let state_gate (st:CS.connection_state) (test:MAC.word -> bool) : GTot G.ready =
  lookup (I.structural st) st.cs_model.model_record.record_read.seq
    (B.length st.cs_model.model_handshake.hs_transcript) test

let native_receive (limit:nat) (before mid:CS.connection_state)
  (f:Rd.opener{Rd.opens limit before.cs_model.model_record.record_read f})
  (resp:CT.client_buffer_response) (input:B.bytes{B.length input <= limit}) (onw nw oa app:B.bytes)
  (test:MAC.word -> bool)
  : Lemma (requires TLS13.Impl.Client.HandshakeSideInput.active before /\
    TLS13.Impl.Client.coalesced_execution before mid resp input onw nw oa app /\
    G.agrees before (state_gate before test))
    (ensures (let meta = I.structural before in let seq = before.cs_model.model_record.record_read.seq in
      let len = B.length before.cs_model.model_handshake.hs_transcript in
      let how = Rd.choose f (I.structurally_ready meta seq len) meta seq (G.project before.cs_model) (E.from_bytes input) in
      eval (receive meta seq len (A.hello before) how) test == (resp.response.status,FStar.SizeT.v resp.consumed_len) /\
      Rd.advance before (state_gate before test) input how == Some mid)) =
  let meta = I.structural before in let seq = before.cs_model.model_record.record_read.seq in
  let len = B.length before.cs_model.model_handshake.hs_transcript in
  let b = G.project before.cs_model in let wire = E.from_bytes input in
  choose_exact f meta seq len b wire test;
  let how = Rd.choose f (I.structurally_ready meta seq len) meta seq b wire in
  Rd.exact limit before mid f (state_gate before test) resp input onw nw oa app;
  Rd.advances before mid resp input onw nw oa app (state_gate before test) how;
  receive_exact meta seq len (A.hello before) how test

let native_drain (p:G.parser{G.parses 16640 p}) (before after:CS.connection_state)
  (resp:option CT.client_response) (test:MAC.word -> bool)
  : Lemma (requires G.agrees before (state_gate before test) /\
      TLS13.Impl.Client.DrainReplay.operation before after resp)
    (ensures (let b = G.project before.cs_model in let a = eval (drain p (I.structural before)
      before.cs_model.model_record.record_read.seq (B.length before.cs_model.model_handshake.hs_transcript) b) test in
      G.drain_status a == (match resp with | None -> None | Some r -> Some r.status) /\
      G.project after.cs_model == G.residual b a /\
      (match a with | G.Deliver m n -> CT.legal_delta before after (CS.ConnProtectedHandshake
        (TLS13.Impl.Client.pending_step before m n)) B.empty B.empty | _ -> after == before))) =
  drain_exact p (I.structural before) before.cs_model.model_record.record_read.seq
    (B.length before.cs_model.model_handshake.hs_transcript) (G.project before.cs_model) test;
  G.drain_exact before after resp p (state_gate before test)

let asked (#a:Type0) (d:decision a) : option MAC.word =
  match d with | Done _ -> None | Check tag _ -> Some tag

let total_agreement (st:CS.connection_state) (hash:Hash.hash{Hash.realizes hash}) (mac:MAC.mac{MAC.realizes mac})
  (s:C.secret)
  : Lemma (requires (match st.cs_model.model_handshake.hs_keys.ks_server_handshake_traffic with
      | Some t -> t.traffic_secret == s | None -> True))
    (ensures G.agrees st (state_gate st (verified mac (K.finished_key s)
      (Hash.digest hash st.cs_model.model_handshake.hs_transcript)))) =
  let t = st.cs_model.model_handshake.hs_transcript in
  if B.length t <= Atlas.KeySchedule.ActiveTranscriptBounds.limit then agrees st hash mac s else
  let test = verified mac (K.finished_key s) (Hash.digest hash t) in
  let one (m:M.handshake_msg) (n:nat) : Lemma (state_gate st test m n <==>
      TLS13.Impl.Handle.Handshake.protected_receive_ready st m n) =
    match m with | M.Finished _ | M.Certificate _ | M.CertificateVerify _ | M.EncryptedExtensions _
      | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest -> () in
  FStar.Classical.forall_intro (fun m -> FStar.Classical.forall_intro (one m))

let query_lengths (p:G.parser) (meta:I.metadata) (seq len:nat) (sh:nat -> bool) (how:Rd.decision) (b:G.buffer)
  : Lemma (Some? (asked (receive meta seq len sh how)) \/ Some? (asked (drain p meta seq len b)) ==>
    len + 36 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len) =
  if len + 36 > TLS13.Impl.ConnectionState.Bounds.max_transcript_len then (
    (match how with | Rd.Direct _ _ (Some (M.TlsHandshake (M.Finished _))) -> ()
     | Rd.Direct _ _ (Some (M.TlsHandshake m)) -> (match m with | M.Finished _ | M.Certificate _ | M.CertificateVerify _
       | M.EncryptedExtensions _ | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest -> ())
     | Rd.Direct _ _ _ | Rd.Short | Rd.Malformed | Rd.Handled _ _ _ -> ());
    if b.parsed < B.length b.bytes && B.length (G.leftover b) <= 16640 then
      match (p (G.leftover b)).prefix with
      | Some (m,_) -> (match m with | M.Finished _ | M.Certificate _ | M.CertificateVerify _
        | M.EncryptedExtensions _ | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest -> ())
      | None -> ())

let direct_finished (meta:I.metadata) (seq len:nat) (sh:nat -> bool) (n:nat)
  (pt:M.plaintext) (tag:MAC.word) (test:MAC.word -> bool)
  : Lemma (let d = receive meta seq len sh (Rd.Direct n pt (Some (M.TlsHandshake (M.Finished tag)))) in
    fst (eval d test) == CT.StepOk ==> asked d == Some tag /\ test tag) = ()

let drained_finished (p:G.parser) (meta:I.metadata) (seq len:nat) (b:G.buffer)
  (tag:MAC.word) (n:nat) (test:MAC.word -> bool)
  : Lemma (let d = drain p meta seq len b in
    eval d test == G.Deliver (M.Finished tag) n ==> asked d == Some tag /\ test tag) =
  if b.parsed < B.length b.bytes && B.length (G.leftover b) <= 16640 then
    match (p (G.leftover b)).prefix with
    | Some (m,k) -> (match m with | M.Finished _ | M.Certificate _ | M.CertificateVerify _
      | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest | M.EncryptedExtensions _ -> ())
    | None -> ()

let pending (p:G.parser) (st:CS.connection_state) =
  drain p (I.structural st) st.cs_model.model_record.record_read.seq
    (B.length st.cs_model.model_handshake.hs_transcript) (G.project st.cs_model)

private let terminal_no_query (p:G.parser) (st:CS.connection_state)
  : Lemma (requires DR.blocked st) (ensures asked (pending p st) == None) =
  let b = G.project st.cs_model in
  if b.parsed < B.length b.bytes && B.length (G.leftover b) <= 16640 then
    match (p (G.leftover b)).prefix with
    | Some (m,_) -> (match m with | M.Finished _ | M.Certificate _ | M.CertificateVerify _
      | M.EncryptedExtensions _ | M.ClientHello _ | M.ServerHello _ | M.HelloRetryRequest -> ())
    | None -> ()

let charge (#a:Type0) (d:decision a) : nat = if Some? (asked d) then 1 else 0

let receipt_cost (p:G.parser) (calls:nat) (before after:CS.connection_state) (quiet:bool)
  (result:option CT.client_response)
  : Lemma (requires DR.receipt calls before after quiet result)
    (ensures (if calls = 1 then charge (pending p before)
      else charge (pending p before) + charge (pending p after)) <= 1) =
  if calls <> 1 then (
    eliminate exists r. DR.operation before after (Some r) /\ r.CT.status == CT.StepOk with (
      match Client.pending_prefix before with
      | None -> false_elim ()
      | Some (m,n) -> DR.step_blocks before after r m n);
    terminal_no_query p after)

