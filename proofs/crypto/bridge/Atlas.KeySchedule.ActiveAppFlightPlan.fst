module Atlas.KeySchedule.ActiveAppFlightPlan

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module C = TLS13.Crypto.Spec
module Sem = TLS13.Wire.Semantics
module M = TLS13.Messages
module Read = Atlas.KeySchedule.ActiveServerHelloRead
module T = Atlas.KeySchedule.ActiveServerHelloTransition
module ST = TLS13.Impl.Server.Types
module H = Atlas.KeySchedule.ActivePairHello
module F = Atlas.KeySchedule.ActiveClassicalFlight
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module G = Atlas.KeySchedule.ActivePairHelloGame
module Enc = Atlas.KeySchedule.Encoding

type flight = {
  ch:TLS13.Wire.Generated.ClientHello.clientHello;
  transcript:B.bytes;
  already_sent:bool
}

let aligned (v:flight) (st:CS.connection_state) =
  st.cs_model.model_handshake.hs_client_hello == Some v.ch /\
  st.cs_model.model_handshake.hs_transcript == v.transcript /\
  v.already_sent == Some? st.cs_model.model_handshake.hs_server_hello

module Bounds = TLS13.Impl.ConnectionState.Bounds
module Reader = Atlas.KeySchedule.ActiveServerHelloIngress
module FIFO = Atlas.KeySchedule.ActiveReadSchedule
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module W = TLS13.Impl.Server.Driver.BufferedWorkflow

type receiving = {prior:B.bytes; already_sent_before:bool; accepts_hello:bool}
let before (st:CS.connection_state) : receiving =
  let m = st.cs_model in let h = m.model_handshake in
  {prior=h.hs_transcript;already_sent_before=Some? h.hs_server_hello;
   accepts_hello=m.model_control = CS.ControlHandshaking CS.HsAwaitingClientHello &&
     m.model_config.config_role = CS.ServerEndpoint && Some? m.model_config.config_server && None? h.hs_client_hello}
let ready (v:receiving) (n:nat) = v.accepts_hello && n <= Bounds.max_client_hello_len &&
  B.length v.prior + n <= Bounds.max_transcript_len

// Use the canonical handshake encoding, not the framed bytes or FIFO tail.
let ingress (decode:Read.decoder) (encode:T.encoding) (v:receiving) (wire:B.bytes) =
  let bytes = Enc.from_bytes wire in let status,n,msg = Read.dispatch decode (ready v) bytes in
  status,n,(
  match status,msg with
  | ST.StepOk,Some (M.TlsHandshake (M.ClientHello ch)) ->
    if n <= B.length wire then Some {ch;transcript=B.append v.prior (encode bytes);already_sent=v.already_sent_before} else None
  | _ -> None)

let ingress_exact (decode:Read.decoder) (encode:T.encoding) (st:CS.connection_state) (wire:B.bytes) :
  Lemma (let status,n,after = T.step decode encode st wire in
    let s,k,result = ingress decode encode (before st) wire in
    s == status /\ k == n /\ (match result with
    | Some v -> aligned v after /\ after.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived
    | None -> after.cs_model.model_handshake.hs_client_hello == st.cs_model.model_handshake.hs_client_hello /\
      (s == ST.StepOk ==> after.cs_model.model_control == st.cs_model.model_control))) =
  assert (forall n. ready (before st) n == Read.ready st n);
  FStar.FunctionalExtensionality.extensionality nat (fun _ -> bool) (ready (before st)) (Read.ready st);
  let status,n,msg = Read.dispatch decode (Read.ready st) (Enc.from_bytes wire) in
  if n > B.length wire then () else match status,msg with
  | ST.StepOk,Some (M.TlsHandshake (M.ClientHello _)) | ST.StepOk,Some M.TlsChangeCipherSpec
  | ST.ConnectionFailed,Some (M.TlsAlert _) | _,_ -> ()

type arrival = {pc:K.cursor; physical:B.bytes; ahead:B.bytes; used:nat; plan:option flight}
let receive (p:Reader.reader) (v:receiving) (ticks:pos) (input physical:B.bytes)
  (ahead:B.bytes{B.length ahead <= Read.capacity}) : arrival =
  let r = FIFO.receive input physical ahead Read.capacity (FStar.SizeT.v p.fuel) p.width in
  if r.left = 0 then {pc=K.Stop W.HandshakeExhausted;physical=r.physical;ahead=r.buffered;used=r.used;plan=None}
  else let status,n,plan = ingress p.decode p.encode v r.buffered in
    let pc = if status <> ST.StepOk then K.Stop W.HandshakeStepFailed else
      if ticks = 1 then K.Stop W.HandshakeExhausted else K.Tick (ticks-1) in
    {pc;physical=r.physical;ahead=B.drop n r.buffered;used=r.used;plan}

let receive_exact (p:Reader.reader) (x:Ep.local{Reader.selected x}) (input:B.bytes) (cap:nat) :
  Lemma (let Ep.Server (K.Read ticks) = x.pc in
    let a = receive p (before x.conn) ticks input x.physical x.ahead in let q = Reader.issue p x input cap in
    q.local'.pc == Ep.Server a.pc /\ q.outcome == K.public_status a.pc /\ q.consumed == a.used /\
    q.local'.physical == a.physical /\ q.local'.ahead == a.ahead /\
    (match a.plan with | Some v -> aligned v q.local'.conn
    | None -> q.local'.conn.cs_model.model_handshake.hs_client_hello == x.conn.cs_model.model_handshake.hs_client_hello)) =
  let Ep.Server (K.Read ticks) = x.pc in
  let r = FIFO.receive input x.physical x.ahead Read.capacity (FStar.SizeT.v p.fuel) p.width in
  if r.left > 0 then (
    ingress_exact p.decode p.encode x.conn r.buffered;
    let status,n,plan = ingress p.decode p.encode (before x.conn) r.buffered in
    let s,k,after = T.step p.decode p.encode x.conn r.buffered in
    let a = receive p (before x.conn) ticks input x.physical x.ahead in let q = Reader.issue p x input cap in
    assert (status == s /\ k == n);
    assert (q.local'.pc == Ep.Server (if s = ST.StepOk then K.boundary (ticks-1) after else K.Stop W.HandshakeStepFailed));
    assert (a.pc == (if status <> ST.StepOk then K.Stop W.HandshakeStepFailed else
      if ticks = 1 then K.Stop W.HandshakeExhausted else K.Tick (ticks-1)));
    if s = ST.StepOk then (
      (match plan with | None -> assert (after.cs_model.model_control == x.conn.cs_model.model_control)
      | Some _ -> assert (after.cs_model.model_control == CS.ControlHandshaking CS.HsClientHelloReceived));
      assert (after.cs_model.model_control <> CS.ControlApplicationData /\ not (CS.ControlFailed? after.cs_model.model_control));
      if ticks > 1 then assert (K.boundary (ticks-1) after == K.Tick (ticks-1)) else ()))

module Cut = Atlas.KeySchedule.ActiveCut
module Net = Atlas.KeySchedule.ActiveHandshake
type journal = list (Net.sid & option arrival)

let forget (act:Net.action) (old:journal) = match act with | Net.Drive id _ _ -> (id,None)::old | _ -> old
let rec lookup (id:Net.sid) (old:journal) : Tot (option arrival) (decreases old) =
  match old with | [] -> None | (other,a)::prior -> if other = id then a else lookup id prior

let snapshot (st:CS.connection_state) = match st.cs_model.model_handshake.hs_client_hello with
  | None -> None | Some ch -> Some {ch;transcript=st.cs_model.model_handshake.hs_transcript;
    already_sent=Some? st.cs_model.model_handshake.hs_server_hello}

let entry (t:Cut.tick Ep.local) : option (Net.sid & arrival) =
  match t with | Cut.Quiet _ -> None | Cut.Ran id c _ _ _ q ->
    match c.side,c.local.pc,q.local'.pc with
    | Net.Server,Ep.Server (K.Read _),Ep.Server pc ->
      let after = q.local' in
      Some (id,{pc;physical=after.physical;ahead=after.ahead;used=q.consumed;
        plan=(if None? c.local.conn.cs_model.model_handshake.hs_client_hello then snapshot after.conn else None)})
    | _ -> None

let rec journal_at (ts:list (Cut.tick Ep.local)) : Tot journal (decreases ts) =
  match ts with | [] -> [] | t::prior ->
    match t with | Cut.Quiet _ -> journal_at prior | Cut.Ran id _ _ _ _ _ ->
    match entry t with | Some (_,a) -> (id,Some a)::journal_at prior | None -> (id,None)::journal_at prior

let record (p:Reader.reader) (id:Net.sid) (c:Net.cell Ep.local{c.side == Net.Server /\ Reader.selected c.local /\
  None? c.local.conn.cs_model.model_handshake.hs_client_hello}) (input:B.bytes) (cap work:nat) (ts:list (Cut.tick Ep.local)) :
  Lemma (let Ep.Server (K.Read ticks) = c.local.pc in let x = c.local in
    let q = Reader.issue p x input cap in let a = receive p (before x.conn) ticks input x.physical x.ahead in
    journal_at (Cut.Ran id c input cap work q::ts) == (id,Some a)::journal_at ts) =
  let x = c.local in let Ep.Server (K.Read ticks) = x.pc in
  let a = receive p (before x.conn) ticks input x.physical x.ahead in let q = Reader.issue p x input cap in
  receive_exact p x input cap;
  (match a.plan with | None | Some _ -> assert (snapshot q.local'.conn == a.plan));
  assert (entry (Cut.Ran id c input cap work q) == Some (id,a))

let peer (v:flight) =
  if CM.client_hello_kex_group_for v.ch = C.KexX25519 then CS.client_hello_kex v.ch C.KexX25519 else None

type selection = {flight:flight; ticks:pos; pk:C.x25519_public}
let select (id:Net.sid) (old:journal) : option selection =
  match lookup id old with | None -> None | Some a ->
  match a.pc,a.plan with | K.Tick n,Some v ->
    if n = 0 then None else (match peer v with | Some pk -> Some {flight=v;ticks=n;pk} | None -> None)
  | _ -> None

module Chain = Atlas.KeySchedule.ActiveSessionChain
let rec latest (id:Net.sid) (ts:list (Cut.tick Ep.local)) :
  Lemma (ensures (match select id (journal_at ts) with | None -> True | Some p ->
    match Chain.last id ts with | Some (Net.Server,_,ep,_) -> aligned p.flight ep.conn /\
      ep.pc == Ep.Server (K.Tick p.ticks) /\ peer p.flight == Some p.pk
    | _ -> False)) (decreases ts) =
  match ts with | [] -> () | t::prior ->
    match t with | Cut.Quiet _ -> latest id prior | Cut.Ran other c _ _ _ q ->
    if other <> id then latest id prior else
    match c.side,c.local.pc,q.local'.pc with
    | Net.Server,Ep.Server (K.Read _),Ep.Server (K.Tick n) ->
      if n > 0 && None? c.local.conn.cs_model.model_handshake.hs_client_hello then
        (match snapshot q.local'.conn with | None -> () | Some v ->
          match peer v with | None | Some _ -> ())
    | _ -> ()

let current (w:Net.world Ep.local) (ts:list (Cut.tick Ep.local)) (id:Net.sid)
  (c:Net.cell Ep.local{w.at id == Some c /\ Chain.slot w ts id}) (p:selection{select id (journal_at ts) == Some p}) :
  Lemma (c.side == Net.Server /\ aligned p.flight c.local.conn /\ c.local.pc == Ep.Server (K.Tick p.ticks) /\
    peer p.flight == Some p.pk) =
  latest id ts; match Chain.last id ts with | Some (Net.Server,_,_,_) -> () | _ -> false_elim ()

let room (v:flight) = not v.already_sent &&
  B.length v.transcript + 155 <= TLS13.Impl.ConnectionState.Bounds.max_transcript_len

let build (f:F.functions) (v:flight) : G.builder =
  let suite = if CM.cipher_suite_offered_b (Sem.clientHello_cipher_suites v.ch) TLS13.Types.TLS_CHACHA20_POLY1305_SHA256
    then TLS13.Types.TLS_CHACHA20_POLY1305_SHA256 else TLS13.Types.TLS_AES_128_GCM_SHA256 in
  fun r pk ->
    let _,body,wire = f.hello C.KexX25519 suite r pk (Sem.clientHello_session_id v.ch) in
    {H.transcript=B.append v.transcript body;wire}

let selected (f:F.functions) (v:flight) (st:CS.connection_state{aligned v st})
  (pk:C.x25519_public{peer v == Some pk}) (_:unit{Some? st.cs_model.model_config.config_server}) :
  Lemma (H.peer_selected st pk /\ room v == SH.send_room st /\ (forall r k. build f v r k == H.produce (H.header_of st) r k)) =
  let impl = build f v in
  let point (r k:C.secret) : Lemma (impl r k == H.produce (H.header_of st) r k) =
    let s = CM.server_selected_suite st in let sid = Sem.clientHello_session_id v.ch in
    assert (f.hello C.KexX25519 s r k sid == F.encoded C.KexX25519 s r k sid);
    assert (impl r k == H.produce (H.header_of st) r k) in
  FStar.Classical.forall_intro_2 point
