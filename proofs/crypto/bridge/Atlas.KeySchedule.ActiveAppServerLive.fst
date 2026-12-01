module Atlas.KeySchedule.ActiveAppServerLive

// Live server sessions in their ingress phase (ActiveAppIngressReplay).
// Every ingress image is in one of four shapes: the fresh allocation, the
// probe, the ClientHello read, or a tick right after the ClientHello read
// (`hello_tick`). In the first three the next drive is the ingress
// transition; at a hello tick the session is selected for refresh, for
// refusal, or is apart (hybrid). These are facts about the verified server
// state machine on every attacker input.

module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Start = Atlas.KeySchedule.ActiveServerStartupInstance
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module HR = Atlas.KeySchedule.ActiveServerHelloRead
module RS = Atlas.KeySchedule.ActiveReadSchedule
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Refusal = Atlas.KeySchedule.ActiveServerRefreshRefusal
module Buf = Atlas.KeySchedule.ActiveClassicalFlight
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module AS = Atlas.KeySchedule.ActiveServerApartStable
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveServerClock
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module B = TLS13.Bytes
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1"

let fresh (st:CS.connection_state) : bool =
  let hs = st.cs_model.model_handshake in
  None? hs.hs_client_hello && None? hs.hs_server_selection && None? hs.hs_keys.ks_shared_secret && None? hs.hs_server_hello

let hello_tick (x:E.local) : bool =
  match x.pc with
  | E.Server (K.Tick n) ->
    let hs = x.conn.cs_model.model_handshake in
    n > 0 && x.conn.cs_model.model_control = CS.ControlHandshaking CS.HsClientHelloReceived &&
    Some? hs.hs_client_hello && None? hs.hs_server_selection && None? hs.hs_keys.ks_shared_secret && None? hs.hs_server_hello
  | _ -> false

let shaped (x:E.local) : bool =
  Start.select x || (Start.awaits_hello x && fresh x.conn) || (Read.selected x && fresh x.conn) || hello_tick x

let shape (d:N.directory) (v:I.image) : prop = Refusal.registered d v.I.leaf /\ shaped v.I.ep

let shape_of (d:N.directory) (v:option I.image) : prop = match v with | None -> True | Some v -> shape d v

private let read_shape (reader:Read.reader) (ep:E.local{Read.selected ep /\ fresh ep.conn /\ ST.server_end_to_end_invariant ep.conn})
  (input:B.bytes) (cap:nat) :
  Lemma (let q = Read.issue reader ep input cap in
    q.N.outcome == N.Running ==> ((Start.awaits_hello q.N.local' /\ fresh q.N.local'.E.conn) \/ hello_tick q.N.local')) =
  Read.native reader ep input cap [] B.empty B.empty;
  let E.Server (K.Read n) = ep.pc in
  let r = RS.receive input ep.physical ep.ahead HR.capacity (SZ.v reader.Read.fuel) reader.Read.width in
  if r.RS.left > 0 then (
    let bytes = Atlas.KeySchedule.Encoding.from_bytes r.RS.buffered in
    let status,used,msg = HR.dispatch reader.Read.decode (HR.ready ep.conn) bytes in
    match status,msg with
    | ST.StepOk,Some (TLS13.Messages.TlsHandshake (TLS13.Messages.ClientHello _)) -> ()
    | ST.StepOk,Some TLS13.Messages.TlsChangeCipherSpec -> ()
    | _,_ -> ())

// One ingress drive from a shaped image.
let step_shape (reader:Read.reader) (v:I.image) (input:B.bytes) (cap:nat) :
  Lemma (requires shaped v.I.ep)
    (ensures (match I.drive reader v.I.ep input cap with
      | None -> hello_tick v.I.ep
      | Some q -> q.N.outcome == N.Running ==>
        (shaped q.N.local' /\ (hello_tick q.N.local' ==> Read.selected v.I.ep /\ fresh v.I.ep.E.conn)))) =
  let ep = v.I.ep in
  if Start.select ep then Start.next_probe ep (B.length input) cap
  else if Start.awaits_hello ep then Read.ready ep (B.length input) cap
  else if Read.selected ep then read_shape reader ep input cap
  else ()

private let rec registered_lookup (d:N.directory) (name:TLS13.Types.hostname) :
  Lemma (ensures (match N.lookup name d with | None -> True | Some cred -> Refusal.registered d cred.N.identity))
    (decreases d) =
  match d with | [] -> () | (who,_)::tl -> if who <> name then registered_lookup tl name

let update_shape (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (d:N.directory) (id:N.sid)
  (old:option I.image) (a:N.action) (r:N.reply) :
  Lemma (requires SZ.v clock > 0 /\ pub.N.certificates == N.public_directory d /\ shape_of d old)
    (ensures shape_of d (I.update pub clock reader id old a r)) =
  match a,r with
  | N.Start role name,N.Started i -> if i <> id then () else (
    I.directory d name; registered_lookup d name;
    match role,I.certificate pub.N.certificates name with
    | N.Server,Some leaf -> if B.length leaf <= TLS13.Impl.ConnectionState.Bounds.max_server_certificate_chain_len then (
        let v = I.allocated clock leaf in assert (Start.select v.I.ep)) else ()
    | _ -> ())
  | N.Drive i offered cap,N.Output wire status -> if i <> id then () else (
    match old with | None -> () | Some v ->
      let input = B.take (min offered (B.length v.I.pending)) v.I.pending in
      step_shape reader v input cap)
  | _ -> ()

let rec replay_shape (pub:N.public_setup) (clock:SZ.t) (reader:Read.reader) (d:N.directory) (id:N.sid) (h:N.history) :
  Lemma (requires SZ.v clock > 0 /\ pub.N.certificates == N.public_directory d)
    (ensures shape_of d (I.replay pub clock reader id h)) (decreases h) =
  match h with | [] -> () | (a,r)::prior ->
    replay_shape pub clock reader d id prior;
    update_shape pub clock reader d id (I.replay pub clock reader id prior) a r

// At a hello tick of a registered leaf the session is ready for its
// flight, refused, or (when ready but hybrid) apart.
let hello_route (d:N.directory) (v:I.image{shape d v /\ hello_tick v.I.ep}) :
  Lemma (let known = Reg.lookup (Reg.leaves d) in
    I.gate (Reg.leaves d) v.I.ep \/ Refusal.selected_for known v.I.ep \/ AS.apart v.I.ep.E.conn) =
  Reg.registered d v.I.leaf
