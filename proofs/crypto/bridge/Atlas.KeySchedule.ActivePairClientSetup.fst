module Atlas.KeySchedule.ActivePairClientSetup

module O = Atlas.KeySchedule.ActivePairOfferCursor
module V = Atlas.KeySchedule.ActivePairOfferView
module W = Atlas.KeySchedule.ActivePairOfferWait
module Read = Atlas.KeySchedule.ActivePairOfferRead
module R = Atlas.KeySchedule.ActivePairReaderState
module Proj = Atlas.KeySchedule.ActivePairReceiveState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module P = Atlas.KeySchedule.ClientInstallationPrefix
module K = Atlas.KeySchedule.ActiveClientClock
module N = Atlas.KeySchedule.ActiveHandshake
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module RT = TLS13.Crypto.RandomTrace
module Reach = TLS13.Spec.StateMachine.Reachability
module Ser = Atlas.KeySchedule.HelloSerializer
module Rec = Atlas.KeySchedule.ActiveClientRecord
module Drain = Atlas.KeySchedule.ActiveClientDrain
module DS = TLS13.Impl.Client.Driver.State
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module C = TLS13.Crypto.Spec

#set-options "--z3rlimit 10"

type phase = | Derive | Install : n:nat{n < 2} -> phase | DrainKeys : n:nat{n <= 2} -> phase | Probe
type cursor = | Offer : W.local -> cursor | Keys : phase -> pos -> B.bytes -> R.pending -> cursor
            | Installed : R.result -> cursor | Closed

let installed (cfg:CS.connection_config) (raw:B.bytes) (pc:K.cursor) (physical:B.bytes) (ahead:R.pending) : R.result =
  let base = V.projection cfg O.StartupDrain in
  let meta = {base.meta with control=CS.ControlHandshaking CS.HsServerHelloReceived;traffic_present=true;master_present=true} in
  {pc;physical'=physical;ahead'=ahead;projection=Some {base with meta;transcript=raw;seq=0}}

let installed_exact (cfg:CS.connection_config) (before:CS.connection_state{Atlas.KeySchedule.ClientDerivationPrefix.pending before})
  (ss:C.kex_shared_secret_any) (raw:B.bytes) (pc:K.cursor) (physical:B.bytes) (ahead:R.pending) :
  Lemma (requires (let base = V.projection cfg O.StartupDrain in Proj.view before ==
    {base with transcript=raw;meta={base.meta with control=CS.ControlHandshaking CS.HsServerHelloReceived}}))
    (ensures (let origin = TLS13.Impl.ConnectionState.Model.derived_shared_secret_state before ss in
      P.pending origin /\ (installed cfg raw pc physical ahead).projection == Some (Proj.view (P.state origin 2)))) =
  Atlas.KeySchedule.ClientDerivationPrefix.derived before ss;
  let origin = TLS13.Impl.ConnectionState.Model.derived_shared_secret_state before ss in
  P.completed_keys origin;
  reveal_opaque (`%P.state) P.state

let key_next (cfg:CS.connection_config) (raw:B.bytes) (p:phase) (ticks:pos) (physical:B.bytes) (ahead:R.pending) =
  match p with
  | Derive -> Keys (DrainKeys 0) ticks physical ahead,N.Running
  | Install n -> Keys (DrainKeys (n+1)) ticks physical ahead,N.Running
  | DrainKeys n -> if ticks = 1 then Closed,N.Failure
    else Keys (if n < 2 then Install n else Probe) (ticks-1) physical ahead,N.Running
  | Probe -> Installed (installed cfg raw (K.Read ticks) physical ahead),N.Running

// A mismatch is a reduction exit, not a native TLS rejection.
let resume (target:B.bytes) (x:W.local) : option cursor =
  match x.progress with
  | W.Prefix O.Closed -> Some Closed
  | W.Prefix _ -> Some (Offer x)
  | W.Received sh raw n _ -> if raw = target then Some (Keys Derive n x.physical x.ahead) else None

let initial (out:Atlas.KeySchedule.ActivePairHelloGame.receipt) (x:W.local) =
  match out.issued with | None -> Closed | Some pair ->
    match resume (snd pair) x with | None -> Closed | Some pc -> pc

let initial_closed (out:Atlas.KeySchedule.ActivePairHelloGame.receipt) (x:W.local) :
  Lemma (match out.issued with | None -> True | Some (_,raw) ->
    Closed? (initial out x) <==> (None? (resume raw x) \/ x.progress == W.Prefix O.Closed)) =
  match out.issued,x.progress with | Some _,W.Prefix s -> (match s with | O.Live _ _ _ | O.Closed -> ())
  | Some _,W.Received _ _ _ _ | None,_ -> ()

type receipt = {post:cursor;used:nat;reply:r:N.reply{N.Output? r}}

let offer (#n:nat) (target:B.bytes) (v:W.local) (op:W.operation n) :
  option (o:receipt{o.used <= n}) =
  match resume target v with | None -> None | Some post ->
    match op with
    | W.Output reply -> Some {post;used=0;reply}
    | W.Input used status -> Some {post;used;reply=N.Output B.empty status}

let drive (cfg:CS.connection_config) (ser:Ser.client_serializer) (op:Rec.opener) (network cap:nat)
  (width:nat -> nat) (target input:B.bytes) (pc:cursor) : option (o:receipt{o.used <= B.length input}) =
  match pc with
  | Closed | Installed _ -> None
  | Keys p ticks physical ahead ->
    let post,status = key_next cfg target p ticks physical ahead in Some {post;used=0;reply=N.Output B.empty status}
  | Offer x -> match W.turn cfg ser network cap width op input x with
    | None -> None | Some (v,action) -> offer target v action

module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module D = SSProve.Distribution
module Output = Atlas.KeySchedule.ActivePairInstallCommit
module Commit = Atlas.KeySchedule.ActivePairClientCommit

let selected (#l:Type0) (client:N.sid) (cut:I.boundary l) =
  match cut with | I.DriveAt _ id _ _ _ -> id = client | I.Ended _ -> false

let schedule (#l:Type0) (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
    (network:nat) (ser:Ser.client_serializer) (clear:Rec.opener)
    (cfg:CS.connection_config) (width:nat -> nat) (raw:B.bytes) (pc:cursor) (cut:I.boundary l) =
    match cut with
    | I.Ended _ -> None
    | I.DriveAt shadow id offered cap remaining ->
      if id <> client || cap > shadow.output_left || shadow.work_left = 0 then None else
      match shadow.at client with | None -> None | Some cell ->
      if not cell.live || cell.side <> N.Client then None else
      let input = B.take (min offered (B.length cell.pending)) cell.pending in
      match drive cfg ser clear network cap width raw input pc with
      | None -> None | Some d ->
        let N.Output _ status = d.reply in
        let w = if d.used = 0 then
          Output.output shadow client cell offered cap (min b.per_drive shadow.work_left) d.reply blank
          else Commit.commit b client blank shadow cell offered cap d.used status in
        let cuts = I.until (Mask.pair client server) b k a remaining w in
        Some (d.post,D.map (fun z -> Mon.boundary (Mask.redact client server blank z)) cuts)

let drain (origin:CS.connection_state{P.pending origin}) (n:nat{n <= 2}) (ticks:pos)
  (ep:E.local{ep.pc == E.Client (K.Drain ticks) /\ ep.conn == P.state origin n /\
    Reach.connection_state_consistent ep.conn /\ E.synchronized ep}) (h:RT.trace) (av cap:nat) :
  Lemma (let q = E.client_drain ep h av cap in q.local'.conn == ep.conn /\ q.milestones == [] /\
    q.local'.pc == E.Client (if ticks = 1 then K.Stop DS.DriverWorkflowExhausted else K.Tick (ticks-1)) /\
    q.outcome == (if ticks = 1 then N.Failure else N.Running)) =
  P.phase_control origin n;
  (match Client.pending_prefix ep.conn with | None -> () | Some (m,i) -> assert (~(Client.protected_drain_ready ep.conn m i)));
  assert (Drain.next ep.conn == ep.conn);
  let _,q = Drain.issue ep.conn ticks av cap in
  Atlas.KeySchedule.ActiveClientJournal.reachable ep.conn;
  (match Atlas.KeySchedule.ActiveClientJournal.journal ep.conn with | Some (_,Some _) | Some (_,None) -> () | None -> false_elim ())

let probe (origin:CS.connection_state{P.pending origin}) (ticks:pos{FStar.SizeT.fits ticks})
  (ep:E.local{ep.pc == E.Client (K.Tick ticks) /\ ep.conn == P.state origin 2 /\
    Reach.connection_state_consistent ep.conn /\ E.synchronized ep}) (h:RT.trace) (network av cap:nat) :
  Lemma (Atlas.KeySchedule.ActiveClientProbe.idle ep.conn network /\
    (E.client_probe ep h network av cap).local'.pc == E.Client (K.Read ticks)) =
  P.phase_control origin 2; P.completed_keys origin; P.state_frame origin 2;
  introduce forall kind. ~(Client.local_action_enabled ep.conn network 0 kind) with
    (match kind with
     | CT.LocalStartHandshake | CT.LocalSendClientHello | CT.LocalDeriveSharedSecret
     | CT.LocalInstallClientHandshakeTrafficKeys | CT.LocalInstallServerHandshakeTrafficKeys
     | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature | CT.LocalVerifyFinished
     | CT.LocalInstallClientApplicationTrafficKeys | CT.LocalInstallServerApplicationTrafficKeys
     | CT.LocalSendClientFinished | CT.LocalSendKeyUpdate | _ -> ())
