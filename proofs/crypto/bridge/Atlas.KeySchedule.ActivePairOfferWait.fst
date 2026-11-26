module Atlas.KeySchedule.ActivePairOfferWait

module N = Atlas.KeySchedule.ActiveHandshake
module W = Atlas.KeySchedule.ActivePairRefreshWait
module O = Atlas.KeySchedule.ActivePairOfferCursor
module S = Atlas.KeySchedule.ActivePairStartupCommit
module Start = Atlas.KeySchedule.ActivePairStartupGame
module Cmt = Atlas.KeySchedule.ActivePairInstallCommit
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module I = Atlas.KeySchedule.ActivePairInterleaving
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module B = TLS13.Bytes
module D = SSProve.Distribution
module Ser = Atlas.KeySchedule.HelloSerializer
module CS = TLS13.Spec.StateMachine
module View = Atlas.KeySchedule.ActivePairOfferView
module Read = Atlas.KeySchedule.ActivePairOfferRead
module Reader = Atlas.KeySchedule.ActivePairReaderState
module C = Atlas.KeySchedule.ActivePairClientCommit
module Rd = Atlas.KeySchedule.ActiveClientRecord
module K = Atlas.KeySchedule.ActiveClientClock
module H = TLS13.Wire.Generated.ServerHello

#set-options "--z3rlimit 10"

type progress = | Prefix : O.state -> progress | Received : H.serverHello -> B.bytes -> pos -> CS.handshake_start -> progress
type local = {progress:progress; physical:B.bytes; ahead:Reader.pending}

let prior (cfg:CS.connection_config) (x:local) : Reader.result =
  match x.progress with
  | Prefix pc -> View.prior cfg pc x.physical x.ahead
  | Received _ raw ticks _ ->
    let base = View.projection cfg O.StartupDrain in
    {pc=K.Tick ticks;physical'=x.physical;ahead'=x.ahead;
     projection=Some {base with transcript=raw;meta={base.meta with control=CS.ControlHandshaking CS.HsServerHelloReceived}}}

let rank (pc:progress) : nat = match pc with
  | Prefix (O.Live phase ticks offer) -> 5*ticks + O.rank (O.Live phase ticks offer)
  | _ -> 0

let after_read (p:Read.phase) (offer:CS.handshake_start) (ticks:pos)
  (out:Read.result{Read.bounded ticks out}) : v:progress{rank v < rank (Prefix (O.Live p ticks offer))} =
  match out.pc,out.step with
  | K.Stop _,_ -> Prefix O.Closed
  | K.Tick n,Read.Again ->
    Prefix (O.Live (match p with | O.ReadBeforeOffer -> O.OfferWrite | O.ReadHello raw -> O.Probe raw) n offer)
  | K.Tick n,Read.Peer sh raw -> Received sh raw n offer

type operation (n:nat) = | Output : r:N.reply{N.Output? r} -> operation n
                        | Input : used:nat{used <= n} -> N.status -> operation n

let turn (cfg:CS.connection_config) (serialize:Ser.client_serializer) (network cap:nat) (width:nat -> nat)
  (f:Rd.opener) (input:B.bytes) (x:local) :
  option ((v:local{rank v.progress < rank x.progress}) & operation (B.length input)) =
  match x.progress with | Received _ _ _ _ -> None | Prefix pc ->
    match O.drive cfg serialize network cap pc with
    | Some v -> Some ({x with progress=Prefix v.post},Output v.reply)
    | None -> match pc with | O.Live phase ticks offer ->
      if O.ReadHello? phase || O.ReadBeforeOffer? phase then (
        let used,out = Read.receive cfg phase offer ticks x.physical x.ahead input width f in
        Some ({progress=after_read phase offer ticks out;physical=out.physical;ahead=out.ahead},
              Input used (K.public_status out.pc)))
      else None
    | _ -> None

let commit (#s:Type0) (b:N.limits) (client:N.sid) (blank:s) (w:N.world s) (c:N.cell s)
  (offered:nat) (cap:nat{cap <= w.output_left}) (e:operation (min offered (B.length c.pending))) =
  match e with
  | Output reply -> Cmt.output w client c offered cap (min b.per_drive w.work_left) reply blank
  | Input used status -> C.commit b client blank w c offered cap used status

let on_cut (#s:Type0) (client:N.sid) (blank:s) (b:N.limits)
  (cfg:CS.connection_config) (serialize:Ser.client_serializer) (network:nat) (width:nat -> nat) (f:Rd.opener)
  (x:local) (next:(v:local{rank v.progress < rank x.progress} -> nat -> nat -> N.world s -> D.dist (local & W.boundary s)))
  (z:W.boundary s) =
    match x.progress,z with
    | Prefix pc,W.ClientDrive w offered cap gap rest ->
      (match w.at client with | Some c ->
       if c.live && c.side = N.Client && cap <= w.output_left && w.work_left > 0 then (
         let input = B.take (min offered (B.length c.pending)) c.pending in
         match turn cfg serialize network cap width f input x with
         | Some (v,e) -> next v gap rest (commit b client blank w c offered cap e)
         | _ -> D.Return (x,z))
       else D.Return (x,z)
       | None -> D.Return (x,z))
    | _ -> D.Return (x,z)

let enabled_cut (#s:Type0) (client:N.sid) (blank:s) (b:N.limits)
  (cfg:CS.connection_config) (ser:Ser.client_serializer) (net:nat) (width:nat -> nat) (f:Rd.opener)
  (x:local{Prefix? x.progress})
  (next:(v:local{rank v.progress < rank x.progress} -> nat -> nat -> N.world s -> D.dist (local & W.boundary s)))
  (w:N.world s{w.work_left > 0}) (c:N.cell s{w.at client == Some c /\ c.live /\ c.side == N.Client})
  (o:nat) (cap:nat{cap <= w.output_left}) (g r:nat) :
  Lemma (let z = W.ClientDrive w o cap g r in
    match turn cfg ser net cap width f (B.take (min o (B.length c.pending)) c.pending) x with
    | None -> on_cut client blank b cfg ser net width f x next z == D.Return (x,z)
    | Some (v,e) -> on_cut client blank b cfg ser net width f x next z == next v g r (commit b client blank w c o cap e)) =
  let Prefix pc = x.progress in ()

// Hand a received peer hello to the DH phase. The unexecuted next action
// is retained, even if the guess immediately follows the read.
let rec until (#s:Type0) (client:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (cfg:CS.connection_config) (serialize:Ser.client_serializer) (network:nat) (width:nat -> nat) (f:Rd.opener)
  (x:local) (skip remaining:nat) (u:N.world s)
  : Tot (D.dist (local & W.boundary s)) (decreases rank x.progress) =
  let at = on_cut client blank b cfg serialize network width f x
    (fun v gap rest w -> until client blank b k a cfg serialize network width f v gap rest w) in
  D.bind (W.until client b k a skip remaining u) (fun raw -> at (W.visible client blank raw))

let wait (#s:Type0) (client:N.sid) (blank:s) (b:N.limits) (k:N.kernel s) (a:N.strategy)
  (cfg:CS.connection_config) (serialize:Ser.client_serializer) (network:nat) (ticks:pos)
  (width:nat -> nat) (f:Rd.opener) (physical:B.bytes) (ahead:Reader.pending)
  (w:N.world s) (c:N.cell s{w.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= w.output_left}) (skip remaining:nat) (o:Start.receipt{N.Output? o.reply}) =
  let u = S.commit b client blank (Mon.erase w) c offered cap o in
  until client blank b k a cfg serialize network width f {progress=Prefix (O.start o ticks);physical;ahead} skip remaining u

let frame (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (st:T.state E.local)
  (w:N.world E.local{I.agrees (S.mask client) (Mon.erase st.world) w})
  (c:N.cell E.local{st.world.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= st.world.output_left})
  (q:N.quantum E.local N.Client (min offered (B.length c.pending)) cap{q.consumed == 0 /\ q.draws == [] /\ q.milestones == []})
  (v:O.result{v.reply == N.Output q.emitted q.outcome}) :
  Lemma (Some? (w.at client) /\
    (let n = min offered (B.length c.pending) in let work = min b.per_drive st.world.work_left in
     let real = T.driven k st client c n cap work (N.Drive client offered cap) q in
     I.agrees (S.mask client) (Mon.erase real.world)
       (Cmt.output w client (Some?.v (w.at client)) offered cap work v.reply blank))) =
  S.frame b k st client w blank c offered cap q;
  FStar.List.Tot.Properties.append_l_nil w.rng
