module Atlas.KeySchedule.ActivePairRefreshSelect

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module I = Atlas.KeySchedule.ActivePairInterleaving
module W = Atlas.KeySchedule.ActivePairRefreshWait
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Pos = Atlas.KeySchedule.ActivePairPositions
module G = Atlas.KeySchedule.ActivePairHelloGame
module Hello = Atlas.KeySchedule.ActivePairHello
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module K = Atlas.KeySchedule.ActiveServerClock
module CS = TLS13.Spec.StateMachine
module R = Atlas.KeySchedule.RandomTrace
module B = TLS13.Bytes
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

noeq type plan = {
  server:N.sid; ticks:pos; header:Hello.header; build:G.builder;
  certificate:option B.bytes;
  ready:bool; room:bool; weight:D.weight; cut:I.boundary E.local; ingress:Atlas.KeySchedule.ActivePairServerTail.ingress
}

let certificate (st:CS.connection_state) = match st.cs_model.model_config.config_server with
  | None -> None | Some cfg -> Some cfg.server_certificate_chain

// Only for the guessed refresh in the upper-bound game, not the endpoint RNG.
let fresh : R.failure_policy = fun _ _ -> {D.numerator=0;denominator=1}

let select (client:N.sid) (blank:E.local) (pub:option B.bytes) (policy:R.failure_policy)
  (z:W.boundary E.local) : GTot (option plan) =
  match z with
  | W.Guessed w (Some (N.Drive server offered cap)) remaining ->
    if client = server || cap > w.output_left || w.work_left = 0 then None else
    (match w.at server with | None -> None | Some c ->
     if not c.live || c.side <> N.Server then None else
     match c.local.pc with | E.Server (K.Tick ticks) ->
       let st = c.local.conn in
       if ticks = 0 || st.cs_model.model_control <> CS.ControlHandshaking CS.HsClientHelloReceived ||
          not (Pos.gate pub N.Server st) then None else
       let header = Hello.header_of st in
       Some {server;ticks;header;build=Hello.builder header;certificate=certificate st;ready=SH.ready st;room=SH.send_room st;
         weight=policy w.rng 128;
         ingress={physical=c.local.physical;ahead=c.local.ahead};
         cut=Mon.boundary (Mask.redact client server blank (I.DriveAt w server offered cap remaining))}
     | _ -> None)
  | _ -> None

module Mixed = Atlas.KeySchedule.ActiveMixedRefresh
module Src = Atlas.KeySchedule.ActiveAuthBranches
module DH = Atlas.KeySchedule.DH
module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.X25519
module Seq = FStar.Seq

let selected (client server:N.sid{server <> client}) (blank:E.local) (policy:R.failure_policy)
  (src:Src.source) (ticks:pos) (ep:Mixed.endpoint src ticks) (w:N.world E.local)
  (c:N.cell E.local{w.at server == Some c /\ c.live /\ c.side == N.Server /\ c.local == ep})
  (offered:nat) (cap:nat{cap <= w.output_left}) (remaining:nat)
  (x:C.x25519_private) (f:X.functions{X.realizes f}) (v:option (B.bytes_of_len 128)) :
  Lemma (requires w.work_left > 0 /\ Pos.gate (Some (f.public x)) N.Server ep.conn)
    (ensures (let pub = Some (f.public x) in
      match select client blank pub policy (W.Guessed w (Some (N.Drive server offered cap)) remaining) with
      | None -> False | Some p ->
        p.server == server /\ p.ticks == ticks /\ p.weight == policy w.rng 128 /\
        p.header == Hello.header_of ep.conn /\ p.certificate == certificate ep.conn /\
        p.ready == SH.ready ep.conn /\ p.room == SH.send_room ep.conn /\
        p.ingress.physical == ep.physical /\ p.ingress.ahead == ep.ahead /\
        p.cut == Mon.boundary (Mask.redact client server blank (I.DriveAt w server offered cap remaining)) /\
        G.native src ticks ep (min offered (B.length c.pending)) cap v ==
          (match v with | None -> G.failed | Some material ->
            G.finish p.build p.ready p.room cap p.ticks (Seq.slice material 0 32)
              (DH.encode (f.public (G.exponent material)))))) =
  Pos.selected ep.conn x;
  G.agrees src ticks ep (min offered (B.length c.pending)) cap f x (Hello.builder (Hello.header_of ep.conn)) v
