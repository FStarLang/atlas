module Atlas.KeySchedule.ActiveAppClientCarries

// Public facts the replayed client cursor keeps across the whole Keyed
// replay: its offer is the startup offer it was registered with, and a
// recorded ServerHello was parsed from a received handshake record (so it
// parses back; in particular it is not a HelloRetryRequest body). The
// facts come from the executable read path (ActivePairOfferRead.read), not
// from the spec state machine, which accepts any ServerHello value.

module Keyed = Atlas.KeySchedule.ActiveAppClientKeyed
module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module W = Atlas.KeySchedule.ActivePairOfferWait
module O = Atlas.KeySchedule.ActivePairOfferCursor
module Read = Atlas.KeySchedule.ActivePairOfferRead
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module V = Atlas.KeySchedule.ActivePairOfferView
module Rd = Atlas.KeySchedule.ActiveClientRecord
module In = Atlas.KeySchedule.ActiveClientIngress
module CI = Atlas.KeySchedule.ClientInput
module Enc = Atlas.KeySchedule.Encoding
module CP = Atlas.KeySchedule.Checkpoints
module HP = Atlas.KeySchedule.ActiveHelloParse
module Ser = Atlas.KeySchedule.HelloSerializer
module Rec = TLS13.Record.Spec
module M = TLS13.Messages
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module SZ = FStar.SizeT
module N = Atlas.KeySchedule.ActiveHandshake
module L = FStar.List.Tot

let cursor_ok (o:CS.handshake_start) (x:W.local) : prop =
  match x.W.progress with
  | W.Prefix (O.Live _ _ o') -> o' == o
  | W.Prefix O.Closed -> True
  | W.Received sh _ _ o' -> o' == o /\ CP.parseback (M.ServerHello sh)

let carries (o:CS.handshake_start) (s:option Keyed.stage) : prop =
  match s with
  | None -> True
  | Some (Keyed.Offering v) -> cursor_ok o v.Turn.cursor
  | Some (Keyed.Keyed x _ _ _) -> cursor_ok o x
  | Some (Keyed.Reading x _ _ _ _) -> cursor_ok o x

let peer (cfg:CS.connection_config) (phase:Read.phase) (offer:CS.handshake_start) (ticks:pos)
  (f:Rd.opener{Rd.opens In.capacity Rec.initial_direction_state f}) (left:nat) (physical:B.bytes)
  (wire:Atlas.KeySchedule.ActivePairReaderState.pending) :
  Lemma (match (Read.read cfg phase offer ticks f left physical wire).Read.step with
    | Read.Peer sh _ -> CP.parseback (M.ServerHello sh) | _ -> True) =
  if left = 0 then () else
  match f (Enc.from_bytes wire) with
  | None -> ()
  | Some (n,prot,pt,info,parsed) ->
    assert (parsed == TLS13.Wire.Spec.parse_tls_message pt.M.content_type pt.M.fragment);
    match parsed with
    | Some (M.TlsHandshake (M.ServerHello sh)) ->
      HP.handshake_type pt.M.content_type pt.M.fragment (M.ServerHello sh);
      CP.parsed pt.M.fragment (M.ServerHello sh)
    | _ -> ()

let turn (o:CS.handshake_start) (cfg:CS.connection_config) (serialize:Ser.client_serializer) (network cap:nat)
  (width:nat -> nat) (f:Rd.opener{Rd.opens In.capacity Rec.initial_direction_state f}) (input:B.bytes) (x:W.local) :
  Lemma (requires cursor_ok o x)
    (ensures (match W.turn cfg serialize network cap width f input x with
      | None -> True | Some (x',_) -> cursor_ok o x')) =
  match x.W.progress with | W.Received _ _ _ _ -> () | W.Prefix pc ->
    match O.drive cfg serialize network cap pc with
    | Some v -> ()
    | None -> match pc with | O.Live phase ticks offer ->
      if O.ReadHello? phase || O.ReadBeforeOffer? phase then (
        let fifo = Atlas.KeySchedule.ActiveReadSchedule.receive input x.W.physical x.W.ahead In.capacity ticks width in
        peer cfg phase offer ticks f fifo.left fifo.physical fifo.buffered)
      else ()
    | _ -> ()

let update (o:CS.handshake_start) (p:U.profile) (id:N.sid) (old:option Keyed.stage) (a:N.action) (r:N.reply) :
  Lemma (requires carries o old) (ensures carries o (Keyed.update p id old a r)) =
  match old with | None -> () | Some s ->
  match a,r with
  | N.Drive i offered cap,N.Output _ status -> if i <> id then () else
    (match s with
     | Keyed.Offering v ->
       if Atlas.KeySchedule.ActiveAppClientOfferDH.deriving v.Turn.cursor then ()
       else turn o p.U.cfg p.U.ser (SZ.v p.U.network) cap p.U.width p.U.clear
         (B.take (min offered (B.length v.Turn.pending)) v.Turn.pending) v.Turn.cursor
     | _ -> ())
  | _ -> ()

let rec replay (o:CS.handshake_start) (p:U.profile) (id:N.sid) (start:nat) (seed:option Keyed.stage) (h:N.history) :
  Lemma (requires carries o seed) (ensures carries o (Keyed.replay p id start seed h)) (decreases h) =
  if L.length h <= start then () else match h with
  | [] -> () | (a,r)::prior -> replay o p id start seed prior; update o p id (Keyed.replay p id start seed prior) a r

let registered (p:U.profile) (clock:SZ.t{SZ.v clock > 0}) (id:N.sid) (c:Reg.cut) (v:CS.handshake_start) (h:N.history) :
  Lemma (carries v (Keyed.replay p id c.Reg.start (Some (Keyed.Offering (Reg.image clock c v))) h)) =
  replay v p id c.Reg.start (Some (Keyed.Offering (Reg.image clock c v))) h
