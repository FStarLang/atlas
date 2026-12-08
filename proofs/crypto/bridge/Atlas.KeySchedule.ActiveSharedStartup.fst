module Atlas.KeySchedule.ActiveSharedStartup

open FStar.Real
module D = SSProve.Distribution
module E = SSProve.Stopped
module S = Atlas.KeySchedule.ClientStartupSampling
module Start = Atlas.KeySchedule.ActiveClientStart
module F = Atlas.KeySchedule.ActiveFocusedStartup
module Step = Atlas.KeySchedule.ActiveFocusedDH
module Game = Atlas.KeySchedule.ActivePairStartupGame
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module P = Atlas.KeySchedule.ClientHelloSampling
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module RNG = Atlas.KeySchedule.RandomTrace
module DB = TLS.Components
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module Local = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module CK = Atlas.KeySchedule.ActiveClientClock

type end_of_turn = E.result (Game.receipt & DB.state)
let endpoint (f:X.functions) (p:P.p256_public_function) (cfg:CS.connection_config) (db:DB.state)
  (o:S.outcome{not TLS13.KEX.client_offers_hybrid}) : end_of_turn =
  let r,x,aux = Start.unpack o in
  E.Normal (Game.issued p cfg r (F.pk f x) aux,F.state f db x)

let quantum (ticks:pos) (ep:Game.endpoint ticks) (f:X.functions) (p:P.p256_public_function) (av cap:nat)
  (o:S.outcome) : N.quantum Local.local N.Client av cap =
  Local.retain ep (Start.emit f p ep.conn ticks av cap o)

let observed (ticks:pos) (ep:Game.endpoint ticks) (f:X.functions) (p:P.p256_public_function) (av cap:nat)
  (db:DB.state) (o:S.outcome) :
  Lemma (match endpoint f p ep.conn.cs_model.model_config db o with
    | E.Win -> False
    | E.Normal (receipt,next) ->
      receipt == Game.project (quantum ticks ep f p av cap o) /\
      (match receipt.offer with | None -> True | Some v -> Slot.slot f next (DH.encode v.start_client_key_share_public))) =
  let r,x,aux = Start.unpack o in
  Game.agrees ticks ep f p av cap r x aux;
  match r,x,aux with
  | Some _,Some sk,Some _ ->
    DH.roundtrip (f.public sk);
    let next = F.state f db (Some sk) in let pk = DH.encode (f.public sk) in
    introduce exists (v:TLS13.Crypto.Spec.x25519_private). next.exponents pk == Some (DH.encode v) /\ Slot.key f v == pk
      with sk and ()
  | _,_,_ -> ()

let marginal (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions) (p:P.p256_public_function)
  (cfg:CS.connection_config) (db:DB.state) (policy:RNG.failure_policy) (h:N.rng_history) (_:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (D.equivalent #end_of_turn (D.map #S.outcome #end_of_turn (endpoint f p cfg db) (Start.sample policy h))
    (E.run (F.startup policy h (Game.send p cfg)) (Step.step pr f parse) db)) =
  let hist = Start.representative h in let rng = RNG.ideal_source policy in
  let one (obs:end_of_turn -> Tot real) : Lemma
    (D.expect (D.map #S.outcome #end_of_turn (endpoint f p cfg db) (Start.sample policy h)) obs ==
     D.expect (E.run (F.startup policy h (Game.send p cfg)) (Step.step pr f parse) db) obs) =
    let score (o:S.outcome) = obs (endpoint f p cfg db o) in
    let each (r x aux:F.draw) : Lemma (score (S.observed (S.classical_samples r x aux)) ==
      D.expect (E.run (Game.send p cfg r (F.pk f x) aux) (Step.step pr f parse) (F.state f db x)) obs) =
      assert (Start.unpack (S.observed (S.classical_samples r x aux)) == (r,x,aux)) in
    FStar.Classical.forall_intro_3 each;
    F.exact pr f parse db rng policy hist (Game.send p cfg) obs score;
    Start.sampling rng policy hist;
    eliminate forall (test:S.outcome -> Tot real). D.expect (S.run rng hist) test ==
      D.expect (Start.sample policy h) test with score;
    D.expect_map_as #S.outcome #end_of_turn (Start.sample policy h) (endpoint f p cfg db) obs score in
  FStar.Classical.forall_intro one

private let rec push (#a #b #c:Type0) (d:D.dist a) (f:a -> Tot b) (g:b -> Tot c) (h:a -> Tot c) :
  Lemma (requires forall x. g (f x) == h x)
    (ensures D.map g (D.map f d) == D.map h d) (decreases d) =
  match d with | D.Choice x y | D.Weighted _ x y -> push x f g h; push y f g h | _ -> ()

let native (ticks:pos) (ep:Game.endpoint ticks) (f:X.functions) (p:P.p256_public_function) (av cap:nat)
  (policy:RNG.failure_policy) (h:N.rng_history) :
  Lemma (D.map #S.outcome #(N.quantum Local.local N.Client av cap) (quantum ticks ep f p av cap) (Start.sample policy h) ==
    Local.client_start ep policy h f p av cap) =
  let Local.Client (CK.Tick actual) = ep.pc in
  let d = Start.run policy h f p ep.conn ticks av cap in
  assert (actual == ticks);
  assert (Local.client_start ep policy h f p av cap ==
    D.map #(CK.cursor & N.quantum CS.connection_state N.Client av cap) #(N.quantum Local.local N.Client av cap)
      (Local.retain ep #av #cap) d);
  push #S.outcome #(CK.cursor & N.quantum CS.connection_state N.Client av cap) #(N.quantum Local.local N.Client av cap)
    (Start.sample policy h) (Start.emit f p ep.conn ticks av cap) (Local.retain ep #av #cap) (quantum ticks ep f p av cap)

module Slots = Atlas.KeySchedule.ActiveSharedSlots
module Ho = SSProve.Hoare
module O = SSProve.Oracle

private let preserved (#a:Type0) (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (s:DB.state{Slot.populated f s}) (pk:nat{Slot.slot f s pk}) (k:O.code TLS.Core.request TLS.Core.response a) :
  Lemma (D.supported (E.run k (Step.step pr f parse) s) (Ho.outcome #a (fun _ next -> Slot.slot f next pk))) =
  Slots.suffix pr parse f s k;
  eliminate exists (w:TLS13.Crypto.Spec.x25519_private). s.exponents pk == Some (DH.encode w) /\ Slot.key f w == pk
    with DH.roundtrip (f.public w);
  assert (DH.width pk = 32);
  let each (_:a) (next:DB.state) : Lemma (Slots.preserves f s next ==> Slot.slot f next pk) =
    if Slots.preserves f s next then assert (Some? (s.exponents pk)) in
  FStar.Classical.forall_intro_2 each;
  Ho.join (E.run k (Step.step pr f parse) s) (fun (_:a) later -> Slots.preserves f s later)
    (fun (_:a) later -> Slots.preserves f s later) (fun (_:a) later -> Slot.slot f later pk)

let retained (#a:Type0) (ticks:pos) (ep:Game.endpoint ticks) (f:X.functions) (p:P.p256_public_function)
  (av cap:nat) (db:DB.state{Slot.populated f db}) (o:S.outcome) (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript)
  (k:Game.receipt -> O.code TLS.Core.request TLS.Core.response a)
  (offer:CS.handshake_start{(Game.project (quantum ticks ep f p av cap o)).offer == Some offer})
  (receipt:Game.receipt) (st:DB.state{endpoint f p ep.conn.cs_model.model_config db o == E.Normal (receipt,st)}) :
  Lemma (D.supported (E.run (k receipt) (Step.step pr f parse) st)
    (Ho.outcome #a (fun _ later -> Slot.slot f later (DH.encode offer.CS.start_client_key_share_public)))) =
  let r,x,aux = Start.unpack o in let next = F.state f db x in
  observed ticks ep f p av cap db o;
  introduce forall y. Some? (next.exponents y) /\ DH.width y = 32 ==> Slot.slot f next y with (
      match x with | None -> () | Some sk -> if y = DH.encode (f.public sk) then
        introduce exists (v:TLS13.Crypto.Spec.x25519_private). next.exponents y == Some (DH.encode v) /\ Slot.key f v == y with sk and ());
  preserved pr parse f st (DH.encode offer.CS.start_client_key_share_public) (k receipt)
