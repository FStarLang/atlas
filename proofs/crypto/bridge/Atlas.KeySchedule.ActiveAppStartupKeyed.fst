module Atlas.KeySchedule.ActiveAppStartupKeyed

// A client startup that records an offer has written that offer's exponent.
module Focus = Atlas.KeySchedule.ActiveFocusedStartup
module Game = Atlas.KeySchedule.ActivePairStartupGame
module Step = Atlas.KeySchedule.ActiveFocusedDH
module Slots = Atlas.KeySchedule.ActiveSharedSlots
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module RNG = Atlas.KeySchedule.RandomTrace
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module P = Atlas.KeySchedule.ClientHelloSampling
module CS = TLS13.Spec.StateMachine
module DB = TLS.Components
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module H = SSProve.Hoare

let fresh (r:Game.receipt) (next:DB.state) : prop =
  match r.Game.offer with | None -> True
  | Some v -> Some? (next.exponents (DH.encode v.CS.start_client_key_share_public))

let usable (f:X.functions) (pk:option nat) (st:DB.state) : prop =
  match pk with | None -> True | Some y -> Slot.slot f st y

private let issued (f:X.functions) (p:P.p256_public_function) (cfg:CS.connection_config)
  (r:Focus.draw) (pk:option nat) (aux:Focus.draw) (st:DB.state{usable f pk st}) :
  Lemma (fresh (Game.issued p cfg r pk aux) st) =
  match r,pk,aux with
  | Some _,Some y,Some _ ->
    eliminate exists (v:TLS13.Crypto.Spec.x25519_private). st.exponents y == Some (DH.encode v) /\ Slot.key f v == y
    with DH.roundtrip (f.public v)
  | _,_,_ -> ()

private let third (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (p:P.p256_public_function) (cfg:CS.connection_config) (policy:RNG.failure_policy) (h:Focus.hist)
  (r:Focus.draw) (pk:option nat) (st:DB.state{usable f pk st}) :
  Lemma (H.wp (Focus.third policy h (Game.send p cfg) r pk) (Step.step pr f parse) fresh st) =
  let step = Step.step pr f parse in let d = Focus.coins policy (Focus.extend h (Some? pk)) in
  let k = Game.send p cfg r pk in
  FStar.Classical.forall_intro (fun aux -> issued f p cfg r pk aux st);
  D.supported_all d (fun aux -> H.wp (k aux) step fresh st);
  H.sample d step (fun aux next -> H.wp (k aux) step fresh next) st;
  H.bind (O.sample d) k step fresh st

private let second (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (p:P.p256_public_function) (cfg:CS.connection_config) (policy:RNG.failure_policy) (h0:Focus.hist)
  (r:Focus.draw) (st:DB.state) :
  Lemma (H.wp (Focus.second policy h0 (Game.send p cfg) r) (Step.step pr f parse) fresh st) =
  let step = Step.step pr f parse in let h = Focus.extend h0 (Some? r) in
  let k = Focus.generated policy h (Game.send p cfg) r in
  third pr parse f p cfg policy h r None st;
  let law (x:nat) (next:DB.state{Slot.slot f next x /\ next.stores == st.stores}) :
    Lemma (H.wp (k x) step fresh next) = third pr parse f p cfg policy h r (Some x) next in
  Slots.generated_slot pr parse f st;
  H.call_rule (TLS.Core.Generate DH.group_id) k step (fun x next -> Slot.slot f next x /\ next.stores == st.stores)
    fresh law st

let startup (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:X.functions)
  (p:P.p256_public_function) (cfg:CS.connection_config) (policy:RNG.failure_policy) (h:Focus.hist) (st:DB.state) :
  Lemma (H.wp (Focus.startup policy h (Game.send p cfg)) (Step.step pr f parse) fresh st) =
  let step = Step.step pr f parse in let d = Focus.coins policy h in
  let k = Focus.second policy h (Game.send p cfg) in
  FStar.Classical.forall_intro (fun r -> second pr parse f p cfg policy h r st);
  D.supported_all d (fun r -> H.wp (k r) step fresh st);
  H.sample d step (fun r next -> H.wp (k r) step fresh next) st;
  H.bind (O.sample d) k step fresh st
