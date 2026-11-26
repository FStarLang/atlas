module Atlas.KeySchedule.ActiveHandleNonce

module H = TLS.Handles
module I = Atlas.KeySchedule.ActiveFinishedInstall
module A = Atlas.KeySchedule.ActiveReportHandle
module P = Atlas.KeySchedule.ActiveRefreshPrediction
module E = Atlas.KeySchedule.Encoding
module T = Atlas.KeySchedule.Transcript
module CP = Atlas.KeySchedule.Checkpoints
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Sem = TLS13.Wire.Semantics
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module L = FStar.List.Tot
module Seq = FStar.Seq
module D = SSProve.Distribution
module RT = TLS13.Crypto.RandomTrace
module R = Atlas.KeySchedule.RandomTrace
open FStar.Real

let hellos (h:I.handle) =
  match h with
  | H.Expand _ _ _ args -> T.hellos (E.to_bytes args)
  | _ -> None

let nonce (h:I.handle) : GTot (option P.nonce) =
  match hellos h with | Some (_,sh) -> Sem.serverHello_random sh | None -> None

private let args (x y:nat) (bytes:B.bytes) : Lemma (
  match I.address x y (E.from_bytes bytes) with
  | H.Expand _ _ _ t -> E.to_bytes t == bytes | _ -> False) =
  let r = Atlas.KeySchedule.NoPSKExecution.make_nodes x y (E.from_bytes bytes) [] in
  assert (r.server_handshake == Atlas.KeySchedule.Plan.ExpandNode TLS.Types.SHT
    (Atlas.KeySchedule.Plan.address r.handshake) (E.from_bytes bytes));
  E.bytes_inverse bytes

let recover (hs:CS.handshake_state) (ch:TLS13.Wire.Generated.ClientHello.clientHello)
  (sh:TLS13.Wire.Generated.ServerHello.serverHello) (h:I.handle)
  : Lemma (requires hs.hs_client_hello == Some ch /\ hs.hs_server_hello == Some sh /\
      CP.parseback (M.ClientHello ch) /\ CP.parseback (M.ServerHello sh) /\ A.address hs == Some h)
    (ensures hellos h == Some (ch,sh) /\ nonce h == Sem.serverHello_random sh) =
  let bytes = B.append (W.serialize_handshake (M.ClientHello ch)) (W.serialize_handshake (M.ServerHello sh)) in
  assert (Corr.transcript_checkpoint_bytes Id.TH_SH hs == Some bytes);
  CP.hello_prefix ch sh Seq.empty;
  Seq.append_empty_r bytes;
  assert (T.hellos bytes == Some (ch,sh));
  E.bytes_inverse bytes;
  match CS.client_hello_kex ch C.KexX25519,Atlas.KeySchedule.ActiveClientMilestone.server_share sh with
  | Some x,Some y ->
    let nodes = Atlas.KeySchedule.NoPSKExecution.make_nodes
      (Atlas.KeySchedule.DH.encode x) (Atlas.KeySchedule.DH.encode y) (E.from_bytes bytes) [] in
    assert (h == Atlas.KeySchedule.Plan.address nodes.server_handshake);
    args (Atlas.KeySchedule.DH.encode x) (Atlas.KeySchedule.DH.encode y) bytes;
    (match h with | H.Expand _ _ _ t -> assert (E.to_bytes t == bytes) | _ -> false_elim ())
  | _ -> false_elim ()

module HT = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Prod = Atlas.KeySchedule.ServerHelloProduction
module CL = TLS13.ConnectionLog
module CM = TLS13.Impl.ConnectionState.Model

let flight (id sk:B.bytes) (s:HT.step{HT.valid id sk s}) (d:P.material) (out:BH.flight_output) (h:I.handle)
  : Lemma (requires s.action == HT.Flight BH.ServerFlightOk d out /\
      s.after.cs_model.model_handshake.hs_client_hello == s.before.cs_model.model_handshake.hs_client_hello /\
      s.after.cs_model.model_handshake.hs_server_hello == Some (Prod.message s.before d) /\
      A.address s.after.cs_model.model_handshake == Some h)
    (ensures nonce h == Some (Seq.slice d 0 32) /\
      (exists ch. s.after.cs_model.model_handshake.hs_client_hello == Some ch /\
        hellos h == Some (ch,Prod.message s.before d))) =
  reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced;
  Atlas.KeySchedule.ActiveServerOffer.reachable s.before;
  let sh = Prod.message s.before d in let rnd = CL.raw_slice d 0 32 in
  let pk = C.x25519_public_from_private (CL.raw_slice d 32 64) in
  let sh' = TLS13.Impl.Server.Send.mk_server_hello_witness TLS13.Wire.Generated.NamedGroup.X25519
    rnd pk (CM.stored_client_hello_session_id s.before) (CM.server_selected_suite s.before) in
  assert (sh == sh');
  Seq.lemma_eq_elim (Some?.v (Sem.serverHello_random sh)) rnd;
  W.lemma_serverHello_representable sh;
  CP.representable_server sh;
  recover s.after.cs_model.model_handshake (Some?.v s.before.cs_model.model_handshake.hs_client_hello) sh h

let rec predictions (hs:list I.handle) : GTot (xs:list P.nonce{L.length xs <= L.length hs}) =
  match hs with | [] -> [] | h::tail -> (match nonce h with
  | Some n -> n::predictions tail | None -> predictions tail)

let rec covers (hs:list I.handle) (h:I.handle) (n:P.nonce)
  : Lemma (requires L.memP h hs /\ nonce h == Some n) (ensures L.mem n (predictions hs)) (decreases hs) =
  match hs with | [] -> false_elim () | x::tail ->
    if x <> h then covers tail h n;
    match nonce x with | None | Some _ -> ()

// The action may branch on every part of the refresh draw, including its
// failure. The implication is needed only on draws it actually scores.
let bound (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:RT.trace)
  (prior:list I.handle) (event:option P.material -> Tot bool)
  : Lemma (requires not (event None) /\ (forall (v:P.material). event (Some v) ==>
      (exists h. L.memP h prior /\ nonce h == Some (Seq.slice v 0 32))))
    (ensures D.probability (rng history 128) event <=. of_int (L.length prior) *. SSProve.Word.point_mass 256) =
  let xs = predictions prior in
  let one (d:option P.material) : Lemma (D.indicator event d <=. D.indicator (P.predicted xs) d) =
    match d with | None -> () | Some v ->
      if event d then
        eliminate exists h. L.memP h prior /\ nonce h == Some (Seq.slice v 0 32)
        with (covers prior h (Seq.slice v 0 32)) in
  FStar.Classical.forall_intro one;
  D.supported_all (rng history 128) (fun d -> D.indicator event d <=. D.indicator (P.predicted xs) d);
  D.expect_mono (rng history 128) (D.indicator event) (D.indicator (P.predicted xs));
  P.bound rng policy history xs;
  SSProve.Word.point_mass_bounds 256

let native_bound (rng:R.source) (policy:R.failure_policy{R.per_call rng policy}) (history:RT.trace)
  (id sk:B.bytes) (prior:list I.handle) (event:option P.material -> Tot bool)
  : Lemma (requires not (event None) /\ (forall (d:P.material). event (Some d) ==>
      (exists (s:HT.step) out h. HT.valid id sk s /\ s.action == HT.Flight BH.ServerFlightOk d out /\
        s.after.cs_model.model_handshake.hs_client_hello == s.before.cs_model.model_handshake.hs_client_hello /\
        s.after.cs_model.model_handshake.hs_server_hello == Some (Prod.message s.before d) /\
        A.address s.after.cs_model.model_handshake == Some h /\ L.memP h prior)))
    (ensures D.probability (rng history 128) event <=. of_int (L.length prior) *. SSProve.Word.point_mass 256) =
  let one (d:P.material) : Lemma (event (Some d) ==>
    (exists h. L.memP h prior /\ nonce h == Some (Seq.slice d 0 32))) =
    if event (Some d) then
      eliminate exists (s:HT.step) out h. HT.valid id sk s /\ s.action == HT.Flight BH.ServerFlightOk d out /\
        s.after.cs_model.model_handshake.hs_client_hello == s.before.cs_model.model_handshake.hs_client_hello /\
        s.after.cs_model.model_handshake.hs_server_hello == Some (Prod.message s.before d) /\
        A.address s.after.cs_model.model_handshake == Some h /\ L.memP h prior
      with (flight id sk s d out h;
        introduce exists t. L.memP t prior /\ nonce t == Some (Seq.slice d 0 32) with h and ()) in
  FStar.Classical.forall_intro one;
  bound rng policy history prior event
