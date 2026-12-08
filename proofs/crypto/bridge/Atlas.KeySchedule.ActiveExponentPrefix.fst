module Atlas.KeySchedule.ActiveExponentPrefix

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module FC = Atlas.KeySchedule.ActiveFinishedCut
module SO = Atlas.KeySchedule.ActiveStartupOrigin
module Pair = Atlas.KeySchedule.ActiveOrderedPair
module Selected = Atlas.KeySchedule.ActiveSelectedPair
module HR = Atlas.KeySchedule.ActiveHelloReceipt
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module CL = TLS13.ConnectionLog
module DH = Atlas.KeySchedule.DH
module X = Atlas.KeySchedule.X25519
module B = TLS13.Bytes
module H = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Store = TLS.Components
module Core = TLS.Core
module Crypto = TLS.Crypto
module D = SSProve.Distribution
module E = SSProve.Stopped
module L = FStar.List.Tot

// Only a transition acquiring a native private slot writes an exponent.
// No peer-controlled public value, selected session, or future report is an input.
let seed (t:FC.tick) : GTot (option C.x25519_private) =
  match t with | Cut.Quiet _ -> None | Cut.Ran _ c _ _ _ q ->
    let x = c.local.cs_model.model_handshake in let y = q.local'.cs_model.model_handshake in
    match c.side with
    | N.Client -> (match x.hs_start,y.hs_start with | None,Some s -> s.CS.start_client_key_share_private | _ -> None)
    | N.Server -> (match x.hs_server_selection,y.hs_server_selection with | None,Some s -> s.CS.server_key_share_private | _ -> None)

let key (f:X.functions) (v:C.x25519_private) = DH.encode (f.public v)

let advance (f:X.functions) (s:Store.state) (v:option C.x25519_private) : Store.state =
  match v with | None -> s | Some sk ->
    {s with exponents=(fun a -> if a = key f sk then Some (DH.encode sk) else s.exponents a)}

let writes (f:X.functions) (p:Crypto.primitives) (pol:Store.policy) (s:Store.state) (sk:C.x25519_private) :
  Lemma (Store.step p pol (Store.WriteExponent (key f sk) (DH.encode sk)) s == D.Return (E.Normal ((),advance f s (Some sk)))) =
  assert (Store.step p pol (Store.WriteExponent (key f sk) (DH.encode sk)) s ==
    D.Return (E.Normal ((),advance f s (Some sk)))) by (FStar.Tactics.trefl ())

let rec replay (f:X.functions) (s:Store.state) (ts:list FC.tick) : GTot Store.state =
  match ts with | [] -> s | t::past -> advance f (replay f s past) (seed t)

let slot (f:X.functions) (s:Store.state) (pub:nat) =
  exists (v:C.x25519_private). s.exponents pub == Some (DH.encode v) /\ key f v == pub

let frame (f:X.functions) (s:Store.state) (a:nat) (v:option C.x25519_private) :
  Lemma (requires slot f s a) (ensures slot f (advance f s v) a) =
  match v with | Some sk -> if key f sk = a then
    introduce exists (w:C.x25519_private). (advance f s v).exponents a == Some (DH.encode w) /\ key f w == a with sk and ()
  | None -> ()

let rec installed (f:X.functions) (s:Store.state) (later past:list FC.tick)
  (t:FC.tick) (v:C.x25519_private{seed t == Some v}) :
  Lemma (slot f (replay f s (L.append later (t::past))) (key f v)) (decreases later) =
  match later with
  | [] -> introduce exists (w:C.x25519_private). (replay f s (t::past)).exponents (key f v) == Some (DH.encode w) /\
      key f w == key f v with v and ()
  | h::tail -> installed f s tail past t v; frame f (replay f s (L.append tail (t::past))) (key f v) (seed h)

let client (i:N.sid) (t:FC.tick) (v:CS.handshake_start)
  : Lemma (requires SO.at i v t) (ensures seed t == v.start_client_key_share_private) =
  match t with | Cut.Quiet _ -> false_elim () | Cut.Ran _ c _ _ _ q ->
    eliminate exists (s:TLS13.Impl.Client.HandshakeTrace.step). TLS13.Impl.Client.HandshakeTrace.valid s /\
      s.before == c.local /\ s.after == q.local' /\ SO.sampled s v with (
      match s.action with | TLS13.Impl.Client.HandshakeTrace.Local _ _ _ -> () | _ -> false_elim ())

let server (id sk:B.bytes) (i:N.sid) (t:FC.tick) (s:H.step) (v:CS.handshake_start) (d:B.bytes_of_len 128) out h
  : Lemma (requires HR.matches i s t /\ H.valid id sk s /\ s.action == H.Flight BH.ServerFlightOk d out /\ Pair.derives v d s h)
    (ensures seed t == Some (CL.raw_slice d 32 64)) =
  assert (s.before.cs_model.model_handshake.hs_server_selection == None);
  match t with | Cut.Quiet _ -> false_elim () | Cut.Ran _ _ _ _ _ _ -> ()

let honest (p:Crypto.primitives) (pol:Store.policy) (f:X.functions{X.realizes f}) (s:Store.state)
  (own peer:C.x25519_private) : Lemma (requires slot f s (key f own) /\ slot f s (key f peer))
    (ensures (let x = key f own in let y = key f peer in
      Some? (f.shared own (f.public peer)) /\
      E.run (Core.combine (DH.completion f) x y) (Store.step p pol) s ==
        Store.step p pol (Store.Set TLS.Types.DH None (TLS.Handles.dh_handle x y) true
          {TLS.Store.algorithm=None;TLS.Store.value=Atlas.KeySchedule.Encoding.encode (Some?.v (f.shared own (f.public peer)))}) s)) =
  eliminate exists (a:C.x25519_private). s.exponents (key f own) == Some (DH.encode a) /\ key f a == key f own with (
    eliminate exists (b:C.x25519_private). s.exponents (key f peer) == Some (DH.encode b) /\ key f b == key f peer
    with (Selected.combine p pol f own peer a b s))

let at_flight (p:Crypto.primitives) (pol:Store.policy) (f:X.functions{X.realizes f}) (s:Store.state)
  (client_id server_id:N.sid) (startup flight:FC.tick) (mid past:list FC.tick)
  (v:CS.handshake_start) (op:H.step) (id sk:B.bytes) (d:B.bytes_of_len 128) out h
  : Lemma (requires SO.at client_id v startup /\ HR.matches server_id op flight /\ H.valid id sk op /\
    op.action == H.Flight BH.ServerFlightOk d out /\ Pair.derives v d op h)
    (ensures (let cs = Some?.v v.start_client_key_share_private in let ss = CL.raw_slice d 32 64 in
      let state = replay f s (flight::L.append mid (startup::past)) in
      let x = key f ss in let y = key f cs in
      Some? (f.shared ss (f.public cs)) /\ (let value = Some?.v (f.shared ss (f.public cs)) in
      op.after.cs_model.model_handshake.hs_keys.ks_shared_secret == Some (value <: C.kex_shared_secret_any) /\
      E.run (Core.combine (DH.completion f) x y) (Store.step p pol) state ==
        Store.step p pol (Store.Set TLS.Types.DH None (TLS.Handles.dh_handle x y) true
          {TLS.Store.algorithm=None;TLS.Store.value=Atlas.KeySchedule.Encoding.encode value}) state))) =
  let cs = Some?.v v.start_client_key_share_private in let ss = CL.raw_slice d 32 64 in
  let old = L.append mid (startup::past) in
  client client_id startup v; server id sk server_id flight op v d out h;
  installed f s mid past startup cs;
  frame f (replay f s old) (key f cs) (seed flight);
  installed f s [] old flight ss;
  honest p pol f (replay f s (flight::old)) ss cs;
  C.lemma_x25519_shared_agreement cs ss (C.x25519_public_from_private cs) (C.x25519_public_from_private ss)

module I = Atlas.KeySchedule.ActiveFinishedInstall
module Address = Atlas.KeySchedule.ActiveReportHandle
module F = TLS.OutputFunctionality
module Corr = TLS13.Spec.StateMachine.Correspondence
module Id = TLS13.Spec.StateMachine.KeyIdentifiers
module Mil = Atlas.KeySchedule.ActiveClientMilestone
module Wire = Atlas.KeySchedule.X25519Wire

let wire_key (wire:C.x25519_public) = DH.encode (Wire.canonical wire)

// Only X25519-width keys carry this provenance: Core may also hold hybrid
// KEM exponents, at shares of other widths.
let populated (f:X.functions) (s:Store.state) =
  forall a. Some? (s.exponents a) /\ DH.width a = 32 ==> slot f s a

private let keep_slots (f:X.functions) (s:Store.state{populated f s}) (v:option C.x25519_private)
  : Lemma (populated f (advance f s v)) =
  introduce forall a. Some? ((advance f s v).exponents a) /\ DH.width a = 32 ==> slot f (advance f s v) a with (
    match v with | None -> () | Some sk ->
      if a = key f sk then
        introduce exists (w:C.x25519_private). (advance f s v).exponents a == Some (DH.encode w) /\ key f w == a
        with sk and ()
      else if Some? (s.exponents a) && DH.width a = 32 then frame f s a v)

let rec slots (f:X.functions) (s:Store.state{populated f s}) (ts:list FC.tick)
  : Lemma (populated f (replay f s ts)) (decreases ts) =
  match ts with | [] -> () | t::past -> slots f s past; keep_slots f (replay f s past) (seed t)

let honest_wire (p:Crypto.primitives) (pol:Store.policy) (f:X.functions{X.realizes f})
  (s:Store.state{populated f s}) (own:C.x25519_private) (peer:C.x25519_public)
  : Lemma (requires Some? (s.exponents (key f own)) /\ Some? (s.exponents (wire_key peer)))
    (ensures (let x = key f own in let y = wire_key peer in
      Some? (f.shared own peer) /\
      E.run (Core.combine (DH.completion f) x y) (Store.step p pol) s ==
        Store.step p pol (Store.Set TLS.Types.DH None (TLS.Handles.dh_handle x y) true
          {TLS.Store.algorithm=None;TLS.Store.value=Atlas.KeySchedule.Encoding.encode (Some?.v (f.shared own peer))}) s)) =
  let y = wire_key peer in
  DH.roundtrip (Wire.canonical peer); DH.roundtrip (f.public own);
  assert (slot f s (key f own));
  eliminate exists (b:C.x25519_private). s.exponents y == Some (DH.encode b) /\ key f b == y with (
    DH.roundtrip (Wire.canonical peer); DH.roundtrip (f.public b); Wire.shared own peer;
    honest p pol f s own b)

// The single SHT output once its parent and its public checkpoint are both
// available. It can be later than the first receipt (notably on a client).
let material (x:CS.connection_state) : GTot (option (I.handle & C.x25519_public & C.x25519_public)) =
  let hs = x.cs_model.model_handshake in
  match Address.address hs,hs.hs_client_hello,hs.hs_server_hello,Corr.transcript_checkpoint_bytes Id.TH_SH hs,
    hs.hs_keys.ks_handshake_secret with
  | Some h,Some ch,Some sh,Some _,Some _ ->
    (match CS.client_hello_kex ch C.KexX25519,Mil.server_share sh with
     | Some a,Some b -> Some (h,a,b) | _ -> None)
  | _ -> None

type issuance =
  | NoIssuance
  | Honest : h:I.handle -> issuance
  | NeedsPeerClassification : h:I.handle -> a:C.x25519_public -> b:C.x25519_public -> issuance

let issuance_at (st:Store.state) (t:FC.tick) : GTot issuance =
  match t with | Cut.Quiet _ -> NoIssuance | Cut.Ran _ c _ _ _ q ->
    match material c.local,material q.local' with
    | None,Some (h,a,b) ->
      // The SHT receipt still names the two wire shares. A canonical DH
      // lookup alone does not transport that receipt to a different parent.
      if Some? (st.exponents (DH.encode a)) && Some? (st.exponents (DH.encode b)) then Honest h
      else NeedsPeerClassification h a b
    | _ -> NoIssuance

let matched_request (f:X.functions{X.realizes f}) (s:Store.state)
  (client_id server_id:N.sid) (startup flight:FC.tick) (mid past:list FC.tick)
  (v:CS.handshake_start) (op:H.step) (id sk:B.bytes) (d:B.bytes_of_len 128) out h
  : Lemma (requires SO.at client_id v startup /\ HR.matches server_id op flight /\ H.valid id sk op /\
    op.action == H.Flight BH.ServerFlightOk d out /\ Pair.derives v d op h)
    (ensures issuance_at (replay f s (flight::L.append mid (startup::past))) flight == Honest h) =
  let cs = Some?.v v.start_client_key_share_private in let ss = CL.raw_slice d 32 64 in
  let old = L.append mid (startup::past) in let state = replay f s (flight::old) in
  client client_id startup v; server id sk server_id flight op v d out h;
  installed f s mid past startup cs;
  frame f (replay f s old) (key f cs) (seed flight);
  installed f s [] old flight ss;
  HR.before_flight id sk op d out;
  assert (material op.before == None);
  assert (material op.after == Some (h,f.public cs,f.public ss));
  match flight with | Cut.Quiet _ -> false_elim () | Cut.Ran _ _ _ _ _ _ -> ()

module Target = Atlas.KeySchedule.ActiveTargetMaterial

private let material_address (st:CS.connection_state) (h:I.handle) (u v:C.x25519_public)
  : Lemma (requires material st == Some (h,u,v))
    (ensures (let cp = Corr.transcript_checkpoint_bytes Id.TH_SH st.cs_model.model_handshake in
      Some? cp /\ h == Target.address u v (Some?.v cp))) =
  let hs = st.cs_model.model_handshake in
  match hs.hs_client_hello,hs.hs_server_hello,Corr.transcript_checkpoint_bytes Id.TH_SH hs with
  | Some ch,Some sh,Some _ ->
    (match CS.client_hello_kex ch C.KexX25519,Mil.server_share sh with | Some _,Some _ -> () | _ -> false_elim ())
  | _ -> false_elim ()

private let target_class (s:Store.state) (h:I.handle) (x y:C.x25519_public) (hello:B.bytes)
  (t:FC.tick) (a b:C.x25519_public)
  : Lemma (requires h == Target.address x y hello /\ Some? (s.exponents (DH.encode x)) /\ Some? (s.exponents (DH.encode y)))
    (ensures issuance_at s t =!= NeedsPeerClassification h a b) =
  match t with | Cut.Quiet _ -> () | Cut.Ran _ c _ _ _ q ->
    match material c.local,material q.local' with
    | None,Some (g,u,v) -> if g = h then (
        material_address q.local' g u v;
        Target.same_address u v x y (Some?.v (Corr.transcript_checkpoint_bytes Id.TH_SH q.local'.cs_model.model_handshake)) hello)
    | _ -> ()

// After the matched server flight, neither endpoint of its DH handle can
// disappear from the exponent table, even in another session's drive.
let later_issuance (f:X.functions{X.realizes f}) (base:Store.state)
  (client_id server_id:N.sid) (startup flight:FC.tick) (mid old:list FC.tick)
  (v:CS.handshake_start) (op:H.step) (id sk:B.bytes) (d:B.bytes_of_len 128) out h
  (later:list FC.tick) (t:FC.tick) (a b:C.x25519_public)
  : Lemma (requires SO.at client_id v startup /\ HR.matches server_id op flight /\ H.valid id sk op /\
    op.action == H.Flight BH.ServerFlightOk d out /\ Pair.derives v d op h)
    (ensures (let ts = t::L.append later (flight::L.append mid (startup::old)) in
      issuance_at (replay f base ts) t =!= NeedsPeerClassification h a b)) =
  let cs = Some?.v v.start_client_key_share_private in let ss = CL.raw_slice d 32 64 in
  let older = L.append mid (startup::old) in let tail = t::later in
  client client_id startup v; server id sk server_id flight op v d out h;
  installed f base tail older flight ss;
  let prefix = L.append tail (flight::mid) in
  FStar.List.Tot.Properties.append_assoc tail (flight::mid) (startup::old);
  installed f base prefix old startup cs;
  let state = replay f base (L.append tail (flight::older)) in
  let cp = Some?.v (Corr.transcript_checkpoint_bytes Id.TH_SH op.after.cs_model.model_handshake) in
  target_class state h (f.public cs) (f.public ss) cp t a b
