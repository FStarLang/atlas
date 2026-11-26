module Atlas.KeySchedule.ActiveRefreshInterpreter

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module B = TLS13.Bytes
module U = Atlas.KeySchedule.Entropy
module Ty = TLS13.Types
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module K = Atlas.KeySchedule.ActiveServerClock
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module F = Atlas.KeySchedule.ActiveClassicalFlight
module H = Atlas.KeySchedule.ActiveHybridServerFlight
module R = Atlas.KeySchedule.ActiveServerRefreshRefusal
module Reader = Atlas.KeySchedule.ActiveServerHelloIngress
module Entry = Atlas.KeySchedule.ActiveEndpointHelloIngress
module Flight = Atlas.KeySchedule.ActiveEndpointClassicalFlight
module W = Atlas.KeySchedule.ActiveWriteInterpreter
module RNG = Atlas.KeySchedule.RandomTrace
module DH = Atlas.KeySchedule.X25519
module P = Atlas.KeySchedule.ClientHelloSampling

type leaf = id:B.bytes{C.credential_signature_scheme id == Ty.Ecdsa_secp256r1_sha256}
let rec lookup (xs:list leaf) (id:B.bytes) :
  Tot (ok:bool{ok ==> C.credential_signature_scheme id == Ty.Ecdsa_secp256r1_sha256}) (decreases xs) =
  match xs with | [] -> false | x::tl -> x = id || lookup tl id

let rec leaves (d:N.directory) : Tot (list leaf) (decreases d) =
  match d with | [] -> [] | (_,cred)::tl -> C.lemma_credential_signature_scheme_def cred.identity; cred.identity::leaves tl

let rec registered (d:N.directory) (id:B.bytes) :
  Lemma (lookup (leaves d) id == R.registered d id) (decreases d) =
  match d with | [] -> () | (_,cred)::tl -> if cred.identity <> id then registered tl id

private let active (known:R.registry) (ep:E.local) =
  match ep.pc with | E.Server (K.Tick ticks) -> ticks > 0 && F.ready_for known ep.conn &&
    ep.physical = B.append ep.conn.cs_wire_log.raw_received ep.ahead | _ -> false

private let gates (d:N.directory) (ep:E.local) :
  Lemma (let known = lookup (leaves d) in R.selected_for known ep == R.selected d ep /\
    (active known ep && BH.uses_hybrid_flight ep.conn) == H.selected d ep /\
    (active known ep && not (BH.uses_hybrid_flight ep.conn)) == F.selected d ep) =
  match ep.conn.cs_model.model_config.config_server with | None -> () | Some cfg -> registered d cfg.server_credential_identity

private let emit (known:R.registry) (f:F.functions) (hy:H.functions) (x:DH.functions) (p:P.p256_public_function)
  (ep:E.local{active known ep}) (av cap:nat) (v:F.draw) : q:N.quantum E.local N.Server av cap{q.attempts == []} =
  let E.Server (K.Tick ticks) = ep.pc in
  if BH.uses_hybrid_flight ep.conn then H.public_issue hy ep av cap v
  else E.retain_server ep (F.public_result f x p ep.conn ticks av cap v)

private let emit_ (known:R.registry) (f:F.functions) (hy:H.functions) (x:DH.functions) (p:P.p256_public_function)
  (ep:E.local{active known ep}) (av cap:nat) (v:F.draw) : N.quantum E.local N.Server av cap =
  emit known f hy x p ep av cap v

private let draw (known:R.registry) (f:F.functions) (hy:H.functions) (x:DH.functions) (p:P.p256_public_function)
  (ep:E.local{active known ep}) (av cap:nat) (w:D.weight) :
  d:N.law (N.quantum E.local N.Server av cap){D.supported d (fun q -> q.attempts == []) /\
    d == D.map (emit_ known f hy x p ep av cap) (U.attempt 128 w)} =
  let base = U.attempt 128 w in let run = emit_ known f hy x p ep av cap in
  U.attempt_normalized 128 w; D.expect_map_as base run (fun _ -> 1.0R) (fun _ -> 1.0R);
  let ok (q:N.quantum E.local N.Server av cap) = q.attempts == [] in
  let one (v:F.draw) : Lemma (ok (run v)) = let _ = emit known f hy x p ep av cap v in () in
  FStar.Classical.forall_intro one; D.supported_all base (fun v -> ok (run v)); D.supported_map base run ok;
  D.bind_ext base (fun v -> D.Return (run v)) (fun v -> D.Return (emit_ known f hy x p ep av cap v));
  D.map run base

let op (xs:list leaf) (reader:Reader.reader) (f:F.functions) (hy:H.functions)
  (x:DH.functions) (p:P.p256_public_function) (policy:RNG.failure_policy) : W.ordinary =
  fun r ep h bytes cap work ->
    match r as side returns (option (d:N.law (N.quantum E.local side (B.length bytes) cap){
      D.supported d (fun q -> q.attempts == [] \/ side == N.Client)})) with
    | N.Client -> None
    | N.Server -> let known = lookup xs in
      if Reader.selected ep then Some (D.Return (Reader.issue reader ep bytes cap))
      else if R.selected_for known ep then (
        let ok (q:N.quantum E.local N.Server (B.length bytes) cap) = q.attempts == [] in
        R.mapped_support ep (B.length bytes) cap (policy h 128) ok (fun v -> let _ = R.issue ep (B.length bytes) cap v in ());
        let d = R.law policy h ep (B.length bytes) cap work in
        D.supported_mono d ok (fun q -> q.attempts == [] \/ N.Server == N.Client); Some d)
      else if active known ep then (
        let d = draw known f hy x p ep (B.length bytes) cap (policy h 128) in
        D.supported_mono d (fun q -> q.attempts == []) (fun q -> q.attempts == [] \/ N.Server == N.Client); Some d)
      else None

private let agrees (d:N.directory) (f:F.functions) (hy:H.functions) (x:DH.functions) (p:P.p256_public_function)
  (ep:E.local{active (lookup (leaves d)) ep}) (av cap:nat) (w:pos) (policy:RNG.failure_policy) (h:N.rng_history) :
  Lemma (requires F.selected d ep \/ H.selected d ep)
    (ensures draw (lookup (leaves d)) f hy x p ep av cap (policy h 128) ==
      (if F.selected d ep then F.law d f x p policy h ep av cap w else H.law d hy policy h ep av cap w)) =
  let known = lookup (leaves d) in let base = U.attempt 128 (policy h 128) in let run = emit_ known f hy x p ep av cap in
  let out = draw known f hy x p ep av cap (policy h 128) in
  D.bind_ext base (fun v -> D.Return (run v)) (fun v -> D.Return (emit_ known f hy x p ep av cap v));
  assert (out == D.map (emit_ known f hy x p ep av cap) (U.attempt 128 (policy h 128)));
  assert (out == D.map run base);
  let E.Server (K.Tick ticks) = ep.pc in
  if F.selected d ep then (
    let real = F.emit d f x p ep av cap in
    let one (v:F.draw) : Lemma (run v == real v) = () in
    FStar.Classical.forall_intro one; D.bind_ext base (fun v -> D.Return (run v)) (fun v -> D.Return (real v));
    let a = F.law d f x p policy h ep av cap w in assert (a == F.mapped d f x p ep av cap (policy h 128));
    D.bind_ext base (fun v -> D.Return (real v)) (fun v -> D.Return (F.emit d f x p ep av cap v));
    assert (a == D.map real base))
  else (
    let real = H.emit d hy ep av cap in
    let one (v:F.draw) : Lemma (run v == real v) = () in
    FStar.Classical.forall_intro one; D.bind_ext base (fun v -> D.Return (run v)) (fun v -> D.Return (real v));
    let a = H.law d hy policy h ep av cap w in
    D.bind_ext base (fun v -> D.Return (real v)) (fun v -> D.Return (H.emit d hy ep av cap v));
    assert (a == D.map (H.emit d hy ep av cap) (U.attempt 128 (policy h 128)));
    assert (a == D.map real base))

let law (d:N.directory) (reader:Reader.reader) (f:F.functions) (hy:H.functions) (x:DH.functions) (p:P.p256_public_function)
  (policy:RNG.failure_policy) (tail:N.kernel E.local) :
  Lemma (W.dispatches (op (leaves d) reader f hy x p policy)
    (Entry.dispatcher reader d policy (Flight.dispatch d f x p policy (H.kernel d hy policy tail))) tail) =
  let k = Entry.dispatcher reader d policy (Flight.dispatch d f x p policy (H.kernel d hy policy tail)) in
  let pick = op (leaves d) reader f hy x p policy in
  introduce forall (r:N.role) ep h bytes cap (w:pos). k.drive r ep h bytes cap w ==
    (match pick r ep h bytes cap w with | None -> tail.drive r ep h bytes cap w | Some dist -> dist)
  with (match r with | N.Client -> () | N.Server ->
    gates d ep;
    if Reader.selected ep then () else if R.selected d ep then ()
    else if F.selected d ep || H.selected d ep then agrees d f hy x p ep (B.length bytes) cap w policy h else ())
