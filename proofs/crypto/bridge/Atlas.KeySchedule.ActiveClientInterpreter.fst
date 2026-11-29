module Atlas.KeySchedule.ActiveClientInterpreter

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Offer = Atlas.KeySchedule.ActiveNamedOfferLaw
module M = Atlas.KeySchedule.ActiveOnlineReport
module Write = Atlas.KeySchedule.ActiveWriteInterpreter
module Binding = Atlas.KeySchedule.ActiveLiveBinding
module A = Atlas.KeySchedule.ActiveSigningAudit
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module V = Atlas.KeySchedule.ClientSignature
module T = Atlas.KeySchedule.ActiveTranscriptBounds
module U = Atlas.KeySchedule.ActiveCredentialUnion
module B = TLS13.Bytes
module D = SSProve.Distribution
module SZ = FStar.SizeT
module L = FStar.List.Tot

type client_drive = ep:E.local -> h:N.rng_history -> bytes:B.bytes -> cap:nat -> work:nat ->
  Tot (d:N.law (N.quantum E.local N.Client (B.length bytes) cap){D.supported d (fun q -> L.length q.attempts <= work)})

let client (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:EP.parameters pub time n) (tail:N.kernel E.local) =
  Offer.kernel f.profiles (EP.after_offer f tail)

// The client simulator never needs a credential directory or a server secret.
private let public_tail (run:client_drive) (blank:E.local) : N.kernel E.local =
  let drive (r:N.role) (ep:E.local) (h:N.rng_history) (bytes:B.bytes) (cap work:nat) =
    match r as side returns (d:N.law (N.quantum E.local side (B.length bytes) cap){D.supported d (fun q -> L.length q.attempts <= work)}) with
    | N.Client -> run ep h bytes cap work
    | N.Server -> D.Return {N.local'=ep;consumed=0;emitted=B.empty;draws=[];attempts=[];milestones=[];outcome=N.Failure} in
  {N.credentials=[];init_client=(fun _ -> blank);init_server=(fun _ _ -> blank);drive}

let op (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:EP.parameters pub time n) (run:client_drive) : Write.ordinary =
  fun r ep h bytes cap work ->
    match r as side returns (option (d:N.law (N.quantum E.local side (B.length bytes) cap){
      D.supported d (fun q -> q.attempts == [] \/ side == N.Client)})) with
    | N.Server -> None
    | N.Client ->
      let d = (client f (public_tail run ep)).drive N.Client ep h bytes cap work in
      D.supported_all d (fun q -> q.attempts == [] \/ N.Client == N.Client); Some d

let matches (run:client_drive) (tail:N.kernel E.local) =
  forall ep h bytes cap work. tail.drive N.Client ep h bytes cap work == run ep h bytes cap work

private let pass (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:EP.parameters pub time n) (tail:N.kernel E.local)
  (ep:E.local) (h:N.rng_history) (bytes:B.bytes) (cap work:nat) :
  Lemma ((client f tail).drive N.Server ep h bytes cap work == tail.drive N.Server ep h bytes cap work) = ()

module Direct = Atlas.KeySchedule.ActiveProtectedRecordStep
module Drain = Atlas.KeySchedule.ActiveClientProtectedDrain
module Fin = Atlas.KeySchedule.ActiveClientAcceptanceLaw
module Sign = Atlas.KeySchedule.ActiveClientSignatureLaw
module Chain = Atlas.KeySchedule.ActiveClientValidationLaw
module Install = Atlas.KeySchedule.ActiveClientInstallLaw
module Derive = Atlas.KeySchedule.ActiveClientDerivationLaw
module OfferLaw = Atlas.KeySchedule.ActiveClientOfferLaw

private let same (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:EP.parameters pub time n) (k j:N.kernel E.local)
  (ep:E.local) (h:N.rng_history) (bytes:B.bytes) (cap work:nat) :
  Lemma (requires k.drive N.Client ep h bytes cap work == j.drive N.Client ep h bytes cap work)
    (ensures (client f k).drive N.Client ep h bytes cap work == (client f j).drive N.Client ep h bytes cap work) =
  let eq (x y:N.kernel E.local) = x.drive N.Client ep h bytes cap work == y.drive N.Client ep h bytes cap work in
  let tools = EP.drain_tools f in
  assert (eq (EP.inner f k) (EP.inner f j));
  let direct x = Direct.kernel tools f.open_record (EP.widths f) f.read_budget (EP.inner f x) in
  assert (eq (direct k) (direct j));
  assert (eq (EP.protected_io f k) (EP.protected_io f j));
  let fin x = Fin.kernel f.protected.installs f.protected.finished f.point (EP.protected_io f x) in
  assert (eq (fin k) (fin j));
  let sign x = Sign.kernel f.signature (fin x) in assert (eq (sign k) (sign j));
  let chain x = Chain.by_name f.chains (sign x) in assert (eq (chain k) (chain j));
  let install x = Install.kernel f.protected.installs (chain x) in assert (eq (install k) (install j));
  assert (eq (EP.after_offer f k) (EP.after_offer f j));
  let p = f.profiles ep.conn.cs_model.model_config.config_server_name in
  assert (eq (OfferLaw.prefix p (EP.after_offer f k)) (OfferLaw.prefix p (EP.after_offer f j)))

let law (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:EP.parameters pub time n) (run:client_drive)
  (tail:N.kernel E.local{matches run tail}) :
  Lemma (Write.dispatches (op f run) (client f tail) tail) =
  let k = client f tail in
  introduce forall (r:N.role) ep h bytes cap (work:pos). k.drive r ep h bytes cap work ==
    (match op f run r ep h bytes cap work with | Some d -> d | None -> tail.drive r ep h bytes cap work)
  with (match r with | N.Server -> pass f tail ep h bytes cap work
    | N.Client ->
      eliminate forall x hist data c w. tail.drive N.Client x hist data c w == run x hist data c w with ep h bytes cap work;
      let public = public_tail run ep in
      assert (public.drive N.Client ep h bytes cap work == tail.drive N.Client ep h bytes cap work);
      same f tail public ep h bytes cap work)
