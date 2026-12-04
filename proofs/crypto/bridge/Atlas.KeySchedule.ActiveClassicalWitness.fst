module Atlas.KeySchedule.ActiveClassicalWitness

// Non-vacuity of the configuration premises of the classical theorems.
// `witness` builds a `S.checked` provision with `HB.configured` from concrete
// parameters, a concrete reduction helper and a stalling client residue,
// given a server fallback satisfying `serves` for the states that the
// concrete endpoint layers do not handle. `any` supplies the idle fallback,
// which serves for every trusted, bounded directory (`Source.acts` admits
// stutter steps), so the premises hold unconditionally.

module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module B = TLS13.Bytes
module SZ = FStar.SizeT
module L = FStar.List.Tot
module CS = TLS13.Spec.StateMachine
module S = Atlas.KeySchedule.ActiveClassicalSampled
module HB = Atlas.KeySchedule.ActiveClassicalHandshakeBound
module Pub = Atlas.KeySchedule.ActiveSampledSignature
module Sec = Atlas.KeySchedule.ActivePairNativeSecurity
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module A = Atlas.KeySchedule.ActiveAliases
module U = Atlas.KeySchedule.ActiveCredentialUnion
module Scheduler = Atlas.KeySchedule.ActiveCredentialScheduler
module Init = Atlas.KeySchedule.ActiveEndpointInitialization
module Pre = Atlas.KeySchedule.ActiveClassicalPreplay
module Sig = Atlas.KeySchedule.ActiveSignatureGame
module Audit = Atlas.KeySchedule.ActiveSigningAudit
module Mon = Atlas.KeySchedule.ActiveOnlineReport
module Live = Atlas.KeySchedule.ActiveGuardedLiveSource
module P = Atlas.KeySchedule.ActiveTraceProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Server = Atlas.KeySchedule.ActiveClassicalServerProjection
module Offer = Atlas.KeySchedule.ActiveClientOfferProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Source = Atlas.KeySchedule.ActiveSigningSource
module Client = Atlas.KeySchedule.ActiveClientInterpreter
module Interpreter = Atlas.KeySchedule.ActiveEndpointInterpreter
module Refresh = Atlas.KeySchedule.ActiveRefreshInterpreter
module Write = Atlas.KeySchedule.ActiveWriteInterpreter
module Finish = Atlas.KeySchedule.ActiveServerFinishedInterpreter
module Read = Atlas.KeySchedule.ActiveServerFinishedIngress
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module Cert = Atlas.KeySchedule.ClientCertificate
module Prog = Atlas.KeySchedule.ActiveCredentialProgram
module Prefix = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
module J = Atlas.KeySchedule.ActiveJointHistory
module NR = Atlas.KeySchedule.ActiveNativeReport
module Q = SSProve.QueryBound

// A quantum that leaves the endpoint unchanged and reports nothing.
let idle (#s:Type0) (r:N.role) (x:s) (av cap:nat) : N.quantum s r av cap =
  {N.local'=x;consumed=0;emitted=B.empty;outcome=N.Failure;draws=[];attempts=[];milestones=[]}

// The reference kernel: the initializers of the endpoint, with an idle drive.
let spec_for (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t) : N.kernel CS.connection_state =
  let init = Init.init fuel time pub in
  let drive (r:N.role) (st:CS.connection_state) (_:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (law:N.law (N.quantum CS.connection_state r (B.length input) cap){D.supported law (fun q -> L.length q.attempts <= work)}) =
    D.Return (idle r st (B.length input) cap) in
  {N.credentials=d;init_client=(fun name -> E.project (init.client name));
   init_server=(fun name cred -> E.project (init.server name cred.N.identity cred.N.verification_point));drive}

// The residue: the client stalls (the concrete client layers handle every
// handshake stage before it) and the server uses the supplied fallback.
let base (sv:N.kernel E.local) : N.kernel E.local =
  let drive (r:N.role) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (law:N.law (N.quantum E.local r (B.length input) cap){D.supported law (fun q -> L.length q.attempts <= work)}) =
    match r as side returns (law:N.law (N.quantum E.local side (B.length input) cap){
      D.supported law (fun q -> L.length q.attempts <= work)}) with
    | N.Client -> D.Return (idle N.Client ep (B.length input) cap)
    | N.Server -> sv.drive N.Server ep h input cap work in
  {sv with N.drive=drive}

let client : Client.client_drive = fun ep _ bytes cap _ -> D.Return (idle N.Client ep (B.length bytes) cap)

let run (#c:pos) (srv:Mon.drive E.local c) : Mon.drive E.local c =
  fun i cell h bytes cap fuel budget resume ->
    match cell.N.side with
    | N.Server -> srv i cell h bytes cap fuel budget resume
    | N.Client -> let p = resume (idle cell.N.side cell.N.local (B.length bytes) cap) in
      Q.monotone p budget (budget+fuel); p

let contracted (spec:N.kernel CS.connection_state) (r:N.role) (ep:E.local) (h:N.rng_history) (bytes:B.bytes) (cap w:nat)
  (q:N.quantum E.local r (B.length bytes) cap) : prop =
  Server.domain spec r q.N.local' /\ Source.contract spec r (E.project ep) h bytes cap w (P.quantum E.project q)

// What the server fallback must satisfy, on server cells only.
let serving (spec:N.kernel CS.connection_state) (sv:N.kernel E.local) =
  forall (ep:E.local) (h:N.rng_history) (bytes:B.bytes) (cap w:nat). Server.domain spec N.Server ep ==>
    D.supported (sv.drive N.Server ep h bytes cap w) (contracted spec N.Server ep h bytes cap w)

let serves (#c:pos) (spec:N.kernel CS.connection_state) (keys:U.provisioning c)
  (input:Prefix.cv_input TB.limit) (v:V.verifier) (sv:N.kernel E.local) (srv:Mon.drive E.local c) =
  serving spec sv /\
  (forall i (cell:N.cell E.local{cell.N.side == N.Server}) hist bytes cap (fuel:pos).
    D.supported (sv.drive cell.N.side cell.N.local hist bytes cap fuel) (fun q -> NR.fits TB.limit (J.batch i cell q))) /\
  (forall i (cell:N.cell E.local{cell.N.side == N.Server}) hist bytes cap (fuel:pos) budget
    (resume:N.quantum E.local cell.N.side (B.length bytes) cap -> Scheduler.bounded TB.limit c budget)
    (st:U.state TB.limit c) test.
    Live.guard (Server.domain spec) E.project spec cell.N.side cell.N.intended cell.N.local ==>
    D.expect (Prog.play keys input v (srv i cell hist bytes cap fuel budget resume) st) test ==
    D.expect (sv.drive cell.N.side cell.N.local hist bytes cap fuel)
      (fun q -> D.expect (Prog.play keys input v (resume q) (Audit.signed keys i cell q st)) test))

let rec name_bound (d:N.directory) : Tot (k:nat{forall name cred. N.lookup name d == Some cred ==> B.length name <= k})
  (decreases d) =
  match d with
  | [] -> 0
  | (n,_)::tl -> let k = name_bound tl in if B.length n <= k then k else B.length n

// Concrete parameters: every field is the verified concrete instance.
let tools (pub:N.public_setup) (time:SZ.t) (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (names:nat)
  (q:Sec.parameters) : GTot (EP.parameters pub time TB.limit) =
  {EP.profiles=Atlas.KeySchedule.ActiveNamedOfferLaw.concrete pub time 0sz width other B.empty B.empty;
   reader=Atlas.KeySchedule.ActiveServerHelloIngress.concrete width 1sz;
   hello=Atlas.KeySchedule.ActiveClassicalFlight.concrete ();
   hybrid=Atlas.KeySchedule.ActiveHybridServerFlight.concrete ();
   protected=Atlas.KeySchedule.ActiveServerFlightLaw.concrete TB.limit;
   names;leaf_bound=Cert.wire_bound;room=0;
   chains=Atlas.KeySchedule.ActiveClientValidationLaw.named_concrete pub time names 0;
   signature=Atlas.KeySchedule.ActiveClientSignatureLaw.concrete Cert.wire_bound;
   point=Atlas.KeySchedule.ActiveClientAcceptanceLaw.concrete Cert.wire_bound;
   parser=Atlas.KeySchedule.ActiveFragment.concrete 16640;
   mac=Atlas.KeySchedule.Finished.concrete TB.limit;
   cv_input=Atlas.KeySchedule.ClientAuthenticationInput.concrete TB.limit;
   open_record=Atlas.KeySchedule.ActiveProtectedOpening.concrete ();
   read_budget=None;x=q.Sec.m.f;p256=q.pub;
   policy=Atlas.KeySchedule.ActivePairRefreshSelect.fresh;
   client_finished=Atlas.KeySchedule.ActiveClientFinishedLaw.concrete TB.limit}

let interpreter (#pub:N.public_setup) (#time:SZ.t) (#c:pos) (keys:U.provisioning c) (bs:list (A.binding keys))
  (f:EP.parameters pub time TB.limit) (s:HB.settings) (srv:Mon.drive E.local c) (_:unit{not TLS13.KEX.client_offers_hybrid}) =
  Interpreter.run f (L.map (Scheduler.publish keys) bs) (Refresh.leaves (A.directory bs)) client
    (Write.drive (Finish.op f s.HB.decoder s.width s.other) (run srv)) ()

let helpers (#pub:N.public_setup) (#time:SZ.t) (#c:pos) (keys:U.provisioning c) (bs:list (A.binding keys))
  (fuel:SZ.t) (f:EP.parameters pub time TB.limit) (s:HB.settings) (srv:Mon.drive E.local c)
  (u:unit{not TLS13.KEX.client_offers_hybrid}) =
  Pub.native_helpers (Sig.verifier_limit keys bs) E.project (fun _ -> L.map (Scheduler.publish keys) bs)
    (fun pub -> Init.init fuel time pub) (fun _ -> interpreter keys bs f s srv u)

let matches (sv:N.kernel E.local) : Lemma (Client.matches client (base sv)) = ()

let fits (#c:pos) (spec:N.kernel CS.connection_state) (keys:U.provisioning c) (input:Prefix.cv_input TB.limit)
  (v:V.verifier) (sv:N.kernel E.local) (srv:Mon.drive E.local c) :
  Lemma (requires serves spec keys input v sv srv) (ensures Audit.fits_kernel (base sv)) =
  let k = base sv in
  let all = introduce forall i (cell:N.cell E.local) hist bytes cap (fuel:pos).
    D.supported (k.drive cell.N.side cell.N.local hist bytes cap fuel) (fun q -> NR.fits TB.limit (J.batch i cell q))
  with (match cell.N.side with | N.Client -> () | N.Server -> ()) in
  assert (Audit.fits_kernel k) by (FStar.Tactics.norm [delta_only [`%Audit.fits_kernel]]; FStar.Tactics.exact (quote all))

let offers (sv:N.kernel E.local) : Lemma (Guard.implements Offer.domain (base sv) E.project Check.spec) =
  let all = introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (bs:B.bytes) (cap w:nat). Offer.domain r ep ==>
    D.supported ((base sv).drive r ep h bs cap w) (fun q -> Offer.domain r q.N.local' /\
      Check.spec r (E.project ep) h bs cap w (P.quantum E.project q))
  with (match r with
    | N.Client -> ()
    | N.Server -> D.supported_all ((base sv).drive r ep h bs cap w) (fun q -> Offer.domain r q.N.local' /\
      Check.spec r (E.project ep) h bs cap w (P.quantum E.project q))) in
  assert (Guard.implements Offer.domain (base sv) E.project Check.spec)
    by (FStar.Tactics.norm [delta_only [`%Guard.implements]]; FStar.Tactics.exact (quote all))

let sources (#c:pos) (spec:N.kernel CS.connection_state) (keys:U.provisioning c) (input:Prefix.cv_input TB.limit)
  (v:V.verifier) (sv:N.kernel E.local) (srv:Mon.drive E.local c) :
  Lemma (requires serves spec keys input v sv srv)
    (ensures Guard.implements (Server.domain spec) (base sv) E.project (Source.contract spec)) =
  let all = introduce forall (r:N.role) (ep:E.local) (h:N.rng_history) (bs:B.bytes) (cap w:nat). Server.domain spec r ep ==>
    D.supported ((base sv).drive r ep h bs cap w) (fun q -> Server.domain spec r q.N.local' /\
      Source.contract spec r (E.project ep) h bs cap w (P.quantum E.project q))
  with (match r with | N.Client -> () | N.Server ->
    introduce Server.domain spec r ep ==>
      D.supported ((base sv).drive r ep h bs cap w) (fun q -> Server.domain spec r q.N.local' /\
        Source.contract spec r (E.project ep) h bs cap w (P.quantum E.project q))
    with (
      let d = sv.drive N.Server ep h bs cap w in
      eliminate forall (ep:E.local) (h:N.rng_history) (bytes:B.bytes) (cap w:nat). Server.domain spec N.Server ep ==>
        D.supported (sv.drive N.Server ep h bytes cap w) (contracted spec N.Server ep h bytes cap w) with ep h bs cap w;
      assert ((base sv).drive r ep h bs cap w == d);
      assert (D.supported ((base sv).drive r ep h bs cap w) (contracted spec r ep h bs cap w));
      D.supported_mono ((base sv).drive r ep h bs cap w) (contracted spec r ep h bs cap w)
        (fun q -> Server.domain spec r q.N.local' /\
          Source.contract spec r (E.project ep) h bs cap w (P.quantum E.project q)))) in
  assert (Guard.implements (Server.domain spec) (base sv) E.project (Source.contract spec))
    by (FStar.Tactics.norm [delta_only [`%Guard.implements]]; FStar.Tactics.exact (quote all))

let raw (#c:pos) (spec:N.kernel CS.connection_state) (keys:U.provisioning c) (input:Prefix.cv_input TB.limit)
  (v:V.verifier) (sv:N.kernel E.local) (srv:Mon.drive E.local c) :
  Lemma (requires serves spec keys input v sv srv)
    (ensures Mon.raw_law (Live.guard (Server.domain spec) E.project spec) keys (base sv) input v (Audit.signed keys) (run srv)) =
  let all = introduce forall i (cell:N.cell E.local) hist bytes cap (fuel:pos) budget
    (resume:N.quantum E.local cell.N.side (B.length bytes) cap -> Scheduler.bounded TB.limit c budget)
    (st:U.state TB.limit c) test.
    Live.guard (Server.domain spec) E.project spec cell.N.side cell.N.intended cell.N.local ==>
    D.expect (Prog.play keys input v (run srv i cell hist bytes cap fuel budget resume) st) test ==
    D.expect ((base sv).drive cell.N.side cell.N.local hist bytes cap fuel)
      (fun q -> D.expect (Prog.play keys input v (resume q) (Audit.signed keys i cell q st)) test)
  with (match cell.N.side with | N.Server -> () | N.Client -> ()) in
  assert (Mon.raw_law (Live.guard (Server.domain spec) E.project spec) keys (base sv) input v (Audit.signed keys) (run srv))
    by (FStar.Tactics.norm [delta_only [`%Mon.raw_law]]; FStar.Tactics.exact (quote all))

let setup (pub:N.public_setup) (#time:SZ.t) (#c:pos) (keys:U.provisioning c) (bs:list (A.binding keys))
  (f:EP.parameters pub time TB.limit) (fuel:SZ.t) (tail:N.kernel E.local) (u:unit{not TLS13.KEX.client_offers_hybrid}) :
  Lemma (P.setup E.project (EP.kernel keys bs f fuel tail u) (spec_for pub (A.directory bs) fuel time)) = ()

let verifier (#c:pos) (keys:U.provisioning c) (bs:list (A.binding keys)) =
  V.concrete (Sig.verifier_limit keys bs) 130 Prefix.signature_limit

type witnessed (#c:pos) (time:SZ.t) (fuel:SZ.t) (u:unit{not TLS13.KEX.client_offers_hybrid}) (q:Sec.parameters)
  (pub:N.public_setup) (keys:U.provisioning c) (bs:list (A.binding keys)) =
  p:Pub.implementation E.local c{p.project == E.project} & s:HB.settings &
  x:S.checked p time fuel TB.limit u{HB.configured x s q /\ x.pub == pub /\ x.keys == keys /\ x.aliases == bs /\
    Atlas.KeySchedule.ActiveAppReadLocal.host_bound <= x.S.tools.EP.names}

// The settings that `witness_with` provisions.
let settings_for (fuel time:SZ.t) (pub:N.public_setup) (width:nat -> nat) (other:SZ.t{SZ.v other > 0})
  (dec:Read.decoder) (sv:N.kernel E.local) : HB.settings =
  {HB.blank=(Init.init fuel time pub).Scheduler.client B.empty;rest=base sv;decoder=dec;width;other}

// Every configuration premise of the classical theorems is met by concrete
// parameters and any record decoder realizing the specification, given only a
// server fallback `sv`/`srv` satisfying `serves`.
let witness_with (#c:pos) (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (u:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (pub:N.public_setup) (keys:U.provisioning c)
  (bs:list (A.binding keys){Init.trusted time pub (A.directory bs) /\ Pre.bounded_directory (A.directory bs) /\
    pub.certificates == N.public_directory (A.directory bs)})
  (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (dec:Read.decoder) (sv:N.kernel E.local) (srv:Mon.drive E.local c) :
  Ghost (witnessed time fuel u q pub keys bs)
    (requires serves (spec_for pub (A.directory bs) fuel time) keys (Prefix.concrete_input TB.limit) (verifier keys bs) sv srv)
    (ensures fun r -> (match r with | Mkdtuple3 _ s _ -> s == settings_for fuel time pub width other dec sv)) =
  let d = A.directory bs in
  let spec = spec_for pub d fuel time in
  let names = name_bound d in
  let names = if names <= Atlas.KeySchedule.ActiveAppReadLocal.host_bound then Atlas.KeySchedule.ActiveAppReadLocal.host_bound else names in
  let f = tools pub time width other names q in
  let s = settings_for fuel time pub width other dec sv in
  let p = helpers keys bs fuel f s srv u in
  let input = Prefix.concrete_input TB.limit in
  let tail = Read.kernel f.protected.installs s.decoder f.mac s.width s.other s.rest in
  matches sv; fits spec keys input (verifier keys bs) sv srv; offers sv;
  sources spec keys input (verifier keys bs) sv srv; raw spec keys input (verifier keys bs) sv srv;
  setup pub keys bs f fuel tail u;
  Sig.bounded_verifiers keys bs (Sig.verifier_limit keys bs) (Pub.monitor p keys (Audit.signed keys));
  let x = HB.provision p time fuel u q pub keys bs s f client spec (run srv) in
  (| p, s, x |)

let witness (#c:pos) (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (u:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (pub:N.public_setup) (keys:U.provisioning c)
  (bs:list (A.binding keys){Init.trusted time pub (A.directory bs) /\ Pre.bounded_directory (A.directory bs) /\
    pub.certificates == N.public_directory (A.directory bs)})
  (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (sv:N.kernel E.local) (srv:Mon.drive E.local c) :
  Ghost (witnessed time fuel u q pub keys bs)
    (requires serves (spec_for pub (A.directory bs) fuel time) keys (Prefix.concrete_input TB.limit) (verifier keys bs) sv srv)
    (ensures fun _ -> True) =
  witness_with time fuel u q pub keys bs width other (Read.decoders ()) sv srv

// `witness` with the server premise passed as evidence, for profile exports.
let witness_given (#c:pos) (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (u:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (pub:N.public_setup) (keys:U.provisioning c)
  (bs:list (A.binding keys){Init.trusted time pub (A.directory bs) /\ Pre.bounded_directory (A.directory bs) /\
    pub.certificates == N.public_directory (A.directory bs)})
  (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (sv:N.kernel E.local) (srv:Mon.drive E.local c)
  (_:squash (serves (spec_for pub (A.directory bs) fuel time) keys (Prefix.concrete_input TB.limit) (verifier keys bs) sv srv)) :
  GTot (witnessed time fuel u q pub keys bs) =
  witness time fuel u q pub keys bs width other sv srv

let idle_server (#c:pos) : Mon.drive E.local c =
  fun i cell h bytes cap fuel budget resume ->
    let p = resume (idle cell.N.side cell.N.local (B.length bytes) cap) in Q.monotone p budget (budget+fuel); p

let idle_kernel (blank:E.local) : N.kernel E.local =
  let drive (r:N.role) (ep:E.local) (_:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (law:N.law (N.quantum E.local r (B.length input) cap){D.supported law (fun q -> L.length q.attempts <= work)}) =
    D.Return (idle r ep (B.length input) cap) in
  {N.credentials=[];init_client=(fun _ -> blank);init_server=(fun _ _ -> blank);drive}

// A stutter meets the server contract in every state (`Source.acts` allows
// a run of no native step), so the idle fallback serves for any directory.
let idles (#c:pos) (pub:N.public_setup) (d:N.directory) (fuel time:SZ.t) (keys:U.provisioning c)
  (input:Prefix.cv_input TB.limit) (v:V.verifier) (blank:E.local) :
  Lemma (serves (spec_for pub d fuel time) keys input v (idle_kernel blank) (idle_server #c)) =
  let spec = spec_for pub d fuel time in let sv = idle_kernel blank in
  introduce forall (ep:E.local) (h:N.rng_history) (bytes:B.bytes) (cap w:nat). Server.domain spec N.Server ep ==>
    D.supported (sv.drive N.Server ep h bytes cap w) (contracted spec N.Server ep h bytes cap w)
  with ();
  assert (serving spec sv);
  introduce forall i (cell:N.cell E.local{cell.N.side == N.Server}) hist bytes cap (fuel:pos).
    D.supported (sv.drive cell.N.side cell.N.local hist bytes cap fuel) (fun q -> NR.fits TB.limit (J.batch i cell q))
  with ();
  introduce forall i (cell:N.cell E.local{cell.N.side == N.Server}) hist bytes cap (fuel:pos) budget
    (resume:N.quantum E.local cell.N.side (B.length bytes) cap -> Scheduler.bounded TB.limit c budget)
    (st:U.state TB.limit c) test.
    Live.guard (Server.domain spec) E.project spec cell.N.side cell.N.intended cell.N.local ==>
    D.expect (Prog.play keys input v (idle_server #c i cell hist bytes cap fuel budget resume) st) test ==
    D.expect (sv.drive cell.N.side cell.N.local hist bytes cap fuel)
      (fun q -> D.expect (Prog.play keys input v (resume q) (Audit.signed keys i cell q st)) test)
  with ()

// The game drives only with positive work, so a fallback needs to serve only
// there: `positive gap` wraps it to idle at work 0, where the contract is vacuous.
let positive (gap:N.kernel E.local) : N.kernel E.local =
  let drive (r:N.role) (ep:E.local) (h:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (law:N.law (N.quantum E.local r (B.length input) cap){D.supported law (fun q -> L.length q.attempts <= work)}) =
    if work = 0 then D.Return (idle r ep (B.length input) cap) else gap.drive r ep h input cap work in
  {gap with N.drive=drive}

let serving_positive (spec:N.kernel CS.connection_state) (gap:N.kernel E.local) =
  forall (ep:E.local) (h:N.rng_history) (bytes:B.bytes) (cap:nat) (w:pos). Server.domain spec N.Server ep ==>
    D.supported (gap.drive N.Server ep h bytes cap w) (contracted spec N.Server ep h bytes cap w)

let serves_positive (#c:pos) (spec:N.kernel CS.connection_state) (keys:U.provisioning c)
  (input:Prefix.cv_input TB.limit) (v:V.verifier) (gap:N.kernel E.local) (srv:Mon.drive E.local c) =
  serving_positive spec gap /\
  (forall i (cell:N.cell E.local{cell.N.side == N.Server}) hist bytes cap (fuel:pos).
    D.supported (gap.drive cell.N.side cell.N.local hist bytes cap fuel) (fun q -> NR.fits TB.limit (J.batch i cell q))) /\
  (forall i (cell:N.cell E.local{cell.N.side == N.Server}) hist bytes cap (fuel:pos) budget
    (resume:N.quantum E.local cell.N.side (B.length bytes) cap -> Scheduler.bounded TB.limit c budget)
    (st:U.state TB.limit c) test.
    Live.guard (Server.domain spec) E.project spec cell.N.side cell.N.intended cell.N.local ==>
    D.expect (Prog.play keys input v (srv i cell hist bytes cap fuel budget resume) st) test ==
    D.expect (gap.drive cell.N.side cell.N.local hist bytes cap fuel)
      (fun q -> D.expect (Prog.play keys input v (resume q) (Audit.signed keys i cell q st)) test))

let positive_serves (#c:pos) (spec:N.kernel CS.connection_state) (keys:U.provisioning c)
  (input:Prefix.cv_input TB.limit) (v:V.verifier) (gap:N.kernel E.local) (srv:Mon.drive E.local c) :
  Lemma (requires serves_positive spec keys input v gap srv) (ensures serves spec keys input v (positive gap) srv) =
  let sv = positive gap in
  introduce forall (ep:E.local) (h:N.rng_history) (bytes:B.bytes) (cap w:nat). Server.domain spec N.Server ep ==>
    D.supported (sv.drive N.Server ep h bytes cap w) (contracted spec N.Server ep h bytes cap w)
  with introduce _ ==> _ with (if w = 0 then () else ());
  assert (serving spec sv)

// `witness_given` from a fallback that need serve only positive-work drives.
let witness_positive (#c:pos) (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (u:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (pub:N.public_setup) (keys:U.provisioning c)
  (bs:list (A.binding keys){Init.trusted time pub (A.directory bs) /\ Pre.bounded_directory (A.directory bs) /\
    pub.certificates == N.public_directory (A.directory bs)})
  (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (gap:N.kernel E.local) (srv:Mon.drive E.local c)
  (_:squash (serves_positive (spec_for pub (A.directory bs) fuel time) keys (Prefix.concrete_input TB.limit) (verifier keys bs) gap srv)) :
  GTot (witnessed time fuel u q pub keys bs) =
  positive_serves (spec_for pub (A.directory bs) fuel time) keys (Prefix.concrete_input TB.limit) (verifier keys bs) gap srv;
  witness time fuel u q pub keys bs width other (positive gap) srv

// The configuration premises are jointly satisfiable for every trusted,
// bounded directory, with no assumption beyond the cryptographic parameters
// `q` and the public setup: the idle fallback serves every unhandled state.
let any (#c:pos) (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (u:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (pub:N.public_setup) (keys:U.provisioning c)
  (bs:list (A.binding keys){Init.trusted time pub (A.directory bs) /\ Pre.bounded_directory (A.directory bs) /\
    pub.certificates == N.public_directory (A.directory bs)})
  (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) :
  GTot (witnessed time fuel u q pub keys bs) =
  let blank = (Init.init fuel time pub).Scheduler.client B.empty in
  idles pub (A.directory bs) fuel time keys (Prefix.concrete_input TB.limit) (verifier keys bs) blank;
  witness time fuel u q pub keys bs width other (idle_kernel blank) (idle_server #c)

let idle_settings (time fuel:SZ.t) (pub:N.public_setup) (width:nat -> nat) (other:SZ.t{SZ.v other > 0})
  (dec:Read.decoder) : HB.settings =
  settings_for fuel time pub width other dec (idle_kernel ((Init.init fuel time pub).Scheduler.client B.empty))

// `any` for a given record decoder, exposing the provisioned settings.
let any_with (#c:pos) (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (u:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (pub:N.public_setup) (keys:U.provisioning c)
  (bs:list (A.binding keys){Init.trusted time pub (A.directory bs) /\ Pre.bounded_directory (A.directory bs) /\
    pub.certificates == N.public_directory (A.directory bs)})
  (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) (dec:Read.decoder) :
  Ghost (witnessed time fuel u q pub keys bs) (requires True)
    (ensures fun r -> (match r with | Mkdtuple3 _ s _ -> s == idle_settings time fuel pub width other dec)) =
  let blank = (Init.init fuel time pub).Scheduler.client B.empty in
  idles pub (A.directory bs) fuel time keys (Prefix.concrete_input TB.limit) (verifier keys bs) blank;
  witness_with time fuel u q pub keys bs width other dec (idle_kernel blank) (idle_server #c)

// The empty directory, as a special case.
let empty (#c:pos) (time:SZ.t) (fuel:SZ.t{SZ.v fuel > 1}) (u:unit{not TLS13.KEX.client_offers_hybrid})
  (q:Sec.parameters) (pub:N.public_setup{pub.validation_time == SZ.v time /\ pub.certificates == []})
  (keys:U.provisioning c) (width:nat -> nat) (other:SZ.t{SZ.v other > 0}) :
  GTot (witnessed time fuel u q pub keys []) =
  let blank = (Init.init fuel time pub).Scheduler.client B.empty in
  idles pub [] fuel time keys (Prefix.concrete_input TB.limit) (verifier keys []) blank;
  witness time fuel u q pub keys [] width other (idle_kernel blank) (idle_server #c)
