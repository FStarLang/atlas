module Atlas.KeySchedule.ActiveOfferHandlers

module N = Atlas.KeySchedule.ActiveHandshake
module L = Atlas.KeySchedule.ActiveBufferedEndpoint
module Names = Atlas.KeySchedule.ActiveSessionNames
module Sel = Atlas.KeySchedule.ActivePairRefreshSelect
module I = Atlas.KeySchedule.ActivePairInterleaving
module T = Atlas.KeySchedule.ActivePairFlightTools
module Protected = Atlas.KeySchedule.ActiveOfferProtectedBoundary
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes
module Bound = TLS13.Impl.ConnectionState.Bounds
module Flight = Atlas.KeySchedule.ServerFlight
module RNG = Atlas.KeySchedule.RandomTrace

// Provision only actual directory entries and their two negotiated algorithms.
// The cleartext transcript, sampled scalar and post-refresh state are not keys
// to this table. In particular it need not enumerate possible certificates.
type suite_tools = alg:C.aead_alg -> T.handlers alg
type entry = option (Flight.chain & suite_tools)
type table = B.bytes -> entry

let suites cfg capacity limit m policy :
  GTot (g:suite_tools{forall alg. g alg == T.provision alg cfg capacity limit m policy}) =
  let aes = T.provision C.AEAD_AES128_GCM cfg capacity limit m policy in
  let cha = T.provision C.AEAD_CHACHA20_POLY1305 cfg capacity limit m policy in
  fun alg -> match alg with | C.AEAD_AES128_GCM -> aes | C.AEAD_CHACHA20_POLY1305 -> cha

let entry_for (k:N.kernel L.local) cfg capacity limit policy cc name sc : GTot entry =
  match Sel.certificate (k.init_server name sc).conn with
  | Some chain -> if 1 <= B.length chain && B.length chain <= Bound.max_server_certificate_chain_len then
    Some (chain,suites cfg capacity limit {T.client=cc;server=sc;chain} policy) else None
  | None -> None

let rec build (k:N.kernel L.local) cfg capacity limit policy cc (d:N.directory) :
  GTot (t:table{forall name. t name == (match N.lookup name d with
    | None -> None | Some sc -> entry_for k cfg capacity limit policy cc name sc)}) (decreases d) =
  match d with | [] -> (fun _ -> None) | (name,sc)::tl ->
    let first = entry_for k cfg capacity limit policy cc name sc in
    let rest = build k cfg capacity limit policy cc tl in
    fun n -> if n = name then first else rest n

let dispatch client intended (t:table) : Protected.handlers =
  fun p -> match p.cut with
  | I.Ended _ -> None
  | I.DriveAt w _ _ _ _ ->
    (match Names.name N.Client client w.public_log,Names.name N.Server p.server w.public_log,p.certificate with
    | Some cn,Some sn,Some chain -> if cn <> intended then None else
      (match t sn with | Some (installed,g) -> if installed = chain then Some (g (CS.aead_alg_of_cipher_suite p.header.suite)) else None
       | None -> None)
    | _ -> None)

let provision client (intended:B.bytes) (k:N.kernel L.local) cfg capacity limit policy : GTot Protected.handlers =
  match N.lookup intended k.credentials with | None -> (fun _ -> None) | Some cc ->
    dispatch client intended (build k cfg capacity limit policy cc k.credentials)

let exact client intended (k:N.kernel L.local) cfg capacity limit policy (p:Sel.plan)
  (w:N.world L.local) i o c r sn cc sc (chain:Flight.chain) :
  Lemma (requires p.cut == I.DriveAt w i o c r /\ Names.name N.Client client w.public_log == Some intended /\
      Names.name N.Server p.server w.public_log == Some sn /\ N.lookup intended k.credentials == Some cc /\
      N.lookup sn k.credentials == Some sc /\ p.certificate == Some #B.bytes chain /\
      Sel.certificate (k.init_server sn sc).conn == Some #B.bytes chain)
    (ensures (let g = provision client intended k cfg capacity limit policy in
      Some? (g p) /\ g p == T.selected client k p cfg capacity limit policy)) =
  let t = build k cfg capacity limit policy cc k.credentials in
  eliminate forall name. t name == (match N.lookup name k.credentials with | None -> None
    | Some sc -> entry_for k cfg capacity limit policy cc name sc) with sn;
  assert (T.resolve client k p == Some {T.client=cc;server=sc;chain});
  let Some (_,g) = t sn in let alg = CS.aead_alg_of_cipher_suite p.header.suite in
  assert (g alg == T.provision alg cfg capacity limit {T.client=cc;server=sc;chain} policy)

module Domain = Atlas.KeySchedule.ActivePairServerDomain
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Sign = Atlas.KeySchedule.ActiveSigningSource
module R = Atlas.KeySchedule.ActiveOfferRefresh
module V = Atlas.KeySchedule.ActivePairRefreshWait
module J = Atlas.KeySchedule.ActivePairOfferJournal
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module Chron = Atlas.KeySchedule.ActiveChronology

let populated (k:N.kernel L.local) = forall (nm:B.bytes) (cr:N.credential).
  N.lookup nm k.credentials == Some cr ==>
    (exists (c:Flight.chain). Sel.certificate (k.init_server nm cr).conn == Some #B.bytes c)

let at_guess client intended blank (k:N.kernel L.local) cfg capacity limit policy d f
  (spec:N.kernel CS.connection_state{Domain.admissible k spec /\ Proj.setup L.project k spec /\ Sign.initializes spec})
  (st:Chron.state L.local{Names.tracks k st.world /\ Names.name N.Client client st.world.public_log == Some intended})
  (cc:N.credential{N.lookup intended k.credentials == Some cc})
  (i:N.sid) (o cap rem:nat)
  (chains:unit{populated k}) :
  Lemma (let z = J.Guess st (Some (N.Drive i o cap)) rem in let seen = V.visible client blank (J.project z) in
    Some? (R.select client d f seen) ==>
    (match Protected.plan_at client blank d f policy seen with | None -> False | Some (_,p) ->
      let g = provision client intended k cfg capacity limit policy in Some? (g p) /\
      g p == T.selected client k p cfg capacity limit policy)) =
  let w = st.world in let z = J.Guess st (Some (N.Drive i o cap)) rem in
  let seen = V.visible client blank (J.project z) in
  R.visible_plan client blank d f z;
  match R.select client d f seen with | None -> () | Some plan ->
  R.selected_cell client d f w i o cap rem plan;
  let Some sc = w.at i in assert (Names.slot k w i);
  let Some sn = Names.name N.Server i w.public_log in let Some cred = N.lookup sn k.credentials in
  Domain.configuration k spec w i sc sn cred;
  let shadow = Mask.table client client blank (Mon.erase w) in assert (shadow.at i == Some sc);
  let Some (_,p) = Protected.plan_at client blank d f policy seen in
  let I.DriveAt u j n c r = p.Sel.cut in
  assert (p.server == i /\ u.public_log == w.public_log /\ p.certificate == Sel.certificate sc.local.conn);
  eliminate exists (chain:Flight.chain). Sel.certificate (k.init_server sn cred).conn == Some #B.bytes chain with (
    exact client intended k cfg capacity limit policy p u j n c r sn cc cred chain)

module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module Tail = Atlas.KeySchedule.ActivePairServerTail
module Traffic = Atlas.KeySchedule.ActiveTrafficFinished
module Mac = Atlas.KeySchedule.ActiveFinished
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Fuel = Atlas.KeySchedule.ActivePairRoundFuel
module SZ = FStar.SizeT
module X = Atlas.KeySchedule.X25519
module P = Atlas.KeySchedule.ClientHelloSampling
module RD = Atlas.KeySchedule.RecordRead

let decoders () : GTot (g:(C.aead_alg -> RD.message_decoder){forall alg. g alg == Tail.record_decoder alg}) =
  let aes = Tail.record_decoder C.AEAD_AES128_GCM in let cha = Tail.record_decoder C.AEAD_CHACHA20_POLY1305 in
  fun alg -> match alg with | C.AEAD_AES128_GCM -> aes | C.AEAD_CHACHA20_POLY1305 -> cha
let expansions () : GTot (g:(alg:C.aead_alg -> Traffic.expand alg){forall alg. g alg == Traffic.concrete alg}) =
  let aes = Traffic.concrete C.AEAD_AES128_GCM in let cha = Traffic.concrete C.AEAD_CHACHA20_POLY1305 in
  fun alg -> match alg with | C.AEAD_AES128_GCM -> aes | C.AEAD_CHACHA20_POLY1305 -> cha

let experiment #pub #time #n #count keys bs (f:EP.parameters pub time n) clock
  (tail:N.kernel L.local{X.realizes f.x /\ P.realizes_p256 f.p256}) (_:unit{not TLS13.KEX.client_offers_hybrid})
  client blank (b:N.limits) a name z fallback miss pr parse db test q =
  let k = EP.kernel #pub #time #n #count keys bs f clock tail () in let pf = f.profiles name in
  Protected.experiment keys bs f clock tail () client blank b a name z
    (SZ.v pf.network) pf.ser pf.clear pf.width (SZ.v pf.other) (decoders ()) (Tail.finished_builder ())
    (provision client name k pf.cfg f.room b.actions f.policy)
    (Hash.concrete ()) (Fuel.reader b.actions) (expansions ()) (Mac.concrete ()) fallback miss pr parse db test q
