module Atlas.KeySchedule.ActiveAppReplyTotal

// The miss turn's replayed read is total on reachable states: for every
// registered X25519 client read served through Core, ActiveAppClientReadTurn
// .reply_keys under the client's native handshake secrets returns a reply.
// Past the server Finished the post-accept phase machine always steps (its
// transcript fits the client Finished bound); before it the simulator covers
// every drive of the held reader state (ActiveAppClientCoverage), including
// the executable local checks. The only premise is the P-256 PKI premise of
// ActiveAppClientCoverage, for every configured name. The server name, the
// ServerHello share and all network input remain attacker-chosen.

module MCov = Atlas.KeySchedule.ActiveAppMissCovered
module Cov = Atlas.KeySchedule.ActiveAppClientCoverage
module MT = Atlas.KeySchedule.ActiveAppClientMissTurn
module Keyed = Atlas.KeySchedule.ActiveAppClientKeyed
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module KT = Atlas.KeySchedule.ActiveAppClientKeyTurn
module RT = Atlas.KeySchedule.ActiveAppClientReadTurn
module RS = Atlas.KeySchedule.ActiveAppReadSim
module RL = Atlas.KeySchedule.ActiveAppReadLocal
module RW = Atlas.KeySchedule.ActiveAppReadWait
module PA = Atlas.KeySchedule.ActiveClientPostAccept
module V = Atlas.KeySchedule.ActivePairReaderState
module J = Atlas.KeySchedule.ActivePairJointState
module W = Atlas.KeySchedule.ActivePairOfferWait
module P = Atlas.KeySchedule.ActivePairOfferCoupling
module CP = Atlas.KeySchedule.ActiveClientOfferProjection
module SC = Atlas.KeySchedule.ActiveAppSeedCells
module C = Atlas.KeySchedule.ActiveAppController
module O = Atlas.KeySchedule.ActiveAppOriginWalk
module F = Atlas.KeySchedule.ActiveAppFlightCache
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module M = Atlas.KeySchedule.Derivations
module X = Atlas.KeySchedule.Encoding
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1"

module TK = TLS13.Keys

// Core's derived secrets on the native shared secret are 32-byte keys.
let keys_some (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees Bound.limit pr})
  (x:W.local) (sh:Cr.kex_shared_secret_any) :
  Lemma (requires B.length sh == 32 /\ B.length (RT.hello_of x) <= Bound.limit)
    (ensures (let m = M.no_psk pr (X.encode (sh <: B.bytes)) (MT.hello_bytes x) (MT.hello_bytes x) in
      Some? (MT.server_key (RT.alg_of x) m.M.server_handshake x) /\ Some? (MT.client_key m.M.client_handshake x))) =
  let raw = RT.hello_of x in
  let key : Cr.secret = sh in
  M.correspondence Bound.limit pr key raw raw;
  let base = TK.handshake_secret (TK.early_secret B.empty) key in
  X.decode_encode (TK.server_handshake_traffic_secret base (Cr.sha256 raw));
  X.decode_encode (TK.client_handshake_traffic_secret base (Cr.sha256 raw))

// The post-accept phase machine steps from every held post-accept state.
let post_step (#n:nat{Bound.limit <= n}) (cf:Atlas.KeySchedule.ActiveClientFinishedLaw.functions n)
  (alg:Cr.aead_alg) (kc kc':Cr.secret) (ps:PA.post) (ep:Ep.local) (cap:nat) :
  Lemma (requires PA.held Bound.limit alg kc' ps ep) (ensures Some? (PA.step cf alg kc ps cap)) = ()

// The reply under the native keys, from the simulated stage.
let replayed (#pub:N.public_setup) (#time:SZ.t) (rt:RS.tools)
  (f:End.parameters pub time Bound.limit{RL.host_bound <= f.End.names}) (d:N.directory)
  (name:TLS13.Types.hostname) (id offered cap:nat) (x:W.local) (raw:B.bytes) (rd:V.result) (q0:B.bytes)
  (trail:list Keyed.event) (cell:N.cell Ep.local) (alg:Cr.aead_alg) (ks kc:Cr.secret)
  (ko:W.local -> option (Cr.aead_alg & Cr.secret)) (kco:W.local -> option Cr.secret) :
  Lemma (requires Cov.premises (f.End.profiles name) /\
      Keyed.simulated (f.End.profiles name) (Keyed.Reading x raw rd q0 trail) cell /\
      Keyed.schedule_of cell.N.local == Some (alg,ks) /\ ko x == Some (alg,ks) /\ kco x == Some kc)
    (ensures Some? (RT.reply_keys rt f d name id offered cap ko kco
      (Keyed.Reading x raw rd q0 trail))) =
  let p = f.End.profiles name in
  eliminate exists (g:J.reading). g.J.profile == p /\
    Keyed.schedule_of cell.N.local == Some (g.J.alg,g.J.ks) /\
    (match Keyed.sim rt p g.J.alg g.J.ks rd q0 trail with | None -> True | Some (r,qq) -> RS.held g r cell.N.local /\ cell.N.pending == qq) /\
    Keyed.followed g (Keyed.after rt p g.J.alg g.J.ks rd q0 trail) cell /\ Keyed.whole rt p g.J.alg g.J.ks rd q0 trail
  with (
    match Keyed.after rt p alg ks rd q0 trail with
    | Some (ps,_) -> post_step f.End.client_finished alg kc g.J.kc ps cell.N.local cap
    | None ->
      match Keyed.sim rt p alg ks rd q0 trail with
      | Some (r,qq) ->
        Cov.drive p rt g r cell.N.local qq offered;
        if None? (RS.step rt p alg ks r qq offered) && None? (RS.finish rt p alg ks r) &&
          None? (RW.finish rt p alg ks r qq offered)
        then Cov.status f name rt g r cell.N.local
      | None -> Cov.covering p)

// On registered states whose live clients hold issued scalars, every miss
// read is covered: the miss turn's risk is 0.
#push-options "--z3rlimit 100"
let covers (#pub:N.public_setup) (#time:SZ.t) (rt:RS.tools)
  (f:End.parameters pub time Bound.limit{RL.host_bound <= f.End.names}) (clock:SZ.t{SZ.v clock > 0})
  (e:C.setup{Atlas.KeySchedule.Primitives.agrees Bound.limit e.C.pr})
  (z:O.state e{KT.tracks e f.End.profiles clock z /\ SC.held (fst (fst z))}) (a:N.action) :
  Lemma (requires forall (name:B.bytes). Cov.premises (f.End.profiles name))
    (ensures MCov.reply_covered rt f clock e z a) =
  let s = F.control e z in let st = fst (fst z) in let w = st.T.world in
  match a with
  | N.Drive id offered cap ->
    (match MT.miss f clock id s with | None -> () | Some (name,stg,x,own,peer) ->
      let Some (c,img) = Reg.registration clock id s.F.base in
      let p = f.End.profiles c.Reg.name in
      let Keyed.Reading _ raw rd q0 trail = stg in
      assert (Keyed.replay p id c.Reg.start (Some (Keyed.Offering img)) s.F.base.C.log == Some stg);
      assert (Keyed.tracks p id c.Reg.start (Some (Keyed.Offering img)) w);
      assert (Keyed.agrees p (Some stg) (w.N.at id));
      let Some cell = w.N.at id in
      let ep = cell.N.local in
      assert (Keyed.anchored p x ep /\ Keyed.reading p.P.cfg raw ep /\ CP.domain N.Client ep);
      assert (Keyed.simulated p stg cell);
      SC.reveal st;
      MCov.native_shared p x ep own peer;
      let Some sh = ep.Ep.conn.CS.cs_model.CS.model_handshake.CS.hs_keys.CS.ks_shared_secret in
      MT.scheduled e.C.pr p x ep sh;
      keys_some e.C.pr x sh;
      let t = MT.hello_bytes x in let m = M.no_psk e.C.pr (X.encode (sh <: B.bytes)) t t in
      let ko = MT.server_key (RT.alg_of x) m.M.server_handshake in
      let kco = MT.client_key m.M.client_handshake in
      let Some (alg,ks) = ko x in let Some kc = kco x in
      Cov.covering p;
      replayed rt f e.C.kernel.N.credentials name id offered cap x raw rd q0 trail cell alg ks kc ko kco)
  | _ -> ()
#pop-options

module Walk = Atlas.KeySchedule.ActiveAppReplayWalk
module BW = Atlas.KeySchedule.ActiveAppBackedWalk
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases

// On every reachable state of the replay walk the X25519 miss turn costs
// nothing: miss_cost reduces its charge to reply coverage, which `covers`
// establishes under the PKI premise alone.
let miss_free (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time Bound.limit) (clock:SZ.t{SZ.v clock > 0})
  (tail:N.kernel Ep.local{Atlas.KeySchedule.ActiveInitializedProjection.implements Atlas.KeySchedule.ActiveClientOfferProjection.domain tail Ep.project Atlas.KeySchedule.ActiveClientCheckProjection.spec})
  (sh:Tl.shape)
  (profile:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.End.x /\
    Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.End.p256 /\
    Atlas.KeySchedule.ClientCertificate.wire_bound <= f.End.leaf_bound /\ RL.host_bound <= f.End.names /\ None? f.End.read_budget /\ Tl.served f sh tail})
  (rt:RS.tools) (e:C.setup{e.C.kernel == End.kernel keys bs f clock tail () /\ e.C.pub == pub /\ e.C.dh == f.End.x /\
    Atlas.KeySchedule.Primitives.agrees Bound.limit e.C.pr})
  (z:BW.state e (Walk.replay keys bs f clock tail sh profile e)) (a:N.action) :
  Lemma (requires forall (name:B.bytes). Cov.premises (f.End.profiles name))
    (ensures MT.risk rt f clock e z a == 0.0R) =
  Walk.miss_cost keys bs f clock tail sh profile rt e z a;
  KT.registration e f.End.profiles clock z;
  covers rt f clock e z a
