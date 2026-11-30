module Atlas.KeySchedule.ActiveAppClientKeyTurn

// Controller-side dispatch for a registered client's key-installation
// drives (DrainKeys, Install, Probe). The reply is public: it is computed
// from the replayed ServerHello transcript and cursor alone. The native
// drive is deterministic, so each served turn is coupled exactly, at cost 0,
// for every attacker input.

open FStar.Real
module Keyed = Atlas.KeySchedule.ActiveAppClientKeyed
module Tracks = Atlas.KeySchedule.ActiveAppClientTracks
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module PT = Atlas.KeySchedule.ActiveAppClientPrimaryTurn
module Ph = Atlas.KeySchedule.ActivePairClientSetup
module P = Atlas.KeySchedule.ActivePairOfferCoupling
module Bound = Atlas.KeySchedule.ActiveTranscriptBounds
module C = Atlas.KeySchedule.ActiveAppController
module O = Atlas.KeySchedule.ActiveAppOriginWalk
module G = Atlas.KeySchedule.ActiveAppOriginDispatch
module CW = Atlas.KeySchedule.ActiveAppCachedWalk
module F = Atlas.KeySchedule.ActiveAppFlightCache
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Q = Atlas.KeySchedule.ActiveAppQuiet
module B = TLS13.Bytes
module SZ = FStar.SizeT
module D = SSProve.Distribution
module Oracle = SSProve.Oracle
module E = SSProve.Stopped

let stage (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (id:N.sid) (s:C.control) =
  match Reg.registration clock id s with | None -> None | Some (c,img) ->
    Keyed.replay (profiles c.Reg.name) id c.Reg.start (Some (Keyed.Offering img)) s.log

let command (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (id offered cap j:nat) (s:F.state) =
  match Reg.registration clock id s.base with | None -> None | Some (c,img) ->
    match Keyed.replay (profiles c.Reg.name) id c.Reg.start (Some (Keyed.Offering img)) s.base.log with
    | Some (Keyed.Keyed _ raw (Ph.Keys phase ticks physical ahead) _) ->
      Some (Turn.observed j s id offered cap
        (N.Output B.empty (snd (Ph.key_next (profiles c.Reg.name).cfg raw phase ticks physical ahead))))
    | _ -> None

let select (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (j:nat) (s:F.state) (a:N.action) =
  match a with | N.Drive id offered cap -> command profiles clock id offered cap j s | _ -> None

let dispatch (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (rest:CW.drive e) : CW.drive e =
  fun s a -> match select profiles clock e.index s a with | Some next -> Oracle.Ret next | None -> rest s a

let tracks (e:C.setup) (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (z:O.state e) =
  forall id. match Reg.registration clock id (F.control e z).base with
    | None -> True | Some (c,img) -> Keyed.tracks (profiles c.Reg.name) id c.Reg.start (Some (Keyed.Offering img)) (fst (fst z)).world

let registration (e:C.setup) (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0})
  (z:O.state e{Tracks.ok profiles clock (fst (fst z))}) : Lemma (tracks e profiles clock z /\ Reg.tracks e profiles clock z) =
  Tracks.registration e profiles clock z;
  let st = fst (fst z) in
  assert ((F.control e z).base == C.observed e.index st);
  let one (id:N.sid) : Lemma (match Reg.registration clock id (F.control e z).base with
    | None -> True | Some (c,img) -> Keyed.tracks (profiles c.Reg.name) id c.Reg.start (Some (Keyed.Offering img)) st.world) =
    assert (Tracks.entry profiles clock st id) in
  FStar.Classical.forall_intro one

// A keyed client has left the offer stage, so the offer-stage dispatcher
// does not claim its turns.
let offer_quiet (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (id:N.sid) (s:C.control) :
  Lemma (requires (match stage profiles clock id s with Some (Keyed.Keyed _ _ _ _) -> True | _ -> False))
    (ensures (match Reg.registration clock id s with | None -> False | Some (c,img) ->
      Turn.replay (profiles c.Reg.name) id c.Reg.start (Some img) s.log == None)) =
  let Some (c,img) = Reg.registration clock id s in
  Keyed.replay_lower (profiles c.Reg.name) id c.Reg.start (Some img) s.log

private let singleton (#s:Type0) (d:D.dist s{D.Return? d}) : x:s{d == D.Return x} =
  let D.Return x = d in x

private let take_length (bs:B.bytes) (n:nat{n <= B.length bs}) : Lemma (B.length (B.take n bs) == n) = ()

let reached (#pub:N.public_setup) (#time:SZ.t) (#n:nat{Bound.limit <= n}) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()})
  (z:O.state e{tracks e f.profiles clock z /\ Reg.tracks e f.profiles clock z})
  (id offered cap:nat{cap <= (fst (fst z)).world.output_left /\ (fst (fst z)).world.work_left > 0})
  (pc:F.state{command f.profiles clock id offered cap e.index (F.control e z) == Some pc}) :
  GTot (u:O.state e{T.step e.limits e.kernel (fst (fst z)) (N.Drive id offered cap) == D.Return (fst (fst u)) /\
    F.control e u == pc /\ snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u}) =
  let s = (F.control e z).base in let st = fst (fst z) in let w = st.world in
  let Some (c,img) = Reg.registration clock id s in
  let p = f.profiles c.Reg.name in
  let Some (Keyed.Keyed x raw (Ph.Keys phase ticks physical ahead) pnd) =
    Keyed.replay p id c.Reg.start (Some (Keyed.Offering img)) s.log in
  assert (Keyed.agrees p (Some (Keyed.Keyed x raw (Ph.Keys phase ticks physical ahead) pnd)) (w.at id));
  let Some cell = w.at id in
  Keyed.started p.cfg raw (Ph.Keys phase ticks physical ahead) cell.local;
  let av = min offered (B.length cell.pending) in let input = B.take av cell.pending in
  let work = min e.limits.per_drive w.work_left in
  take_length cell.pending av;
  Keyed.key_drive keys bs f clock tail () p raw phase ticks physical ahead cell.local w.rng input cap work;
  let q : N.quantum Ep.local N.Client av cap = singleton (e.kernel.drive cell.side cell.local w.rng input cap work) in
  let status = snd (Ph.key_next p.cfg raw phase ticks physical ahead) in
  assert (q.outcome == status /\ q.emitted == B.empty /\ q.draws == [] /\ q.milestones == []);
  T.driven_step e.limits e.kernel st id offered cap cell;
  Atlas.KeySchedule.ActiveSessionChain.drive_table w id cell av cap work q;
  let u = Turn.frame e z id offered cap cell q in
  let profile (name:TLS13.Types.hostname) : Lemma (P.dispatch (f.profiles name) e.kernel) =
    End.dispatch keys bs f clock tail () name in
  FStar.Classical.forall_intro profile;
  Reg.frame e f.profiles clock z id offered cap u B.empty status; u

private let exact (e:C.setup) (go:CW.drive e) (z u:O.state e)
  (a:N.action{CW.enabled e (F.control e z) a}) :
  Lemma (requires T.step e.limits e.kernel (fst (fst z)) a == D.Return (fst (fst u)) /\
    go (F.control e z) a == Oracle.Ret (F.control e u) /\ snd (fst u) == snd (fst z))
    (ensures G.coupled e go z a 0.0R (D.Return (Inl u))) = ()

let selected (#pub:N.public_setup) (#time:SZ.t) (#n:nat{Bound.limit <= n}) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.x})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()}) (rest:CW.drive e)
  (z:O.state e{tracks e f.profiles clock z /\ Reg.tracks e f.profiles clock z})
  (a:N.action{CW.enabled e (F.control e z) a /\ Some? (select f.profiles clock e.index (F.control e z) a)}) :
  Tot (d:D.dist (O.branch e){G.coupled e (dispatch f.profiles clock e rest) z a 0.0R d /\
    D.supported d (fun b -> match b with | Inl u -> Reg.tracks e f.profiles clock u | Inr _ -> True)}) =
  let s = F.control e z in let N.Drive id offered cap = a in
  Q.decide e.limits e.kernel (fst (fst z)).world (Q.replay e.limits s.base.log) a;
  let Some pc = select f.profiles clock e.index s a in
  let native = T.step e.limits e.kernel (fst (fst z)) a in
  let evidence () : Lemma (exists (u:O.state e). native == D.Return (fst (fst u)) /\
    F.control e u == pc /\ snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u) =
    let witness = reached keys bs f clock tail () e z id offered cap pc in
    introduce exists (u:O.state e). native == D.Return (fst (fst u)) /\ F.control e u == pc /\
      snd (fst u) == snd (fst z) /\ snd u == snd z /\ Reg.tracks e f.profiles clock u with witness and () in
  evidence ();
  assert (dispatch f.profiles clock e rest s a == Oracle.Ret pc);
  let next = singleton native in
  let u:O.state e = ((next,snd (fst z)),snd z) in
  exact e (dispatch f.profiles clock e rest) z u a;
  let d:D.dist (O.branch e) = D.Return (Inl u) in d

let normal (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (rest:CW.drive e)
  (norm:CW.normalized e rest) : CW.normalized e (dispatch profiles clock e rest) =
  fun s a db -> match select profiles clock e.index s a with
    | Some next -> assert (E.run (Oracle.Ret next) (C.step e) db == D.Return (E.Normal (next,db)))
    | None -> norm s a db

let served (profiles:TLS13.Types.hostname -> P.profile) (clock:SZ.t{SZ.v clock > 0}) (e:C.setup) (rest:CW.drive e)
  (s:F.state) (a:N.action{CW.enabled e s a}) :
  Lemma (match select profiles clock e.index s a with
    | Some next -> dispatch profiles clock e rest s a == Oracle.Ret next /\ next.F.flights == s.F.flights /\
      next.F.base.C.offers == s.F.base.C.offers
    | None -> dispatch profiles clock e rest s a == rest s a) = ()
