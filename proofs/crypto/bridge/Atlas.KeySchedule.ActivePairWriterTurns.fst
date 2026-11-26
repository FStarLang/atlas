module Atlas.KeySchedule.ActivePairWriterTurns

open FStar.Real
module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module H = Atlas.KeySchedule.ActiveFinishedInstall
module N = Atlas.KeySchedule.ActiveHandshake
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Mac = Atlas.KeySchedule.ActiveFinished
module C = TLS13.Crypto.Spec
module D = SSProve.Distribution
module Score = Atlas.KeySchedule.ActivePairTurnScore
module Wait = Atlas.KeySchedule.ActivePairControllerInterleave

let between (#l #db:Type0) (#h:H.handle) (#alg:C.aead_alg) (#client:N.sid)
  (choose:M.state l client -> T.turn h alg (M.state l client))
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (pad:nat) (turns:nat{pad+1 <= turns})
  (d:D.dist (J.boundary l)) (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (st:db) (seen:list Mac.word) :
  Lemma (requires choose (M.Between d) == M.sample d)
    (ensures (let go = T.run choose hash key iv pad in
      R.run (Wait.bind_draw (D.map (M.Boundary #l #client) d) go) step st (mac fin) seen <=.
        R.run (T.run choose hash key iv turns (M.Between d)) step st (mac fin) seen)) =
  let go = T.run choose hash key iv pad in
  assert (T.advance hash key iv (M.sample #l #alg #h #client d) go ==
    Wait.bind_draw (D.map (M.Boundary #l #client) d) go) by (FStar.Tactics.trefl ());
  assert (T.run choose hash key iv (pad+1) (M.Between d) ==
    T.advance hash key iv (choose (M.Between d)) go) by
    (FStar.Tactics.norm [delta_only [`%T.run]; iota; zeta]; FStar.Tactics.smt ());
  Score.monotone choose hash key iv (pad+1) turns step mac fin (M.Between d) st seen

let lifted (#l #db:Type0) (#h:H.handle) (#alg:C.aead_alg) (#client:N.sid)
  (choose:M.state l client -> T.turn h alg (M.state l client)) (z:J.boundary l)
  (turn:T.turn h alg (D.dist (J.boundary l))) (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (pad:nat) (turns:nat{pad+2 <= turns}) (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (st:db) (seen:list Mac.word) :
  Lemma (requires choose (M.Boundary z) == Map.map_turn M.writing (Map.map_turn Map.Between turn) /\
      (forall d. choose (M.Between d) == M.sample d))
    (ensures (let go = T.run choose hash key iv pad in
      R.run (T.advance hash key iv turn (fun d -> Wait.bind_draw (D.map (M.Boundary #l #client) d) go)) step st (mac fin) seen <=.
        R.run (T.run choose hash key iv turns (M.Boundary z)) step st (mac fin) seen)) =
  let middle = Map.map_turn Map.Between turn in
  let large = T.run choose hash key iv (turns-1) in
  let small (d:D.dist (J.boundary l)) = Wait.bind_draw (D.map (M.Boundary #l #client) d) (T.run choose hash key iv pad) in
  let one d (db':db) hist : Lemma (R.run (small d) step db' (mac fin) hist <=.
    R.run (large (M.writing (Map.Between d))) step db' (mac fin) hist) =
    between choose hash key iv pad (turns-1) d step mac fin db' hist in
  FStar.Classical.forall_intro_3 one;
  Score.advance hash key iv turn small (fun d -> large (M.writing (Map.Between d))) step mac fin st seen;
  Map.mapped hash key iv Map.Between turn (fun v -> large (M.writing v));
  Map.mapped hash key iv M.writing middle large;
  assert (T.run choose hash key iv turns (M.Boundary z) == T.advance hash key iv (choose (M.Boundary z)) large) by
    (FStar.Tactics.norm [delta_only [`%T.run]; iota; zeta]; FStar.Tactics.smt ())

// Both runners execute the same selected writer turn and scheduler draw.
// Only their continuation at the next boundary differs.
noeq type execution (l db:Type0) (client:N.sid) (h:H.handle) (alg:C.aead_alg)
  (choose:M.state l client -> T.turn h alg (M.state l client)) (z:J.boundary l)
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) = {
  go:M.state l client -> R.program h;
  root:R.program h;
  writer:(turn:T.turn h alg (D.dist (J.boundary l)) -> unit ->
    Lemma (requires choose (M.Boundary z) == Map.map_turn M.writing (Map.map_turn Map.Between turn))
      (ensures R.run (T.advance hash key iv turn
          (fun d -> Wait.bind_draw (D.map (M.Boundary #l #client) d) go)) step store (mac fin) seen <=.
        R.run root step store (mac fin) seen))
}

let joined (#l #db:Type0) (#client:N.sid) (#h:H.handle) (#alg:C.aead_alg)
  (choose:M.state l client -> T.turn h alg (M.state l client)) (z:J.boundary l)
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (pad:nat) (turns:nat{pad+2 <= turns})
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word)
  (_:unit{forall d. choose (M.Between d) == M.sample d}) :
  e:execution l db client h alg choose z hash key iv step mac fin store seen{
    e.go == T.run choose hash key iv pad /\ e.root == T.run choose hash key iv turns (M.Boundary z)} =
  {go=T.run choose hash key iv pad; root=T.run choose hash key iv turns (M.Boundary z);
   writer=(fun turn () -> lifted choose z turn hash key iv pad turns step mac fin store seen)}

noeq type single (l db:Type0) (client:N.sid) (h:H.handle) (alg:C.aead_alg)
  (choose:M.state l client -> T.turn h alg (M.state l client)) (z:J.boundary l)
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce)
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) = {
  next:M.state l client -> R.program h;
  start:R.program h;
  advance:(unit -> Lemma (R.run (T.advance hash key iv (choose (M.Boundary z)) next) step store (mac fin) seen <=.
    R.run start step store (mac fin) seen))
}

let joined_single (#l #db:Type0) (#client:N.sid) (#h:H.handle) (#alg:C.aead_alg)
  (choose:M.state l client -> T.turn h alg (M.state l client)) (z:J.boundary l)
  (hash:Hash.hash) (key:C.aead_key alg) (iv:C.aead_nonce) (pad:nat) (turns:nat{pad+1 <= turns})
  (step:R.handler h db) (mac:Mac.mac) (fin:Mac.word) (store:db) (seen:list Mac.word) :
  e:single l db client h alg choose z hash key iv step mac fin store seen{
    e.next == T.run choose hash key iv pad /\ e.start == T.run choose hash key iv turns (M.Boundary z)} =
  {next=T.run choose hash key iv pad; start=T.run choose hash key iv turns (M.Boundary z);
   advance=(fun () ->
     assert (T.run choose hash key iv (pad+1) (M.Boundary z) ==
       T.advance hash key iv (choose (M.Boundary z)) (T.run choose hash key iv pad)) by (
       FStar.Tactics.norm [delta_once [`%T.run]; iota; zeta]; FStar.Tactics.smt ());
     Score.monotone choose hash key iv (pad+1) turns step mac fin (M.Boundary z) store seen)}

