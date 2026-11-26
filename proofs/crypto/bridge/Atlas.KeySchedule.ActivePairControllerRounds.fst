module Atlas.KeySchedule.ActivePairControllerRounds

module T = Atlas.KeySchedule.ActiveTargetInteraction
module R = Atlas.KeySchedule.ActiveFinishedRouter
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module C = TLS13.Crypto.Spec
module O = SSProve.Oracle
module D = SSProve.Distribution

#set-options "--z3rlimit 10"

// A drive produces the distribution of the next selected boundary. Keep
// that distribution suspended: a successful fresh verification wins before
// the intervening scheduler is sampled.
noeq type cursor (s:Type0) =
  | At : s -> cursor s
  | Between : D.dist s -> cursor s

let map_turn (#a #b:Type0) (#h:H.handle) (#alg:C.aead_alg) (f:a -> b) (op:T.turn h alg a) : T.turn h alg b =
  match op with
  | T.Stop -> T.Stop
  | T.Move v -> T.Move (f v)
  | T.Coin l r -> T.Coin (f l) (f r)
  | T.Draw d -> T.Draw (D.map f d)
  | T.Output q k -> T.Output q (fun v -> f (k v))
  | T.Seal fmt bytes k -> T.Seal fmt bytes (fun v -> f (k v))
  | T.OpenRecord open_ wire k -> T.OpenRecord open_ wire (fun v -> f (k v))
  | T.Send t fmt cap k -> T.Send t fmt cap (fun v bytes -> f (k v bytes))
  | T.Receive t m seq buf p open_ wire k -> T.Receive t m seq buf p open_ wire (fun v -> f (k v))
  | T.Drain t m seq buf p k -> T.Drain t m seq buf p (fun v -> f (k v))
  | T.Verify t tag k -> T.Verify t tag (fun v -> f (k v))

private let rec draws (#a #b:Type0) (#h:H.handle) (d:D.dist a) (f:a -> b) (go:b -> R.program h) :
  Lemma (O.bind (O.sample (D.map f d)) go == O.bind (O.sample d) (fun v -> go (f v))) (decreases d) =
  match d with | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> draws l f go; draws r f go

private let equivalent (#a #b:Type0) (#h:H.handle) (#alg:C.aead_alg) (hash:Hash.hash) (k:C.aead_key alg) (iv:C.aead_nonce)
  (f:a -> b) (go:b -> R.program h) (v:T.turn h alg a) =
  T.advance hash k iv (map_turn f v) go == T.advance hash k iv v (fun x -> go (f x))

let mapped (#a #b:Type0) (#h:H.handle) (#alg:C.aead_alg) (hash:Hash.hash) (k:C.aead_key alg) (iv:C.aead_nonce)
  (f:a -> b) (op:T.turn h alg a) (go:b -> R.program h) :
  Lemma (T.advance hash k iv (map_turn f op) go == T.advance hash k iv op (fun v -> go (f v))) =
  let proof : squash (equivalent hash k iv f go op) =
    match op as v returns squash (equivalent hash k iv f go v) with
    | T.Draw d -> assert (equivalent hash k iv f go (T.Draw d)) by
        (FStar.Tactics.norm [delta_only [`%equivalent;`%map_turn;`%T.advance]; iota; zeta];
         FStar.Tactics.apply_lemma (`draws)); ()
    | T.Stop -> ()
    | T.Move _ -> ()
    | T.Coin _ _ -> ()
    | T.Output q c -> assert (equivalent hash k iv f go (T.Output q c)) by (FStar.Tactics.norm [delta_only [`%equivalent;`%map_turn;`%T.advance]; iota; zeta]; FStar.Tactics.trefl ()); ()
    | T.Seal _ _ _ -> ()
    | T.OpenRecord _ _ _ -> ()
    | T.Send t fmt cap c -> assert (equivalent hash k iv f go (T.Send t fmt cap c)) by (FStar.Tactics.norm [delta_only [`%equivalent;`%map_turn;`%T.advance]; iota; zeta]; FStar.Tactics.trefl ()); ()
    | T.Verify t tag c -> assert (equivalent hash k iv f go (T.Verify t tag c)) by (FStar.Tactics.norm [delta_only [`%equivalent;`%map_turn;`%T.advance]; iota; zeta]; FStar.Tactics.trefl ()); ()
    | T.Receive t m seq b p o wire c -> assert (equivalent hash k iv f go (T.Receive t m seq b p o wire c)) by (FStar.Tactics.norm [delta_only [`%equivalent;`%map_turn;`%T.advance]; iota; zeta]; FStar.Tactics.trefl ()); ()
    | T.Drain t m seq b p c -> assert (equivalent hash k iv f go (T.Drain t m seq b p c)) by (FStar.Tactics.norm [delta_only [`%equivalent;`%map_turn;`%T.advance]; iota; zeta]; FStar.Tactics.trefl ()); () in
  ()

type drive (h:H.handle) (alg:C.aead_alg) (s:Type0) = s -> T.turn h alg (D.dist s)

let choose (#h:H.handle) (#alg:C.aead_alg) (#s:Type0) (step:drive h alg s) (pc:cursor s) : T.turn h alg (cursor s) =
  match pc with
  | At x -> map_turn Between (step x)
  | Between d -> T.Draw (D.map At d)

let interleaved (#h:H.handle) (#alg:C.aead_alg) (#s:Type0) (step:drive h alg s) (hash:Hash.hash)
  (k:C.aead_key alg) (iv:C.aead_nonce) (d:D.dist s) (go:cursor s -> R.program h) :
  Lemma (T.advance hash k iv (choose step (Between d)) go == O.bind (O.sample d) (fun v -> go (At v))) =
  calc (==) {
    T.advance hash k iv (choose step (Between d)) go;
    == {assert (T.advance hash k iv (choose step (Between d)) go == O.bind (O.sample (D.map At d)) go)
        by (FStar.Tactics.trefl ())} O.bind (O.sample (D.map At d)) go;
    == {draws d At go} O.bind (O.sample d) (fun v -> go (At v));
  }

let suffix (#h:H.handle) (#alg:C.aead_alg) (#s:Type0) (step:drive h alg s) (hash:Hash.hash)
  (rounds:nat) (initial:s) = T.suffix (choose step) hash (Atlas.KeySchedule.ActivePairRoundFuel.turns rounds) (At initial)
