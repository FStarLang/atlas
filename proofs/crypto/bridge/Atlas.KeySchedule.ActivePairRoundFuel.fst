module Atlas.KeySchedule.ActivePairRoundFuel

let turns (rounds:nat) : n:nat{n == 2*rounds} = rounds + rounds

// A reader may open, check a tag, and commit before the scheduler returns.
let reader (remaining:nat) : n:nat{3 <= n /\ n == 3 * (remaining + 1)} =
  3 * (remaining + 1)

let reader_next (remaining:nat) (r:nat{r < remaining}) :
  Lemma (reader r <= reader remaining - 3) = ()

let successor (pad:nat) : Lemma ((pad+1 = 0) == false /\ pad+1-1 == pad) = ()
