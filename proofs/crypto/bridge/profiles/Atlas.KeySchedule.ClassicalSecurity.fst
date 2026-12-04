module Atlas.KeySchedule.ClassicalSecurity

module H = Atlas.KeySchedule.ActiveClassicalHandshakeBound
module Build = Atlas.KeySchedule.ClassicalBuild
module Prefix = Atlas.KeySchedule.ActiveOfferRefreshNative

let offer_refresh_prefix #pub #time #n #count keys bs f clock tail client blank b a name z pr parse db =
  Build.profile (); Prefix.prefix #pub #time #n #count keys bs f clock tail () client blank b a name z pr parse db

let offer_refresh_boundary #pub #time #n #count keys bs f clock tail client blank b a name z pr parse db test =
  Build.profile (); Atlas.KeySchedule.ActiveOfferRefreshCommit.prefix #pub #time #n #count
    keys bs f clock tail () client blank b a name z pr parse db test

let protected_boundary_experiment #pub #time #n #count keys bs f clock tail client blank b a name z
  network ser clear width ticks rd fin tools hash turns expand mac fallback miss pr parse db test q =
  Build.profile (); Atlas.KeySchedule.ActiveOfferProtectedBoundary.experiment #pub #time #n #count
    keys bs f clock tail () client blank b a name z network ser clear width ticks rd fin tools
    hash turns expand mac fallback miss pr parse db test q

let authentication #c p time fuel = Build.profile (); H.sampled #c p time fuel ()

let provisioned_boundary_experiment #pub #time #n #count keys bs f clock tail client blank b a name z
  fallback miss pr parse db test q =
  Build.profile (); Atlas.KeySchedule.ActiveOfferHandlers.experiment #pub #time #n #count
    keys bs f clock tail () client blank b a name z fallback miss pr parse db test q

let matching_boundary_keys client blank b k a d f pr x parse prior plan v next miss test =
  Build.profile (); Atlas.KeySchedule.ActiveOfferKeyBoundary.keys client blank b k a d f pr x parse ()
    prior plan v next miss test

let issued_boundary_authentication #g = Atlas.KeySchedule.ActiveOfferAcceptanceBoundary.replay #g
let issued_program_authentication = Atlas.KeySchedule.ActiveOfferIssuedProgram.real
let real_authentication_reduction #pub #time #n #count keys bs f clock tail =
  Build.profile (); Atlas.KeySchedule.ActiveOfferRealBound.real #pub #time #n #count keys bs f clock tail ()
let checked_real_authentication #c #p #time #fuel =
  Build.profile (); H.checked_real #c #p #time #fuel ()
let checked_cut_authentication #c #p #time #fuel =
  Build.profile (); H.checked_cut #c #p #time #fuel ()
let guarded_authentication #c p time fuel = Build.profile (); H.guarded_sampled #c p time fuel ()
let guarded_application #c p time fuel = Build.profile (); H.guarded_application #c p time fuel ()
let guarded_nominated_records #c p time fuel =
  Build.profile (); Atlas.KeySchedule.ActiveClassicalRecordBound.guarded_nominated #c p time fuel ()
let charged_offer_entry = Atlas.KeySchedule.ActiveOfferIssuedEntry.supported
let issued_authentication_mass #pub #time #n #count keys bs f clock tail =
  Build.profile (); Atlas.KeySchedule.ActiveOfferIssuedEntry.classical #pub #time #n #count keys bs f clock tail ()
let native_authentication_mass #pub #time #n #count keys bs f clock tail =
  Build.profile (); Atlas.KeySchedule.ActiveOfferChargedMass.classical #pub #time #n #count keys bs f clock tail ()

let application #c p time fuel = Build.profile (); H.computational_application #c p time fuel ()
let charged_application #c p time fuel = Build.profile (); H.charged_application #c p time fuel ()
let nominated_records #c p time fuel =
  Build.profile (); Atlas.KeySchedule.ActiveClassicalRecordBound.nominated #c p time fuel ()
let charged_nominated_records #c p time fuel =
  Build.profile (); Atlas.KeySchedule.ActiveClassicalRecordBound.charged_nominated #c p time fuel ()

// Sampled App0 key secrecy with the tailored ideal-Core walk: the
// authentication bound plus, per acceptance index, the walk's averaged
// charge; the only secrecy hypotheses are DR/RH/ER at the scheduled program.
let sampled_secrecy #c p time fuel = Build.profile (); Atlas.KeySchedule.ActiveAppTopSecrecy.application #c p time fuel ()

// Sampled App0 key secrecy with an explicit budget: per acceptance index,
// the DR/RH/ER reduction cost plus twice (the share-collision term, the
// authentication bound and the share-origin ceiling). Walk coverage is
// proved; the configuration premises are the curve guard and client PKI.
let explicit_secrecy #c p time fuel = Build.profile (); Atlas.KeySchedule.ActiveAppExplicitSecrecy.application #c p time fuel ()

// Nominated records over the explicit App0 budget: no scheduler reduction
// or coupling certificate is supplied by the caller.
let explicit_nominated_records #c p time fuel =
  Build.profile (); Atlas.KeySchedule.ActiveExplicitRecordBound.nominated #c p time fuel ()

// BDEFKK key-schedule security (ePrint 2021/467, Thm. on the core key
// schedule): against any bounded Core adversary, which registers honest or
// dishonest PSKs, generates and combines DH shares, drives extractions and
// expansions adaptively and GETs every output (no test/reveal split), the
// real key schedule is indistinguishable from the ideal output
// functionality where honest outputs are uniform.
let key_schedule_security = TLS.Security.bound

// Non-vacuity of the configuration premise of `authentication`, the secrecy
// and the record theorems: concrete parameters, reduction helper and client
// residue realize a configured provision. `configured` discharges it for
// every trusted, bounded directory: a server drive may stutter (no native
// step), so the idle fallback serves every state no verified selector
// handles. `configured_with` accepts any other fallback meeting
// `ActiveClassicalWitness.serves`; `configurable` is the empty directory.
let configured #c time fuel q pub keys bs width other =
  Build.profile (); Atlas.KeySchedule.ActiveClassicalWitness.any #c time fuel () q pub keys bs width other
let configured_with #c time fuel q pub keys bs width other sv srv serving =
  Build.profile (); Atlas.KeySchedule.ActiveClassicalWitness.witness_given #c time fuel () q pub keys bs width other sv srv serving
// The same, from a fallback that need serve only positive-work drives.
let configured_positive #c time fuel q pub keys bs width other gap srv serving =
  Build.profile (); Atlas.KeySchedule.ActiveClassicalWitness.witness_positive #c time fuel () q pub keys bs width other gap srv serving
let configurable #c time fuel q pub keys width other =
  Build.profile (); Atlas.KeySchedule.ActiveClassicalWitness.empty #c time fuel () q pub keys width other
