module Atlas.KeySchedule.TLS13EndToEnd

module Build = Atlas.KeySchedule.ClassicalBuild
module E2E = Atlas.KeySchedule.ActiveEndToEnd

let classical = Build.profile (); ()

let setup_point #c q dep = E2E.setup_point classical q dep

let authentication #c q b dep sec #t f rho = E2E.authentication classical q b dep sec f rho

let security #c q b dep sec #t coins f = E2E.security classical q b dep sec coins f

let records #c q b dep sec #t coins o alg xp h n real_family ideal_family prf integrity privacy =
  E2E.records classical q b dep sec coins o alg xp h n real_family ideal_family prf integrity privacy
