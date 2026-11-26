module Atlas.KeySchedule.ClassicalBuild

friend TLS13.KEX

let profile () : Lemma (not TLS13.KEX.client_offers_hybrid /\ TLS13.KEX.server_prefers_hybrid) = ()
