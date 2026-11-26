module Atlas.KeySchedule.ClassicalBuild

val profile : unit -> Lemma (not TLS13.KEX.client_offers_hybrid /\ TLS13.KEX.server_prefers_hybrid)
