module Atlas.KeySchedule.ActiveInstalledReaderBounds

module J = Atlas.KeySchedule.ActivePairJointState
module R = Atlas.KeySchedule.ActivePairReaderState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Cert = Atlas.KeySchedule.ClientCertificate
module Drain = Atlas.KeySchedule.ActiveClientProtectedDrain
module TB = Atlas.KeySchedule.ActiveTranscriptBounds


val selected_at (g:J.reading) (rd:R.result) (ep:E.local{J.installed_at g rd ep}) (leaf:nat{Cert.wire_bound <= leaf}) :
  Lemma (Drain.selected TB.limit leaf ep.conn)

val selected (g:J.issued) (rd:R.result) (ep:E.local{J.installed g rd ep}) (leaf:nat{Cert.wire_bound <= leaf}) :
  Lemma (Drain.selected TB.limit leaf ep.conn)
