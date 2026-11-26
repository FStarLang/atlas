module Atlas.KeySchedule.ActiveRoutedCheck

open Atlas.KeySchedule.ActiveProducerRoute
module Cut = Atlas.KeySchedule.ActiveCut
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module I = Atlas.KeySchedule.ActiveFinishedInstall
module Addr = Atlas.KeySchedule.ActiveReportHandle
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Obs = Atlas.KeySchedule.ActiveCutObservation
module Rep = Atlas.KeySchedule.ActiveFirstReport
module Bounds = Atlas.KeySchedule.ActiveTranscriptBounds
module K = TLS13.Keys
module L = FStar.List.Tot
open FStar.Real
module Router = Atlas.KeySchedule.ActiveFinishedRouter
module Mixed = Atlas.KeySchedule.ActiveMixedFinishedStep
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module MAC = Atlas.KeySchedule.ActiveFinished

private let win (#h:I.handle) (#s:Type0) (hash:Hash.hash) (msg:Hash.input) (v:MAC.word)
  (handler:Router.handler h s) (store:s) (next:bool -> Router.program h)
  (tag:MAC.word -> MAC.word) (ds:list MAC.word)
  : Lemma (requires tag (hash msg) == v /\ not (L.mem (hash msg) ds))
    (ensures Router.run (Mixed.check hash msg v next) handler store tag ds == 1.0R) = ()

let reported_check (#s:Type0) (r:Cut.cut CS.connection_state) (msg:B.bytes) (v:MAC.word)
  (h:I.handle{Addr.report_address r == Some h})
  (hash:Hash.hash{Hash.realizes hash}) (mac:MAC.mac{MAC.realizes mac})
  (handler:Router.handler h s) (store:s) (next:bool -> Router.program h)
  : Lemma (requires Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg v))
    (ensures Some? r.observed /\ B.length msg <= Bounds.limit /\
      Router.run (Mixed.check hash msg v next) handler store
        (mac (K.finished_key (Some?.v r.observed).server_hs)) (seen h r.prior) == 1.0R) =
  reported r msg v;
  let k = K.finished_key (Some?.v r.observed).server_hs in
  assert (hash msg == C.sha256 msg);
  assert (mac k (hash msg) == v);
  win hash msg v handler store next (mac k) (seen h r.prior)

let suffix_check (#s:Type0) (r:Cut.cut CS.connection_state) (msg:B.bytes) (v:MAC.word)
  (h:I.handle{Addr.report_address r == Some h}) (later older:list FC.tick{r.prior == L.append later older})
  (hash:Hash.hash{Hash.realizes hash}) (mac:MAC.mac{MAC.realizes mac})
  (handler:Router.handler h s) (store:s) (next:bool -> Router.program h)
  : Lemma (requires Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg v))
    (ensures Some? r.observed /\ B.length msg <= Bounds.limit /\
      Router.run (Mixed.check hash msg v next) handler store
        (mac (K.finished_key (Some?.v r.observed).server_hs)) (seen h later) == 1.0R) =
  reported r msg v;
  seen_append h later older;
  let k = K.finished_key (Some?.v r.observed).server_hs in
  FStar.List.Tot.Properties.append_mem (seen h later) (seen h older) (C.sha256 msg);
  win hash msg v handler store next (mac k) (seen h later)

