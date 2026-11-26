module Atlas.KeySchedule.ActiveAppSimulatorFrame

module P = Atlas.KeySchedule.ActiveAppHiddenPair
module F = TLS.OutputFunctionality
module C = TLS.Core
module K = TLS.Store
module O = SSProve.Oracle
module E = SSProve.Stopped
module CT = SSProve.Context

private let call (#a:Type0) (p:P.pair) (q:F.request) (k:F.response q -> P.program a) :
  Lemma (P.unread p (O.Call q k) == (P.allowed p q /\ (forall v. P.unread p (k v)))) =
  assert (P.unread p (O.Call q k) == (P.allowed p q /\ (forall v. P.unread p (k v)))) by (FStar.Tactics.trefl ())

private let bind_call (#a #b:Type0) (p:P.pair) (q:F.request) (f:F.response q -> P.program a) (k:a -> P.program b) :
  Lemma (P.unread p (O.bind (O.Call q f) k) == (P.allowed p q /\ (forall v. P.unread p (O.bind (f v) k)))) =
  assert (P.unread p (O.bind (O.Call q f) k) == (P.allowed p q /\ (forall v. P.unread p (O.bind (f v) k)))) by (FStar.Tactics.trefl ())

let rec bind (#a #b:Type0) (p:P.pair) (code:P.program a{P.unread p code}) (k:(a -> P.program b){forall v. P.unread p (k v)}) :
  Lemma (P.unread p (O.bind code k)) (decreases code) =
  match code with | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> bind p l k; bind p r k
  | O.Call q f ->
    call p q f; FStar.Classical.forall_intro (fun v -> bind p (f v) k);
    bind_call p q f k

private let link_law (a:Type0) (p:P.pair) (q:F.simulator_request) =
  k:(F.simulator_response q -> O.code F.simulator_request F.simulator_response a) ->
  Lemma (requires forall v. P.unread p (O.link (k v) F.simulator_interface))
    (ensures P.unread p (O.link (O.Call q k) F.simulator_interface))

private let linked_call (#a:Type0) (p:P.pair) (q:F.simulator_request) : link_law a p q =
  match q as q' returns link_law a p q' with
  | F.Sample h -> fun k -> assert (P.unread p (O.link (O.Call (F.Sample h) k) F.simulator_interface) ==
    (True /\ (forall v. P.unread p (O.link (k v) F.simulator_interface)))) by (FStar.Tactics.trefl ())
  | F.Supply h key -> fun k -> assert (P.unread p (O.link (O.Call (F.Supply h key) k) F.simulator_interface) ==
    (True /\ (forall v. P.unread p (O.link (k v) F.simulator_interface)))) by (FStar.Tactics.trefl ())
  | F.Binder h -> fun k ->
    assert (P.unread p (O.link (O.Call (F.Binder h) k) F.simulator_interface) ==
      ((h <> p.c /\ h <> p.s) /\ (forall v. P.unread p (O.link (k v) F.simulator_interface)))) by (FStar.Tactics.trefl ())

let rec simulator (#a:Type0) (p:P.pair) (code:O.code F.simulator_request F.simulator_response a) :
  Lemma (P.unread p (O.link code F.simulator_interface)) (decreases code) =
  match code with | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> simulator p l; simulator p r
  | O.Call q k ->
    FStar.Classical.forall_intro (fun v -> simulator p (k v));
    linked_call p q k

let allowed (p:P.pair) (q:C.request) = match q with | C.GetOutput h -> h <> p.c /\ h <> p.s | _ -> True
let rec unread (#a:Type0) (p:P.pair) (code:O.code C.request C.response a) : Tot prop (decreases code) =
  match code with | O.Ret _ | O.Fail -> True
  | O.Flip l r | O.Choose _ l r -> unread p l /\ unread p r
  | O.Call q k -> allowed p q /\ (forall v. unread p (k v))

let request (#s:Type0) (p:P.pair) (sim:F.simulator s) (q:C.request{allowed p q}) (st:s) :
  Lemma (P.unread p (F.implementation sim q st)) =
  match q with
  | C.GetOutput h ->
    assert (P.unread p (F.implementation sim (C.GetOutput h) st) ==
      ((h <> p.c /\ h <> p.s) /\ (forall (_:K.tagged & bool). True))) by (FStar.Tactics.trefl ())
  | _ -> simulator p (sim q st)

private let core_call (#a:Type0) (p:P.pair) (q:C.request) (k:C.response q -> O.code C.request C.response a) :
  Lemma (unread p (O.Call q k) == (allowed p q /\ (forall v. unread p (k v)))) =
  assert (unread p (O.Call q k) == (allowed p q /\ (forall v. unread p (k v)))) by (FStar.Tactics.trefl ())

private let after (#a #s:Type0) (sim:F.simulator s) (q:C.request) (k:C.response q -> O.code C.request C.response a)
  (v:E.result (C.response q & s)) : P.program (E.result (a & s)) =
  match v with | E.Win -> O.Ret E.Win | E.Normal (x,t) -> CT.reduce (k x) (F.implementation sim) t

private let reduced_call (#a #s:Type0) (p:P.pair) (sim:F.simulator s) (q:C.request) (k:C.response q -> O.code C.request C.response a) (st:s) :
  Lemma (P.unread p (CT.reduce (O.Call q k) (F.implementation sim) st) ==
    P.unread p (O.bind (F.implementation sim q st) (after sim q k))) =
  assert (P.unread p (CT.reduce (O.Call q k) (F.implementation sim) st) ==
    P.unread p (O.bind (F.implementation sim q st) (after sim q k))) by (FStar.Tactics.trefl ())

let rec reduce (#a #s:Type0) (p:P.pair) (sim:F.simulator s) (code:O.code C.request C.response a{unread p code}) (st:s) :
  Lemma (P.unread p (CT.reduce code (F.implementation sim) st)) (decreases code) =
  match code with | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> reduce p sim l st; reduce p sim r st
  | O.Call q k ->
    core_call p q k;
    let each (v:E.result (C.response q & s)) : Lemma (P.unread p (after sim q k v)) =
      match v with | E.Win -> () | E.Normal (x,t) -> reduce p sim (k x) t in
    FStar.Classical.forall_intro each;
    request p sim q st; bind p (F.implementation sim q st) (after sim q k);
    reduced_call p sim q k st
