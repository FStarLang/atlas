module Atlas.KeySchedule.ActiveAppBackedRefresh

module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module W = Atlas.KeySchedule.ActiveAppCachedWalk
module N = Atlas.KeySchedule.ActiveHandshake
module E = SSProve.Stopped
module D = SSProve.Distribution
module O = SSProve.Oracle
module H = SSProve.Hoare
module DB = TLS.Components
module Ext = TLS.StateExtension
module R = Atlas.KeySchedule.ActiveAppRefreshLedger
module Flight = Atlas.KeySchedule.ActivePairHelloGame
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module DH = Atlas.KeySchedule.DH
module Peer = Atlas.KeySchedule.ActiveAppPeerFlight
module Nodes = Atlas.KeySchedule.NoPSKExecution
module Store = Atlas.KeySchedule.ActiveSharedSchedule
module Plan = Atlas.KeySchedule.Plan
module A = Atlas.KeySchedule.Adaptive
module Ex = Atlas.KeySchedule.AdaptiveExecution
module X = Atlas.KeySchedule.Encoding
module Cr = TLS13.Crypto.Spec
module Ref = Atlas.KeySchedule.ActiveFocusedRefresh
module Ent = Atlas.KeySchedule.Entropy
module FP = Atlas.KeySchedule.ActiveAppFlightPlan
module Grown = Atlas.KeySchedule.ActiveAppGrownExponents

let saved (pc:F.state) (id offered cap index:nat) (peer:Cr.x25519_public) (h:N.rng_history)
  (rc:Flight.receipt) (answers:option (A.answer & A.answer)) (db:DB.state{Fin.backed pc db})
  (_:unit{match rc.issued,answers with | Some (y,raw),Some _ ->
    let t = X.from_bytes raw in Some? (Store.key db (Plan.address (Nodes.make_nodes (DH.encode peer) y t t).master))
    | _,_ -> True}) :
  Lemma (Fin.backed (F.finish index pc id offered cap peer h rc answers) db) =
  let next = F.finish index pc id offered cap peer h rc answers in
  let each (j:N.sid) (v:F.entry) : Lemma (F.lookup j next.flights == Some v ==>
    Some? (Store.key db (Plan.address (F.nodes v).master))) =
    introduce _ ==> _ with (if j = id then (
      match rc.issued,answers with | Some _,Some _ -> () | _,_ -> false_elim ())
      else assert (F.lookup j pc.flights == Some v)) in
  FStar.Classical.forall_intro_2 each

let leaf (e:C.setup) (pc:F.state) (id offered cap limit:nat) (peer:Cr.x25519_public) (h:N.rng_history)
  (pk:nat) (db:DB.state{W.inv e pc db /\ Fin.backed pc db /\ Slot.slot e.dh db pk})
  (rc:Flight.receipt{match rc.issued with | Some (y,_) -> y == pk | None -> True}) :
  Lemma (let done_ = F.finish e.index pc id offered cap peer h in
    D.supported (E.run (R.read_turn e.parse limit peer done_ rc) (C.step e) db) (H.outcome Fin.backed)) =
  let done_ = F.finish e.index pc id offered cap peer h in
  let cmd = R.read_turn e.parse limit peer done_ rc in
  match rc.issued with | None -> saved pc id offered cap e.index peer h rc None db ()
  | Some (y,raw) ->
    let x = DH.encode peer in let msg = X.from_bytes raw in
    if TLS13.Bytes.length raw <= limit && Atlas.KeySchedule.ActivePairPrivateGenerate.matches e.parse x y msg then (
      R.routed e.parse limit peer y raw rc done_;
      eliminate exists (seed:Cr.x25519_private). db.exponents pk == Some (DH.encode seed) /\ Slot.key e.dh seed == pk with (
        let r = Nodes.make_nodes x y msg msg in
        let u,client,server = Peer.resident e.pr e.parse e.dh seed peer msg db in
        [@@FStar.Attributes.inline_let_vc] let k (c s:A.answer) : Peer.code F.state = O.Ret (done_ rc (Some (c,s))) in
        assert (cmd == Peer.program x y r k);
        eliminate forall (a:Type0) (cont:A.answer -> A.answer -> Peer.code a).
          E.run (Peer.program x y r cont) (C.step e) db ==
          E.run (cont (Ex.answer (Plan.address r.client_handshake) client)
                      (Ex.answer (Plan.address r.server_handshake) server)) (C.step e) u with F.state k;
        Fin.backed_frame pc db u;
        saved pc id offered cap e.index peer h rc (Some (Ex.answer (Plan.address r.client_handshake) client,
          Ex.answer (Plan.address r.server_handshake) server)) u ()))
    else (assert (cmd == O.Ret (done_ rc None)); saved pc id offered cap e.index peer h rc None db ())

private let rec sampled (#a #b:Type0) (d:D.dist a) (k:a -> Peer.code b) (e:C.setup) (db:DB.state)
  (post:E.result (b & DB.state) -> prop) :
  Lemma (requires forall x. D.supported (E.run (k x) (C.step e) db) post)
    (ensures D.supported (E.run (O.bind (O.sample d) k) (C.step e) db) post) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> sampled l k e db post; sampled r k e db post | _ -> ()

private let call (#q #b #s:Type0) (#r:q -> Type0) (op:q) (k:r op -> O.code q r b)
  (step:E.handler q r s) (db:s) (post:E.result (b & s) -> prop) (good:r op -> s -> prop)
  (_:unit{D.supported (step op db) (H.outcome good) /\
    post E.Win /\ (forall v u. good v u ==> D.supported (E.run (k v) step u) post)}) :
  Lemma (D.supported (E.run (O.Call op k) step db) post) =
  [@@FStar.Attributes.inline_let_vc] let cont (p:r op & s) = E.run (k (fst p)) step (snd p) in
  let one (out:E.result (r op & s)) : Lemma (H.outcome good out ==> D.supported (E.finish cont out) post) =
    match out with | E.Win | E.Normal _ -> () in
  FStar.Classical.forall_intro one;
  D.supported_mono (step op db) (H.outcome good) (fun out -> D.supported (E.finish cont out) post);
  D.supported_bind #(E.result (r op & s)) #(E.result (b & s)) (step op db) (E.finish cont) post;
  assert (E.run (O.Call op k) step db == D.bind (step op db) (E.finish (fun p -> E.run (k (fst p)) step (snd p))))
    by (FStar.Tactics.trefl ())

let refresh (e:C.setup) (codec:Atlas.KeySchedule.ActiveClassicalFlight.functions)
  (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (pc:F.state) (id offered cap limit:nat)
  (p:FP.selection) (db:DB.state{W.inv e pc db /\ Fin.backed pc db}) :
  Lemma (D.supported (E.run (F.command e codec policy pc id offered cap limit p) (C.step e) db) (H.outcome Fin.backed)) =
  let h = pc.base.rng in let finish = F.finish e.index pc id offered cap p.pk in
  let build = FP.build codec p.flight in let ready = Flight.probe e.dh p.pk in let room = FP.room p.flight in
  let k = R.on_draw h e.parse limit p.pk build ready room cap p.ticks finish in
  let step = C.step e in let post = H.outcome Fin.backed in
  [@@FStar.Attributes.inline_let_vc] let slot (pk:nat) (s:DB.state) = Slot.slot e.dh s pk /\ s.stores == db.stores in
  [@@FStar.Attributes.inline_let_vc] let gen (pk:nat) (s:DB.state) = slot pk s /\ Grown.grown db s in
  Atlas.KeySchedule.ActiveSharedSlots.generated_slot e.pr e.parse e.dh db;
  Grown.checked e.pr e.parse (DH.completion e.dh) db (TLS.Core.Generate DH.group_id) db;
  H.join (step (TLS.Core.Generate DH.group_id) db) slot (fun _ s -> Grown.grown db s) gen;
  let fresh (r:Ref.nonce) : Lemma (D.supported (E.run (Ref.fresh k r) step db) post) =
    let each (pk:nat) (s:DB.state) : Lemma (gen pk s ==> D.supported (E.run (Ref.tail k r pk) step s) post) =
      introduce _ ==> _ with (
        Ext.same_stores db s; TLS.CoreProvenance.same_stores e.pr 0 db s; Fin.backed_frame pc db s;
        let rc = Flight.finish build ready room cap p.ticks r pk in
        leaf e pc id offered cap limit p.pk (R.record_draw h true) pk s rc;
        let aux (a:Ref.aux) : Lemma (D.supported (E.run (k r pk a) step s) post) = () in
        FStar.Classical.forall_intro aux; sampled (Ent.sample 64) (k r pk) e s post) in
    FStar.Classical.forall_intro_2 each;
    call (TLS.Core.Generate DH.group_id) (Ref.tail k r) step db post gen () in
  FStar.Classical.forall_intro fresh; sampled (Ent.sample 32) (Ref.fresh k) e db post;
  saved pc id offered cap e.index p.pk (R.record_draw h false) Flight.failed None db ()
