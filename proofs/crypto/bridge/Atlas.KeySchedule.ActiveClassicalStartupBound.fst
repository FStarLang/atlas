module Atlas.KeySchedule.ActiveClassicalStartupBound

open FStar.Real
module EP = Atlas.KeySchedule.ActiveClassicalEndpoints
module C = Atlas.KeySchedule.ActiveClientOfferProjection
module Project = Atlas.KeySchedule.ActiveClassicalClientProjection
module Check = Atlas.KeySchedule.ActiveClientCheckProjection
module Guard = Atlas.KeySchedule.ActiveInitializedProjection
module Startup = Atlas.KeySchedule.ActiveEndpointStartup
module Once = Atlas.KeySchedule.ActiveClientOnce
module Replay = Atlas.KeySchedule.ActiveStartupReplay
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module P = Atlas.KeySchedule.ActiveTraceProjection
module U = Atlas.KeySchedule.ActiveCredentialUnion
module A = Atlas.KeySchedule.ActiveAliases
module X = Atlas.KeySchedule.X25519
module H = Atlas.KeySchedule.ClientHelloSampling
module SZ = FStar.SizeT
module D = SSProve.Distribution
module B = TLS13.Bytes
module Cut = Atlas.KeySchedule.ActiveCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Birth = Atlas.KeySchedule.ActiveSessionStart
module G = Atlas.KeySchedule.ActiveGhostScore
module Loss = Atlas.KeySchedule.ActiveSchedulerLoss

private let allocated (k:N.kernel E.local) (c:N.cell E.local{c.side == N.Client /\ Birth.initial k c}) :
  Lemma (exists name. c.local == k.init_client name) =
  eliminate exists name. Birth.from k c name with (
    (match N.lookup name k.credentials with | None | Some _ -> ());
    introduce exists nm. c.local == k.init_client nm with name and ())

private let rec history (k:N.kernel E.local{forall name. Once.initial_drive k (k.init_client name)})
  (sid:N.sid) (past:list (Cut.tick E.local)) :
  Lemma (requires Cut.valid k past /\ Chain.chain past /\ Birth.firsts k past /\ P.steps Check.spec (P.trace E.project past))
    (ensures (match Chain.last sid past with | Some (N.Client,_,ep,true) ->
      (exists name. Once.once (k.init_client name) ep) | _ -> True)) (decreases past) =
  match past with | [] -> () | Cut.Quiet _::tl -> history k sid tl
  | Cut.Ran i c input cap work q::tl ->
    history k sid tl;
    if i = sid && c.side = N.Client && q.outcome = N.Running then (
      (match Chain.last sid tl with | None -> allocated k c | Some _ -> ());
      assert (exists name. Once.once (k.init_client name) c.local);
      eliminate exists name. Once.once (k.init_client name) c.local with (
        let initial = k.init_client name in
        (if c.local == initial then (
          let pred (out:N.quantum E.local N.Client (B.length input) cap) = out.outcome == N.Running ==> Once.once initial out.local' in
          assert (Once.initial_drive k initial);
          eliminate forall h bs n (w:pos). D.supported (k.drive N.Client initial h bs n w)
            (fun out -> out.outcome == N.Running ==> Once.once initial out.local')
          with (Cut.rng tl) input cap work;
          Cut.on_branch (k.drive N.Client c.local (Cut.rng tl) input cap work) q pred)
        else Once.stamp c.local q);
        introduce exists nm. Once.once (k.init_client nm) q.local' with name and ()))

let initial_if_empty (k:N.kernel E.local{Guard.implements C.domain k E.project Check.spec /\
  Guard.initializes C.domain k /\ (forall name. Once.initial_drive k (k.init_client name))})
  (st:T.state E.local{T.invariant k st}) (i:N.sid)
  (c:N.cell E.local{st.world.at i == Some c /\ c.live /\ c.side == N.Client /\ not (Once.started c.local)}) :
  Lemma (exists name. c.local == k.init_client name) =
  Guard.from_history C.domain E.project Check.spec k st;
  history k i st.past;
  assert (Chain.slot st.world st.past i /\ Birth.fresh k st.world st.past i);
  match Chain.last i st.past with | None -> allocated k c | Some _ -> ()

let security (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (s:U.provisioning count)
  (bs:list (A.binding s)) (f:EP.parameters pub time n) (fuel:SZ.t{SZ.v fuel > 0})
  (tail:N.kernel E.local{X.realizes f.x /\ H.realizes_p256 f.p256 /\ Guard.implements C.domain tail E.project Check.spec})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (b:N.limits) (a:N.strategy) :
  Lemma (G.probability (T.experiment b (EP.kernel s bs f fuel tail ()) a) Replay.alarm <=.
    of_int (Loss.pairs 0 b.actions) *. SSProve.Word.point_mass 256) =
  let k = EP.kernel s bs f fuel tail () in let rest = EP.rest s bs f tail in
  Startup.initial pub (A.directory bs) fuel time rest f.policy f.x f.p256 ();
  Project.projection s bs f fuel tail ();
  introduce forall (st:T.state E.local) (i:N.sid) (offered cap:nat) (c:N.cell E.local).
    T.invariant k st /\ FStar.List.Tot.length st.past < b.actions /\ st.world.at i == Some c /\ c.live /\
      cap <= st.world.output_left /\ st.world.work_left > 0 ==>
    Replay.dispatch k c.side c.local st.world.rng (B.take (min offered (B.length c.pending)) c.pending) cap (min b.per_drive st.world.work_left)
  with introduce _ ==> _ with (
    let ep = c.local in let h = st.world.rng in let input = B.take (min offered (B.length c.pending)) c.pending in
    let work = min b.per_drive st.world.work_left in
    if c.side = N.Server || Once.started ep then D.supported_all (k.drive c.side ep h input cap work) (Replay.frame c.side ep)
    else (
      initial_if_empty k st i c;
      eliminate exists name. ep == k.init_client name with (
        let cfg = TLS13.Impl.ConnectionState.Repr.configured_connection_config name pub.trust_anchors time in
        let initial = E.initial_client cfg fuel in assert (ep == initial /\ Startup.select ep);
        let hist = Atlas.KeySchedule.ActiveClientStart.representative h in
        Startup.selected pub (A.directory bs) fuel time rest f.policy f.x f.p256 ep hist input B.empty cap work)));
  Replay.security b k a
