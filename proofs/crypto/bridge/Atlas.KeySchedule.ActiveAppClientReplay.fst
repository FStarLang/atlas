module Atlas.KeySchedule.ActiveAppClientReplay

module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Q = Atlas.KeySchedule.ActiveAppQuiet
module D = SSProve.Distribution
module B = TLS13.Bytes

// A refused drive did not execute the endpoint. A feed changes its FIFO,
// not its initial local state, and startup does not require an empty FIFO.
let rec fresh (id:N.sid) (h:N.history) : Tot (option TLS13.Types.hostname) (decreases h) =
  match h with | [] -> None | (a,r)::prior ->
    match a,r with
    | N.Start role name,N.Started i -> if i <> id then fresh id prior else
      (match role with | N.Client -> Some name | N.Server -> None)
    | N.Drive i _ _,N.Output _ _ | N.Disconnect i,N.Ok -> if i = id then None else fresh id prior
    | _ -> fresh id prior

let agrees (#s:Type0) (k:N.kernel s) (name:option TLS13.Types.hostname) (slot:option (N.cell s)) =
  match name with | None -> True | Some name -> match slot with | None -> False | Some c ->
    c.live /\ c.side == N.Client /\ c.local == k.init_client name

let tracks (#s:Type0) (k:N.kernel s) (w:N.world s) =
  forall id. agrees k (fresh id w.public_log) (w.at id)

let round (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s{tracks k w}) (a:N.action) :
  Lemma (D.supported (N.step b k w a) (tracks k)) =
  match a with
  | N.Start role name -> (match role,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Feed i _ | N.Disconnect i -> (match w.at i with | None | Some _ -> ())
  | N.Drive i offered cap -> match w.at i with | None -> () | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      let av = min offered (B.length c.pending) in let work = min b.per_drive w.work_left in
      let law = k.drive c.side c.local w.rng (B.take av c.pending) cap work in let answer = N.drive_answer w i c av cap work a in
      let each (q:N.quantum s c.side av cap) : Lemma (D.supported (answer q) (tracks k)) =
        Chain.drive_table w i c av cap work q;
        let u = N.finish_drive w i c av cap work q in
        let sigs = match c.side,c.intended with | N.Server,Some p -> FStar.List.Tot.append w.signatures (N.tag_attempts i p q.attempts)
          | _ -> w.signatures in
        Q.unchanged {w with signatures=sigs;work_left=w.work_left-work;output_left=w.output_left-cap;
          rng=FStar.List.Tot.append w.rng q.draws} i c.intended q.milestones;
        assert (u.public_log == w.public_log);
        let slot (id:N.sid) : Lemma (agrees k (fresh id ((a,N.Output q.emitted q.outcome)::w.public_log)) (u.at id)) =
          assert (agrees k (fresh id w.public_log) (w.at id)) in
        FStar.Classical.forall_intro slot in
      FStar.Classical.forall_intro each;
      D.supported_all law (fun q -> D.supported (answer q) (tracks k));
      D.supported_bind law answer (tracks k);
      N.scheduled_drive b k w i c offered cap)

module I = Atlas.KeySchedule.ActiveAppIngressReplay
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Alias = Atlas.KeySchedule.ActiveAliases
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Start = Atlas.KeySchedule.ActiveAppCachedStartup
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module W = Atlas.KeySchedule.ActiveAppCachedWalk
module T = Atlas.KeySchedule.ActiveChronology
module SZ = FStar.SizeT
module E = SSProve.Stopped
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Cmd = Atlas.KeySchedule.ActiveAppRefusalCommand
module Config = TLS13.Impl.ConnectionState.Repr
open FStar.Real

let rec run (#s:Type0) (b:N.limits) (k:N.kernel s) (a:N.strategy) (fuel:nat) (w:N.world s{tracks k w}) :
  Lemma (ensures D.supported (N.interact b k a fuel w) (tracks k)) (decreases fuel) =
  if fuel > 0 then (
    let next = N.interact b k a (fuel-1) in let follow = N.follow b k w next in
    let one (choice:option N.action) : Lemma (D.supported (follow choice) (tracks k)) =
      match choice with | None -> () | Some act ->
        let d = N.step b k w act in round b k w act;
        let sub (u:N.world s) : Lemma (tracks k u ==> D.supported (next u) (tracks k)) =
          introduce _ ==> _ with (run b k a (fuel-1) u) in
        FStar.Classical.forall_intro sub; D.supported_mono d (tracks k) (fun u -> D.supported (next u) (tracks k));
        D.supported_bind d next (tracks k) in
    FStar.Classical.forall_intro one; let choices = a w.public_log in
    D.supported_all choices (fun ch -> D.supported (follow ch) (tracks k)); D.supported_bind choices follow (tracks k);
    N.scheduled_round b k a fuel w)

let both (pub:N.public_setup) (clock:SZ.t) (reader:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (k:N.kernel Ep.local) (w:N.world Ep.local) = tracks k w /\ I.tracks pub clock reader w

let experiment (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n)
  (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid /\ pub.certificates == N.public_directory (Alias.directory bs)})
  (b:N.limits) (a:N.strategy) :
  Lemma (let k = End.kernel keys bs f clock tail () in D.supported (T.experiment b k a)
    (fun st -> both pub clock f.reader k st.world)) =
  [@@FStar.Attributes.inline_let_vc] let k = End.kernel keys bs f clock tail () in
  run b k a b.actions (N.initial b); I.experiment keys bs f clock tail () b a;
  D.supported_conj (N.real b k a) (tracks k) (I.tracks pub clock f.reader);
  D.supported_mono (N.real b k a) (fun w -> tracks k w /\ I.tracks pub clock f.reader w) (both pub clock f.reader k);
  Atlas.KeySchedule.ActivePairStartupResidual.pull #(T.state Ep.local) #(N.world Ep.local)
    (T.experiment b k a) (fun st -> st.world) (both pub clock f.reader k)

let fallback (pub:N.public_setup) (time:SZ.t) (clock:SZ.t) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (e:C.setup) (remaining:W.drive e) : W.drive e =
  fun s a -> match a with | N.Drive id _ _ ->
    (match fresh id s.base.log with | Some name -> if SZ.v clock > 0 then
        Start.command e policy p (Config.configured_connection_config name pub.trust_anchors time) s a else remaining s a
     | None -> remaining s a)
  | _ -> remaining s a

let dispatch (pub:N.public_setup) (time clock:SZ.t) (reader:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (xs:list Reg.leaf) (codec:Atlas.KeySchedule.ActiveClassicalFlight.functions) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (limit:nat) (e:C.setup) (remaining:W.drive e) : W.drive e =
  fallback pub time clock policy p e (Cmd.dispatch pub clock reader xs codec policy limit e remaining)

let server_command (pub:N.public_setup) (time clock:SZ.t) (reader:Atlas.KeySchedule.ActiveServerHelloIngress.reader)
  (xs:list Reg.leaf) (codec:Atlas.KeySchedule.ActiveClassicalFlight.functions) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (limit:nat) (e:C.setup) (remaining:W.drive e)
  (z:F.aligned e{let w = (fst (fst z)).world in tracks e.kernel w /\ I.tracks pub clock reader w})
  (id offered cap:nat{W.enabled e (F.control e z) (N.Drive id offered cap) /\
    Some? (I.replay pub clock reader id (F.control e z).base.log)}) :
  Lemma (let s = F.control e z in let a = N.Drive id offered cap in
    dispatch pub time clock reader xs codec policy p limit e remaining s a ==
    Cmd.dispatch pub clock reader xs codec policy limit e remaining s a) =
  let s = F.control e z in let w = (fst (fst z)).world in
  let Some v = I.replay pub clock reader id s.base.log in assert (I.agrees (Some v) (w.at id));
  assert (agrees e.kernel (fresh id s.base.log) (w.at id));
  match fresh id s.base.log with | None -> () | Some _ -> false_elim ()

let startup (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos)
  (keys:Prov.provisioning count) (bs:list (Alias.binding keys)) (f:End.parameters pub time n)
  (clock:SZ.t{SZ.v clock > 0}) (tail:N.kernel Ep.local) (_:unit{not TLS13.KEX.client_offers_hybrid})
  (e:C.setup{e.kernel == End.kernel keys bs f clock tail () /\ e.dh == f.x})
  (limit:nat) (remaining:W.drive e) (z:F.aligned e{tracks e.kernel (fst (fst z)).world})
  (id offered cap:nat{W.enabled e (F.control e z) (N.Drive id offered cap) /\ Some? (fresh id (F.control e z).base.log)}) :
  Tot (law:D.dist (W.branch e){let st,db = fst z in let a = N.Drive id offered cap in
    let cmd = dispatch pub time clock f.reader (Reg.leaves (Alias.directory bs)) f.hello f.policy f.p256 limit e remaining (F.control e z) a in
    (forall l. D.expect law (fun v -> l (fst (W.boundary e v))) == D.expect (T.step e.limits e.kernel st a) l) /\
    (forall r. D.expect law (fun v -> r (snd (W.boundary e v))) == D.expect (E.run cmd (C.step e) db) r) /\
    D.probability law Inr? <=. Atlas.KeySchedule.ActiveAppTurnRisk.charge e.dh (Atlas.KeySchedule.ActiveAppController.shares e (fst z)) db}) =
  let st,db = fst z in let w = st.world in let s = F.control e z in let a = N.Drive id offered cap in
  let Some name = fresh id s.base.log in assert (agrees e.kernel (Some name) (w.at id));
  let Some cell = w.at id in
  let cfg = Config.configured_connection_config name pub.trust_anchors time in let ep = Ep.initial_client cfg clock in
  assert (e.kernel.init_client name == ep);
  Q.decide e.limits e.kernel w (Q.replay e.limits w.public_log) a;
  Start.startup keys bs f clock tail () e z id offered cap cell (SZ.v clock) ep
