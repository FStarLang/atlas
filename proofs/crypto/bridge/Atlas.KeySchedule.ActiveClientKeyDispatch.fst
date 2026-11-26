module Atlas.KeySchedule.ActiveClientKeyDispatch

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveClientClock
module P = Atlas.KeySchedule.ClientInstallationPrefix
module S = Atlas.KeySchedule.ActivePairClientSetup
module Exact = Atlas.KeySchedule.ActivePairSetupInstall
module Keys = Atlas.KeySchedule.ActivePairClientKeys
module DH = Atlas.KeySchedule.ActiveClientDHStep
module X = Atlas.KeySchedule.X25519
module Probe = Atlas.KeySchedule.ActiveClientProbe
module I = Atlas.KeySchedule.ActiveClientInstallStep
module Client = TLS13.Impl.Client
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module RT = TLS13.Crypto.RandomTrace
module B = TLS13.Bytes
module SZ = FStar.SizeT

type op = | Derive | Install : CS.traffic_direction -> op | Drain | ProbeRead

// Selection reads the native clock and key slots, never the reduction's cursor.
let select (ep:E.local) : GTot (option op) =
  if ep.conn.cs_model.model_control <> CS.ControlHandshaking CS.HsServerHelloReceived then None else
  match ep.pc with
  | E.Client (K.Drain _) -> Some Drain
  | E.Client (K.Tick _) ->
    let ks = ep.conn.cs_model.model_handshake.hs_keys in
    if None? ks.ks_handshake_secret then Some Derive
    else if None? ks.ks_client_handshake_traffic then Some (Install CS.TrafficWrite)
    else if None? ks.ks_server_handshake_traffic then Some (Install CS.TrafficRead)
    else Some ProbeRead
  | _ -> None

let enabled (ep:E.local) (network:B.bytes) (op:op) =
  E.synchronized ep /\ Reach.connection_state_consistent ep.conn /\
  (match ep.pc,op with
   | E.Client (K.Tick _),Derive -> DH.enabled ep.conn
   | E.Client (K.Tick _),Install d -> Client.local_action_enabled ep.conn (B.length network) 0 (I.kind CS.TrafficHandshake d)
   | E.Client (K.Tick ticks),ProbeRead -> SZ.fits ticks /\ Probe.idle ep.conn (B.length network)
   | E.Client (K.Drain _),Drain -> True
   | _ -> False)

let drive (f:X.functions{X.realizes f}) (ep:E.local) (network:B.bytes) (op:op{enabled ep network op})
  (h:RT.trace) (av cap:nat) : GTot (N.quantum E.local N.Client av cap) =
  match ep.pc,op with
  | E.Client (K.Tick _),Derive -> E.client_dh f ep h network av cap
  | E.Client (K.Tick _),Install d -> E.client_install ep CS.TrafficHandshake d h network av cap
  | E.Client (K.Tick _),ProbeRead -> E.client_probe ep h (B.length network) av cap
  | E.Client (K.Drain _),Drain -> E.client_drain ep h av cap
  | _ -> false_elim ()

let derive (f:X.functions{X.realizes f}) (ticks:pos)
  (ep:E.local{ep.pc == E.Client (K.Tick ticks) /\ E.synchronized ep /\ Reach.connection_state_consistent ep.conn /\ DH.enabled ep.conn})
  (net:B.bytes) (h:RT.trace) (av cap:nat) :
  Lemma (select ep == Some Derive /\ enabled ep net Derive /\ drive f ep net Derive h av cap == E.client_dh f ep h net av cap) = ()

let installed (f:X.functions{X.realizes f}) (cfg:CS.connection_config) (raw:B.bytes)
  (origin:CS.connection_state{P.pending origin /\ Exact.projection cfg raw origin}) (phase:S.phase) (ticks:pos)
  (ep:E.local{Exact.aligned origin phase ticks ep.physical ep.ahead ep}) (net:B.bytes) (h:RT.trace) (av cap:nat) :
  Lemma (match select ep with | None -> False | Some which -> enabled ep net which /\
    drive f ep net which h av cap == Exact.run cfg raw origin phase ticks ep.physical ep.ahead ep h net av cap) =
  match phase with
  | S.Derive -> false_elim ()
  | S.DrainKeys n -> P.phase_control origin n
  | S.Probe -> P.phase_control origin 2; P.completed_keys origin; P.state_frame origin 2;
    S.probe origin ticks ep h (B.length net) av cap
  | S.Install n -> P.phase_control origin n; P.state_frame origin n;
    Keys.install origin n ticks ep h net av cap;
    reveal_opaque (`%P.state) P.state;
    if n = 0 then () else ()

module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module J = Atlas.KeySchedule.ActivePairJournalCut

let resume (f:X.functions{X.realizes f}) (cfg:CS.connection_config) (raw:B.bytes)
  (origin:CS.connection_state{P.pending origin /\ Exact.projection cfg raw origin}) (phase:S.phase) (ticks:pos)
  (b:N.limits) (k:N.kernel E.local) (adv:N.strategy) (st:T.state E.local{st.world.work_left > 0}) (client:N.sid)
  (cell:N.cell E.local{st.world.at client == Some cell /\ cell.live /\ cell.side == N.Client /\
    Exact.aligned origin phase ticks cell.local.physical cell.local.ahead cell.local})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat)
  (net:B.bytes) (h:RT.trace) :
  Lemma (requires (let ep = cell.local in let n = min offered (B.length cell.pending) in
    let work = min b.per_drive st.world.work_left in
    forall (op:op). select ep == Some op /\ enabled ep net op ==>
      k.drive N.Client ep st.world.rng (B.take n cell.pending) cap work == D.Return (drive f ep net op h n cap)))
    (ensures (let ep = cell.local in let n = min offered (B.length cell.pending) in let work = min b.per_drive st.world.work_left in
      let q = Exact.run cfg raw origin phase ticks ep.physical ep.ahead ep h net n cap in
      let post = T.driven k st client cell n cap work (N.Drive client offered cap) q in
      T.step b k st (N.Drive client offered cap) == D.Return post /\
      J.resume b k adv (J.DriveAt st client offered cap remaining) == T.run b k adv remaining post)) =
  let ep = cell.local in let n = min offered (B.length cell.pending) in
  let work = min b.per_drive st.world.work_left in
  installed f cfg raw origin phase ticks ep net h n cap;
  let Some op = select ep in
  assert (k.drive N.Client ep st.world.rng (B.take n cell.pending) cap work == D.Return (drive f ep net op h n cap));
  T.driven_step b k st client offered cap cell;
  let q = Exact.run cfg raw origin phase ticks ep.physical ep.ahead ep h net n cap in
  let act = N.Drive client offered cap in let post = T.driven k st client cell n cap work act q in
  assert (T.step b k st act == D.Return post);
  let cut = J.DriveAt st client offered cap remaining in
  assert (J.resume b k adv (J.DriveAt st client offered cap remaining) ==
    D.bind (T.step b k st (N.Drive client offered cap)) (T.run b k adv remaining));
  assert (J.resume b k adv cut == T.run b k adv remaining post)
