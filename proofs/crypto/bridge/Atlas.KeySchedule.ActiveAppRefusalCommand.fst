module Atlas.KeySchedule.ActiveAppRefusalCommand

open FStar.Real
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module Walk = Atlas.KeySchedule.ActiveAppCachedWalk
module N = Atlas.KeySchedule.ActiveHandshake
module R = Atlas.KeySchedule.ActiveServerRefreshRefusal
module Reader = Atlas.KeySchedule.ActiveServerHelloIngress
module Start = Atlas.KeySchedule.ActiveServerStartupInstance
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module RNG = Atlas.KeySchedule.RandomTrace
module U = Atlas.KeySchedule.Entropy
module Factor = Atlas.KeySchedule.EntropyFactor
module D = SSProve.Distribution
module O = SSProve.Oracle
module B = TLS13.Bytes
module SZ = FStar.SizeT

let selected (pub:N.public_setup) (clock:SZ.t) (reader:Reader.reader) (xs:list Reg.leaf) (s:F.state) (id:N.sid) =
  match I.replay pub clock reader id s.base.log with | None -> false | Some v -> R.selected_for (Reg.lookup xs) v.ep

let record (j:nat) (s:F.state) (id offered cap:nat) (ok:bool) : F.state =
  let a = N.Drive id offered cap in let pc = s.base in
  {base={pc with log=(a,N.Output B.empty N.Failure)::pc.log;monitor=J.advance_ticket j pc.monitor J.Idle;
    arrivals=Plan.forget a pc.arrivals;rng=FStar.List.Tot.append pc.rng [(128,ok)]};flights=(id,None)::s.flights}

let command (policy:RNG.failure_policy) (j:nat) (s:F.state) (id offered cap:nat) : Atlas.KeySchedule.ActiveAppScheduler.code F.state =
  O.Choose (policy s.base.rng 128) (O.Ret (record j s id offered cap false)) (O.Ret (record j s id offered cap true))

let normal (policy:RNG.failure_policy) (e:C.setup) (s:F.state) (id offered cap:nat)
  (db:TLS.Components.state{Walk.inv e s db}) :
  Lemma (Walk.normal e (command policy e.index s id offered cap) db) = ()

let score (policy:RNG.failure_policy) (e:C.setup) (s:F.state) (id offered cap:nat) (db:TLS.Components.state)
  (r:SSProve.Stopped.result (F.state & TLS.Components.state) -> Tot real) :
  Lemma (let value ok = r (SSProve.Stopped.Normal (record e.index s id offered cap ok,db)) in
    let w = D.weight_value (policy s.base.rng 128) in
    D.expect (SSProve.Stopped.run (command policy e.index s id offered cap) (C.step e) db) r ==
      w *. value false +. (1.0R -. w) *. value true) = ()

let observed_draw (n:nat) (w:D.weight) (score:bool -> Tot real) :
  Lemma (D.expect (U.attempt n w) (fun v -> score (Some? v)) ==
    D.weight_value w *. score false +. (1.0R -. D.weight_value w) *. score true) =
  D.expect_map_as (U.sample n) (fun v -> Some v) (fun v -> score (Some? v)) (fun _ -> score true);
  Factor.constant (U.sample n) (score true); U.normalized n

let fallback (pub:N.public_setup) (clock:SZ.t) (reader:Reader.reader) (xs:list Reg.leaf)
  (policy:RNG.failure_policy) (e:C.setup) (remaining:Walk.drive e) : Walk.drive e =
  fun s a -> match a with
  | N.Drive id offered cap -> if selected pub clock reader xs s id
    then command policy e.index s id offered cap else remaining s a
  | _ -> remaining s a

let dispatch (pub:N.public_setup) (clock:SZ.t) (reader:Reader.reader) (xs:list Reg.leaf)
  (codec:Atlas.KeySchedule.ActiveClassicalFlight.functions) (policy:RNG.failure_policy)
  (limit:nat) (e:C.setup) (remaining:Walk.drive e) : Walk.drive e =
  I.dispatch pub clock reader xs codec policy limit e (fallback pub clock reader xs policy e remaining)

let refusal_command (pub:N.public_setup) (clock:SZ.t) (reader:Reader.reader) (d:N.directory)
  (codec:Atlas.KeySchedule.ActiveClassicalFlight.functions) (policy:RNG.failure_policy)
  (limit:nat) (e:C.setup) (remaining:Walk.drive e) (s:F.state)
  (id offered cap:nat{Walk.enabled e s (N.Drive id offered cap) /\ selected pub clock reader (Reg.leaves d) s id}) :
  Lemma (let xs = Reg.leaves d in not (I.eligible_refresh pub clock reader xs s id) /\
    dispatch pub clock reader xs codec policy limit e remaining s (N.Drive id offered cap) ==
      command policy e.index s id offered cap) =
  let Some v = I.replay pub clock reader id s.base.log in
  let ep = v.ep in let Some cfg = ep.conn.cs_model.model_config.config_server in
  Reg.registered d cfg.server_credential_identity;
  assert (R.selected d ep); R.not_ready d ep.conn; I.exact_gate d ep;
  assert (not (Start.select ep) /\ not (Start.awaits_hello ep) /\ not (Reader.selected ep));
  assert (I.drive reader ep (B.take (min offered (B.length v.pending)) v.pending) cap == None);
  assert (I.prefix_tick pub clock reader e.index s id offered cap == None)
