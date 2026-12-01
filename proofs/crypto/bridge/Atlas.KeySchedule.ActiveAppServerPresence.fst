module Atlas.KeySchedule.ActiveAppServerPresence

// Presence of server flight slots. Whenever the public-log writer replay
// (`ActiveAppWriterReplay`) or tail replay (`ActiveAppServerTailReplay`) of a
// session is live, Core's flight cache holds the session's slot at the
// matching progress. `hold` is decidable on the Core control state; this
// module has its pure-log part: the per-session predicate, its frame for
// entries of other sessions, and the role exclusivity used for client turns.

module R = Atlas.KeySchedule.ActiveAppWriterReplay
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module RD = Atlas.KeySchedule.ActiveAppReplayDomain
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module Registry = Atlas.KeySchedule.ActiveRefreshInterpreter
module Reader = Atlas.KeySchedule.ActiveServerHelloIngress
module N = Atlas.KeySchedule.ActiveHandshake
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1"

let staged (v:R.image) (slot:F.entry) : bool =
  match v.R.stage,slot.F.progress with
  | R.WriteInstall,F.Hellos | R.ReadInstall,F.Hellos | R.Extensions,F.Hellos
  | R.Certificate,F.Extensions _ | R.Sign,F.Certificate _ | R.Verify,F.Signature _ _
  | R.Finished,F.Signed _ -> true
  | _,_ -> false

let fits (w:option R.image) (t:option Tl.image) (slot:option F.entry) : bool =
  match w,slot with
  | Some v,Some e -> staged v e
  | Some _,None -> false
  | None,_ -> (match t,slot with | None,_ -> true | Some _,Some e -> F.Finished? e.F.progress | Some _,None -> false)

let images (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (id:N.sid) (h:N.history) =
  snd (R.replay pub clock rd xs id h),Tl.replay pub clock rd xs id h

let at (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s:F.state) (id:N.sid) : bool =
  let w,t = images pub clock rd xs id s.F.base.C.log in fits w t (F.lookup id s.F.flights)

// The role of the session's latest allocation, if not disconnected since.
let rec started (id:N.sid) (h:N.history) : Tot (option N.role) (decreases h) =
  match h with | [] -> None | (a,r)::prior ->
    match a,r with
    | N.Start role _,N.Started i -> if i = id then Some role else started id prior
    | N.Disconnect i,N.Ok -> if i = id then None else started id prior
    | _ -> started id prior

let rec served (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (id:N.sid) (h:N.history) :
  Lemma (ensures (let pre,w = R.replay pub clock rd xs id h in
      (Some? pre \/ Some? w \/ Some? (Tl.replay pub clock rd xs id h)) ==> started id h == Some N.Server))
    (decreases h) =
  R.ingress_exact pub clock rd xs id h;
  match h with | [] -> () | (a,r)::prior -> served pub clock rd xs id prior;
    R.ingress_exact pub clock rd xs id prior;
    match a,r with
    | N.Start role name,N.Started i -> (match role,I.certificate pub.N.certificates name with
      | N.Server,Some _ | N.Server,None | N.Client,Some _ | N.Client,None -> ())
    | _,_ -> ()

let rec fresh_client (id:N.sid) (h:N.history) :
  Lemma (ensures Some? (Client.fresh id h) ==> started id h == Some N.Client) (decreases h) =
  match h with | [] -> () | _::prior -> fresh_client id prior

let rec cut_client (id:N.sid) (h:N.history) :
  Lemma (ensures Some? (Reg.cut_at id h) ==> started id h == Some N.Client) (decreases h) =
  match h with | [] -> () | (a,r)::prior -> cut_client id prior; fresh_client id prior

let client_quiet (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (id:N.sid) (h:N.history) :
  Lemma (requires Some? (Client.fresh id h) \/ Some? (Reg.cut_at id h))
    (ensures (let pre,w = R.replay pub clock rd xs id h in None? pre /\ None? w /\ None? (Tl.replay pub clock rd xs id h))) =
  served pub clock rd xs id h; fresh_client id h; cut_client id h

let rec outside (id:N.sid) (h:N.history) :
  Lemma (requires id >= RD.limit h) (ensures started id h == None) (decreases h) =
  match h with | [] -> () | (a,r)::prior ->
    (match a,r with | N.Start _ _,N.Started _ | _,_ -> assert (id >= RD.limit prior));
    outside id prior

// The session an entry concerns.
let subject (a:N.action) (r:N.reply) : option N.sid =
  match a,r with
  | N.Start _ _,N.Started i | N.Disconnect i,N.Ok | N.Drive i _ _,N.Output _ _ | N.Feed i _,N.Ok -> Some i
  | _ -> None

let other (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (id:N.sid) (h:N.history)
  (a:N.action) (r:N.reply) :
  Lemma (requires subject a r <> Some id)
    (ensures images pub clock rd xs id ((a,r)::h) == images pub clock rd xs id h) = ()

// A drive of the session that does not keep it running ends both replays.
let stopped (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (id:N.sid) (h:N.history)
  (offered cap:nat) (out:TLS13.Bytes.bytes) (status:N.status) :
  Lemma (requires status <> N.Running)
    (ensures images pub clock rd xs id ((N.Drive id offered cap,N.Output out status)::h) == (None,None)) = ()

// A drive of a session with no live replay leaves none.
let idle_drive (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (id:N.sid) (h:N.history)
  (offered cap:nat) (out:TLS13.Bytes.bytes) (status:N.status) :
  Lemma (requires (let pre,w = R.replay pub clock rd xs id h in None? pre /\ None? w /\ None? (Tl.replay pub clock rd xs id h)))
    (ensures images pub clock rd xs id ((N.Drive id offered cap,N.Output out status)::h) == (None,None)) = ()

let hold (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s:F.state) : bool =
  RD.all (RD.limit s.F.base.C.log) (at pub clock rd xs s)

let hold_at (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s:F.state) :
  Lemma (hold pub clock rd xs s <==> (forall (id:N.sid). at pub clock rd xs s id)) =
  let h = s.F.base.C.log in
  let beyond (id:N.sid) : Lemma (id >= RD.limit h ==> at pub clock rd xs s id) =
    if id >= RD.limit h then (outside id h; served pub clock rd xs id h) in
  FStar.Classical.forall_intro beyond

// `hold` from its pointwise form.
let hold_intro (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s:F.state)
  (each:(id:N.sid -> Lemma (at pub clock rd xs s id))) : Lemma (hold pub clock rd xs s) =
  FStar.Classical.forall_intro each; hold_at pub clock rd xs s

let hold_elim (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s:F.state) (id:N.sid) :
  Lemma (requires hold pub clock rd xs s) (ensures at pub clock rd xs s id) = hold_at pub clock rd xs s

// The frame step: an entry for session `id` with a new slot `value` for it
// keeps `hold` if it keeps the point at `id`.
let push (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s t:F.state)
  (id:N.sid) (a:N.action) (r:N.reply) :
  Lemma (requires hold pub clock rd xs s /\ subject a r == Some id /\ t.F.base.C.log == (a,r)::s.F.base.C.log /\
      (forall j. j <> id ==> F.lookup j t.F.flights == F.lookup j s.F.flights) /\ at pub clock rd xs t id)
    (ensures hold pub clock rd xs t) =
  let each (j:N.sid) : Lemma (at pub clock rd xs t j) =
    if j <> id then (hold_elim pub clock rd xs s j; other pub clock rd xs j s.F.base.C.log a r) in
  hold_intro pub clock rd xs t each

let initial (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s:F.state) :
  Lemma (requires s.F.base.C.log == []) (ensures hold pub clock rd xs s) = ()

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Start = Atlas.KeySchedule.ActiveServerStartupInstance
module AS = Atlas.KeySchedule.ActiveServerApartStable
module Tag = Atlas.KeySchedule.ActiveAppApartTag
module CS = TLS13.Spec.StateMachine

// A session at its flight gate takes no ingress transition.
let gate_drive (xs:list Registry.leaf) (rd:Reader.reader) (ep:E.local) (input:TLS13.Bytes.bytes) (cap:nat) :
  Lemma (requires I.gate xs ep) (ensures None? (I.drive rd ep input cap)) =
  let cfg = ep.E.conn.CS.cs_model.CS.model_config in
  assert (ep.E.conn.CS.cs_model.CS.model_control == CS.ControlHandshaking CS.HsClientHelloReceived);
  assert (ep.E.conn <> CS.initial cfg)

// Ingress and the flight replays are exclusive.
let rec exclusive (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (id:N.sid) (h:N.history) :
  Lemma (ensures (let pre,w = R.replay pub clock rd xs id h in
      Some? pre ==> None? w /\ None? (Tl.replay pub clock rd xs id h))) (decreases h) =
  match h with | [] -> () | (a,r)::prior -> exclusive pub clock rd xs id prior;
    let pre,old = R.replay pub clock rd xs id prior in
    match a,r with
    | N.Drive i offered cap,N.Output wire status -> if i = id then (match pre with
      | Some v -> let input = TLS13.Bytes.take (min offered (TLS13.Bytes.length v.I.pending)) v.I.pending in
        if I.gate xs v.I.ep then gate_drive xs rd v.I.ep input cap
      | None -> ())
    | _,_ -> ()

// An apart endpoint begins no X25519 flight.
let apart_flight (xs:list Registry.leaf) (v:I.image) :
  Lemma (requires AS.apart v.I.ep.E.conn) (ensures None? (R.begin_flight xs v)) = ()

// An apart endpoint takes no ingress transition.
let apart_drive (rd:Reader.reader) (ep:E.local) (input:TLS13.Bytes.bytes) (cap:nat) :
  Lemma (requires AS.apart ep.E.conn) (ensures None? (I.drive rd ep input cap)) =
  let cfg = ep.E.conn.CS.cs_model.CS.model_config in
  assert (ep.E.conn <> CS.initial cfg)

// A tagged session has no ingress or flight replay.
let rec tagged_quiet (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (id:N.sid) (h:N.history) :
  Lemma (requires Tag.tag pub clock rd h id)
    (ensures (let pre,w = R.replay pub clock rd xs id h in None? pre /\ None? w /\ None? (Tl.replay pub clock rd xs id h)))
    (decreases h) =
  let (a,r)::prior = h in
  R.ingress_exact pub clock rd xs id prior; exclusive pub clock rd xs id prior;
  let pre,old = R.replay pub clock rd xs id prior in
  if Tag.tag pub clock rd prior id then tagged_quiet pub clock rd xs id prior;
  match a,r with
  | N.Drive i offered cap,N.Output _ N.Running -> if i = id then (match pre with
    | Some v -> if AS.apart v.I.ep.E.conn then (apart_flight xs v;
        apart_drive rd v.I.ep (TLS13.Bytes.take (min offered (TLS13.Bytes.length v.I.pending)) v.I.pending) cap)
    | None -> ())
  | _,_ -> ()

// A drive of an apart or tagged session that clears its slot keeps `hold`.
let grab (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s t:F.state)
  (id offered cap:nat) (out:TLS13.Bytes.bytes) (status:N.status) :
  Lemma (requires hold pub clock rd xs s /\ (Tag.marked (I.replay pub clock rd id s.F.base.C.log) \/ Tag.tag pub clock rd s.F.base.C.log id) /\
      t.F.base.C.log == (N.Drive id offered cap,N.Output out status)::s.F.base.C.log /\ F.lookup id t.F.flights == None /\
      (forall j. j <> id ==> F.lookup j t.F.flights == F.lookup j s.F.flights))
    (ensures hold pub clock rd xs t) =
  let h = s.F.base.C.log in
  R.ingress_exact pub clock rd xs id h; exclusive pub clock rd xs id h;
  (if Tag.tag pub clock rd h id then tagged_quiet pub clock rd xs id h
   else match I.replay pub clock rd id h with | Some v -> apart_flight xs v | None -> ());
  push pub clock rd xs s t id (N.Drive id offered cap) (N.Output out status)
