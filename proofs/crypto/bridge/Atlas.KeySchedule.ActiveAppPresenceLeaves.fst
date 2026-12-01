module Atlas.KeySchedule.ActiveAppPresenceLeaves

// Every Core leaf of the scheduler keeps the slot-presence invariant
// `ActiveAppServerPresence.hold`. Most leaves end in `Ret` after any Core
// replies; for those `rets` states the post-condition of every reachable
// return value, independently of the Core handler.

module SP = Atlas.KeySchedule.ActiveAppServerPresence
module R = Atlas.KeySchedule.ActiveAppWriterReplay
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module Q = Atlas.KeySchedule.ActiveAppQuiet
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module Reg = Atlas.KeySchedule.ActiveAppClientRegistration
module Turn = Atlas.KeySchedule.ActiveAppClientOfferTurn
module Registry = Atlas.KeySchedule.ActiveRefreshInterpreter
module Reader = Atlas.KeySchedule.ActiveServerHelloIngress
module N = Atlas.KeySchedule.ActiveHandshake
module O = SSProve.Oracle
module D = SSProve.Distribution
module E = SSProve.Stopped
module H = SSProve.Hoare
module Core = TLS.Core
module DB = TLS.Components
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1"

type code (a:Type0) = O.code Core.request Core.response a

// Every value the code can return satisfies `ok`, whatever Core replies.
let rec rets (#a:Type0) (ok:a -> prop) (c:code a) : Tot prop (decreases c) =
  match c with
  | O.Ret v -> ok v
  | O.Fail -> True
  | O.Flip l r | O.Choose _ l r -> rets ok l /\ rets ok r
  | O.Call _ k -> forall v. rets ok (k v)

let rets_call (#a:Type0) (ok:a -> prop) (q:Core.request) (k:Core.response q -> code a) (v:Core.response q) :
  Lemma (requires rets ok (O.Call q k)) (ensures rets ok (k v)) =
  assert (rets ok (O.Call q k) == (forall (u:Core.response q). rets ok (k u))) by (FStar.Tactics.trefl ());
  eliminate forall (u:Core.response q). rets ok (k u) with v

let rets_intro (#a:Type0) (ok:a -> prop) (q:Core.request) (k:Core.response q -> code a)
  (each:(v:Core.response q -> Lemma (rets ok (k v)))) : Lemma (rets ok (O.Call q k)) =
  assert (rets ok (O.Call q k) == (forall (u:Core.response q). rets ok (k u))) by (FStar.Tactics.trefl ());
  FStar.Classical.forall_intro each

let rets_ret (#a:Type0) (ok:a -> prop) (x:a) : Lemma (requires ok x) (ensures rets ok (O.Ret #Core.request #Core.response x)) = ()

let rets_choose (#a:Type0) (ok:a -> prop) (w:D.weight) (l r:code a) :
  Lemma (requires rets ok l /\ rets ok r) (ensures rets ok (O.Choose w l r)) = ()

let rec rets_wp (#a #s:Type0) (ok:a -> prop) (c:code a) (step:E.handler Core.request Core.response s) (st:s) :
  Lemma (requires rets ok c) (ensures H.wp c step (fun v _ -> ok v) st) (decreases c) =
  match c with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> rets_wp ok l step st; rets_wp ok r step st
  | O.Call q k ->
    let each (v:Core.response q) (next:s) : Lemma (H.wp (k v) step (fun v _ -> ok v) next) =
      rets_call ok q k v; rets_wp ok (k v) step next in
    let per (x:E.result (Core.response q & s)) :
      Lemma (H.outcome (fun value next -> H.wp (k value) step (fun v _ -> ok v) next) x) =
      match x with | E.Win -> () | E.Normal (value,next) -> each value next in
    FStar.Classical.forall_intro per;
    H.wp_call q k step (fun v _ -> ok v) st;
    D.supported_all (step q st) (H.outcome (fun value next -> H.wp (k value) step (fun v _ -> ok v) next))

let rets_run (#a #s:Type0) (ok:a -> prop) (c:code a) (step:E.handler Core.request Core.response s) (st:s) :
  Lemma (requires rets ok c) (ensures D.supported (E.run c step st) (H.outcome (fun v _ -> ok v))) =
  rets_wp ok c step st; H.sound c step (fun v _ -> ok v) st

let rec rets_all (#a:Type0) (ok:a -> prop) (c:code a) :
  Lemma (requires forall v. ok v) (ensures rets ok c) (decreases c) =
  match c with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> rets_all ok l; rets_all ok r
  | O.Call q k -> let each (v:Core.response q) : Lemma (rets ok (k v)) = rets_all ok (k v) in rets_intro ok q k each

let bind_k (#a #b:Type0) (q:Core.request) (f:Core.response q -> code a) (k:a -> code b) (y:Core.response q) : code b =
  O.bind (f y) k

let rec rets_bind (#a #b:Type0) (ok:b -> prop) (p:code a) (k:a -> code b) :
  Lemma (requires rets (fun v -> rets ok (k v)) p) (ensures rets ok (O.bind p k)) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> rets_bind ok l k; rets_bind ok r k
  | O.Call q f ->
    let g = bind_k q f k in
    assert (O.bind (O.Call q f) k == O.Call q (bind_k q f k)) by (FStar.Tactics.trefl ());
    let each (v:Core.response q) : Lemma (rets ok (g v)) =
      rets_call (fun v -> rets ok (k v)) q f v; rets_bind ok (f v) k in
    rets_intro ok q g each

let rec rets_sample (#a:Type0) (ok:a -> prop) (d:D.dist a) :
  Lemma (requires D.supported d ok) (ensures rets ok (O.sample #Core.request #Core.response d)) (decreases d) =
  match d with
  | D.Return _ | D.Abort -> ()
  | D.Choice l r | D.Weighted _ l r -> rets_sample ok l; rets_sample ok r

let rec rets_mono (#a:Type0) (ok ok':a -> prop) (c:code a) :
  Lemma (requires rets ok c /\ (forall v. ok v ==> ok' v)) (ensures rets ok' c) (decreases c) =
  match c with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> rets_mono ok ok' l; rets_mono ok ok' r
  | O.Call q k -> let each (v:Core.response q) : Lemma (rets ok' (k v)) =
      rets_call ok q k v; rets_mono ok ok' (k v) in
    rets_intro ok' q k each

let holds (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s:F.state) : prop =
  SP.hold pub clock rd xs s == true

let same_others (s t:F.state) (id:N.sid) =
  forall j. j <> id ==> F.lookup j t.F.flights == F.lookup j s.F.flights

// An entry that concerns no session, with an unchanged cache.
let framed (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s t:F.state)
  (a:N.action) (r:N.reply) :
  Lemma (requires SP.hold pub clock rd xs s /\ SP.subject a r == None /\ t.F.base.C.log == (a,r)::s.F.base.C.log /\
      (forall j. F.lookup j t.F.flights == F.lookup j s.F.flights))
    (ensures SP.hold pub clock rd xs t) =
  let each (j:N.sid) : Lemma (SP.at pub clock rd xs t j) =
    SP.hold_elim pub clock rd xs s j; SP.other pub clock rd xs j s.F.base.C.log a r in
  SP.hold_intro pub clock rd xs t each

// A drive of session id that leaves neither replay live.
let drained (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s t:F.state)
  (id offered cap:nat) (out:TLS13.Bytes.bytes) (status:N.status) :
  Lemma (requires SP.hold pub clock rd xs s /\
      t.F.base.C.log == (N.Drive id offered cap,N.Output out status)::s.F.base.C.log /\ same_others s t id /\
      SP.images pub clock rd xs id t.F.base.C.log == (None,None))
    (ensures SP.hold pub clock rd xs t) =
  SP.push pub clock rd xs s t id (N.Drive id offered cap) (N.Output out status)

// The same for a drive that is not running, or of a session with no live replay.
let quiet_drive (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s t:F.state)
  (id offered cap:nat) (out:TLS13.Bytes.bytes) (status:N.status) :
  Lemma (requires SP.hold pub clock rd xs s /\
      t.F.base.C.log == (N.Drive id offered cap,N.Output out status)::s.F.base.C.log /\ same_others s t id /\
      (status <> N.Running \/ (let pre,w = R.replay pub clock rd xs id s.F.base.C.log in
        None? pre /\ None? w /\ None? (Tl.replay pub clock rd xs id s.F.base.C.log))))
    (ensures SP.hold pub clock rd xs t) =
  let h = s.F.base.C.log in
  (if status <> N.Running then SP.stopped pub clock rd xs id h offered cap out status
   else SP.idle_drive pub clock rd xs id h offered cap out status);
  drained pub clock rd xs s t id offered cap out status

// A client turn of a registered session.
let client_turn (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s:F.state)
  (k:SZ.t{SZ.v k > 0}) (j id offered cap:nat) (r:N.reply) (ev:Atlas.KeySchedule.ActiveAppNominationJoint.event) :
  Lemma (requires SP.hold pub clock rd xs s /\ Some? (Reg.registration k id s.F.base))
    (ensures SP.hold pub clock rd xs (Turn.observed_event j s id offered cap r ev)) =
  let t = Turn.observed_event j s id offered cap r ev in
  let h = s.F.base.C.log in
  match r with
  | N.Output out status -> SP.client_quiet pub clock rd xs id h; quiet_drive pub clock rd xs s t id offered cap out status
  | _ -> framed pub clock rd xs s t (N.Drive id offered cap) r

// An entry for session i, or for none, that keeps the point at i.
let entry (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s t:F.state)
  (i:N.sid) (a:N.action) (r:N.reply) :
  Lemma (requires SP.hold pub clock rd xs s /\ t.F.base.C.log == (a,r)::s.F.base.C.log /\ same_others s t i /\
      (SP.subject a r == None \/ SP.subject a r == Some i) /\ SP.at pub clock rd xs t i)
    (ensures SP.hold pub clock rd xs t) =
  let each (j:N.sid) : Lemma (SP.at pub clock rd xs t j) =
    if j <> i then (SP.hold_elim pub clock rd xs s j; SP.other pub clock rd xs j s.F.base.C.log a r) in
  SP.hold_intro pub clock rd xs t each

// A session with a live flight replay is alive.
let rec alive_images (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (b:N.limits)
  (id:N.sid) (h:N.history) :
  Lemma (ensures (Some? (snd (R.replay pub clock rd xs id h)) \/ Some? (Tl.replay pub clock rd xs id h)) ==>
      (Q.replay b h).Q.alive id) (decreases h) =
  match h with | [] -> () | (a,r)::prior -> alive_images pub clock rd xs b id prior

module Sch = Atlas.KeySchedule.ActiveAppScheduler

private let relog (pc:C.control) (hm:N.history & Atlas.KeySchedule.ActiveAppNominationJoint.monitor) : C.control =
  {pc with C.log=fst hm;C.monitor=snd hm}

private let quieted (pc:F.state) (a:N.action) (base:C.control) : F.state = {F.base=base;F.flights=F.quiet_slots pc.F.flights a}

private let admin_cmd (e:C.setup) (pc:F.state) (a:N.action) =
  C.admin e.C.decode e.C.pub.N.certificates (Q.disclose e.C.kernel.N.credentials) e.C.index e.C.limits pc.F.base a

private let admin_split (e:C.setup) (pc:F.state) (a:N.action) :
  Lemma (F.administrative e pc a == O.bind (admin_cmd e pc a) (fun base -> O.Ret (quieted pc a base))) =
  assert (F.administrative e pc a == O.bind (admin_cmd e pc a) (fun base -> O.Ret (quieted pc a base))) by
    (FStar.Tactics.norm [delta_only [`%F.administrative;`%admin_cmd;`%quieted];iota;zeta]; FStar.Tactics.trefl ())

private let admin_eq (e:C.setup) (pc:C.control) (a:N.action) :
  Lemma (C.admin e.C.decode e.C.pub.N.certificates (Q.disclose e.C.kernel.N.credentials) e.C.index e.C.limits pc a ==
    O.bind (Q.administrative e.C.decode e.C.pub.N.certificates (Q.disclose e.C.kernel.N.credentials) e.C.index e.C.limits
      pc.C.log pc.C.monitor a) (fun hm -> O.Ret (relog pc hm))) =
  assert (C.admin e.C.decode e.C.pub.N.certificates (Q.disclose e.C.kernel.N.credentials) e.C.index e.C.limits pc a ==
    O.bind (Q.administrative e.C.decode e.C.pub.N.certificates (Q.disclose e.C.kernel.N.credentials) e.C.index e.C.limits
      pc.C.log pc.C.monitor a) (fun hm -> O.Ret (relog pc hm))) by
    (FStar.Tactics.norm [delta_only [`%C.admin;`%relog];iota;zeta]; FStar.Tactics.trefl ())

// The administrative entry the quiet turn appends.
private let admin_entry (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (b:N.limits)
  (s:F.state) (a:N.action) (live:N.sid -> bool) (r:N.reply) (t:F.state) :
  Lemma (requires SP.hold pub clock rd xs s /\ t.F.base.C.log == (a,r)::s.F.base.C.log /\
      t.F.flights == F.quiet_slots s.F.flights a /\ live == (Q.replay b s.F.base.C.log).Q.alive /\
      (match a with
       | N.Start _ _ -> N.Started? r \/ r == N.Refused
       | N.Feed _ _ -> r == N.Ok \/ r == N.Refused
       | N.Disconnect i -> r == (if live i then N.Ok else N.Refused)
       | N.Drive _ _ _ -> r == N.Refused
       | N.CorruptSigningKey _ -> N.Refused? r \/ N.Disclosed? r))
    (ensures SP.hold pub clock rd xs t) =
  let h = s.F.base.C.log in
  match a,r with
  | N.Start _ _,N.Started i -> entry pub clock rd xs s t i a r
  | N.Feed i _,N.Ok -> SP.hold_elim pub clock rd xs s i; entry pub clock rd xs s t i a r
  | N.Disconnect i,N.Ok -> entry pub clock rd xs s t i a r
  | N.Disconnect i,N.Refused -> alive_images pub clock rd xs b i h; SP.hold_elim pub clock rd xs s i;
    entry pub clock rd xs s t i a r
  | _,_ -> framed pub clock rd xs s t a r

let administrative (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (e:C.setup)
  (s:F.state) (a:N.action) :
  Lemma (requires SP.hold pub clock rd xs s) (ensures rets (holds pub clock rd xs) (F.administrative e s a)) =
  let pc = s.F.base in
  let q = Q.administrative e.C.decode e.C.pub.N.certificates (Q.disclose e.C.kernel.N.credentials) e.C.index e.C.limits
    pc.C.log pc.C.monitor a in
  let tc = Q.replay e.C.limits pc.C.log in
  let pt = Q.route e.C.decode e.C.pub.N.certificates in
  let r = Q.reply e.C.limits tc.Q.next tc.Q.ingress tc.Q.alive (fun name -> Some? (pt name)) (Q.disclose e.C.kernel.N.credentials) a in
  let hm = Q.update e.C.index pc.C.log pc.C.monitor a r (match a with | N.CorruptSigningKey name -> pt name | _ -> None) in
  assert (q == O.Ret hm);
  let t = quieted s a (relog pc hm) in
  admin_entry pub clock rd xs e.C.limits s a tc.Q.alive r t;
  admin_eq e pc a; admin_split e s a;
  rets_bind (fun v -> rets (holds pub clock rd xs) (O.Ret (quieted s a v))) q (fun hm -> O.Ret (relog pc hm));
  rets_bind (holds pub clock rd xs) (admin_cmd e s a) (fun base -> O.Ret (quieted s a base))

module Ref = Atlas.KeySchedule.ActiveAppRefusalCommand

// The refusal command records a failed drive and clears the slot.
let refusal (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (j:nat) (s:F.state) (id offered cap:nat) :
  Lemma (requires SP.hold pub clock rd xs s)
    (ensures rets (holds pub clock rd xs) (Ref.command policy j s id offered cap)) =
  quiet_drive pub clock rd xs s (Ref.record j s id offered cap false) id offered cap TLS13.Bytes.empty N.Failure;
  quiet_drive pub clock rd xs s (Ref.record j s id offered cap true) id offered cap TLS13.Bytes.empty N.Failure;
  let ok = holds pub clock rd xs in
  rets_ret ok (Ref.record j s id offered cap false); rets_ret ok (Ref.record j s id offered cap true);
  rets_choose ok (policy s.F.base.C.rng 128) (O.Ret (Ref.record j s id offered cap false)) (O.Ret (Ref.record j s id offered cap true))

// A drive of a session whose writer replay is live before server Finished:
// a running reply advances the writer, and the new slot must match it.
let stepped (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s t:F.state)
  (id offered cap:nat) (bytes:TLS13.Bytes.bytes) (status:N.status) (v:R.image) :
  Lemma (requires SP.hold pub clock rd xs s /\ snd (R.replay pub clock rd xs id s.F.base.C.log) == Some v /\
      not (R.Finished? v.R.stage) /\
      t.F.base.C.log == (N.Drive id offered cap,N.Output bytes status)::s.F.base.C.log /\ same_others s t id /\
      (status == N.Running ==> (match R.advance v bytes with
        | Some v' -> (match F.lookup id t.F.flights with Some e -> SP.staged v' e == true | None -> False)
        | None -> True)))
    (ensures SP.hold pub clock rd xs t) =
  let h = s.F.base.C.log in
  SP.exclusive pub clock rd xs id h;
  if status <> N.Running then quiet_drive pub clock rd xs s t id offered cap bytes status
  else SP.push pub clock rd xs s t id (N.Drive id offered cap) (N.Output bytes status)

module Write = Atlas.KeySchedule.ActiveAppProtectedWrite
module Sign = Atlas.KeySchedule.ActiveAppWriterSign
module Call = Atlas.KeySchedule.ActiveSigningCall

let install (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (n:nat)
  (j:nat) (s:F.state) (id offered cap:nat) :
  Lemma (requires SP.hold pub clock rd xs s /\ Some? (R.install_at pub clock rd xs n s id))
    (ensures (let Some img = R.install_at pub clock rd xs n s id in
      SP.hold pub clock rd xs (R.observe j s id offered cap img.R.ticks))) =
  let Some img = R.install_at pub clock rd xs n s id in
  let t = R.observe j s id offered cap img.R.ticks in
  stepped pub clock rd xs s t id offered cap TLS13.Bytes.empty (if img.R.ticks = 1 then N.Failure else N.Running) img

let written (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (limit:nat)
  (f:Atlas.KeySchedule.ActiveServerFlightLaw.tools n) (expand:Write.expansions) (j:nat) (s:F.state) (id offered cap:nat) :
  Lemma (requires SP.hold pub clock rd xs s)
    (ensures (match R.locate pub clock rd xs limit s id with | None -> True | Some x ->
      match Write.issue f x.Write.alg (expand x.Write.alg) x.Write.ticks x.Write.msg j s id offered cap with
      | None -> True | Some t -> SP.hold pub clock rd xs t)) =
  match R.locate pub clock rd xs limit s id with | None -> () | Some x ->
  match Write.issue f x.Write.alg (expand x.Write.alg) x.Write.ticks x.Write.msg j s id offered cap with
  | None -> () | Some t ->
    let Some v = snd (R.replay pub clock rd xs id s.F.base.C.log) in
    let Some slot = F.lookup id s.F.flights in
    let bytes = Atlas.KeySchedule.Encoding.decode slot.F.server.TLS.Store.value in
    let body,wire = Write.packet f x.Write.alg x.Write.msg (expand x.Write.alg bytes Atlas.KeySchedule.ActiveTrafficFinished.RecordKey)
      (expand x.Write.alg bytes Atlas.KeySchedule.ActiveTrafficFinished.RecordIV) in
    let status = if cap < TLS13.Bytes.length wire || x.Write.ticks = 1 then N.Failure else N.Running in
    stepped pub clock rd xs s t id offered cap (TLS13.Bytes.take (min cap (TLS13.Bytes.length wire)) wire) status v

let signed (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (j:nat) (s:F.state) (id offered cap:nat) (img:R.image) (slot:F.entry) (reply:Call.reply) :
  Lemma (requires SP.hold pub clock rd xs s /\ snd (R.replay pub clock rd xs id s.F.base.C.log) == Some img /\
      img.R.stage == R.Sign /\ F.Certificate? slot.F.progress)
    (ensures SP.hold pub clock rd xs (Sign.observed j s id offered cap img.R.ticks slot reply)) =
  let t = Sign.observed j s id offered cap img.R.ticks slot reply in
  let status = if Some? (Sign.record slot img.R.ticks reply) then N.Running else N.Failure in
  stepped pub clock rd xs s t id offered cap TLS13.Bytes.empty status img

let signing (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (input:Atlas.KeySchedule.ActiveSigningLaw.input n) (signer:Atlas.KeySchedule.Signing.functions)
  (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (j:nat) (s:F.state) (id offered cap:nat)
  (img:R.image) (slot:F.entry) (t:TLS13.Bytes.bytes{TLS13.Bytes.length t <= n}) :
  Lemma (requires SP.hold pub clock rd xs s /\ snd (R.replay pub clock rd xs id s.F.base.C.log) == Some img /\
      img.R.stage == R.Sign /\ F.Certificate? slot.F.progress)
    (ensures rets (holds pub clock rd xs) (Sign.command input signer policy j s id offered cap img.R.ticks slot t)) =
  let draw = Atlas.KeySchedule.ActiveCredentialProgram.signing_draw Atlas.KeySchedule.ActivePrefix.signing_nonces (policy s.F.base.C.rng 32) in
  [@@FStar.Attributes.inline_let_vc] let save nonce =
    Sign.observed j s id offered cap img.R.ticks slot (Call.observed signer (input t) nonce) in
  let one (nonce:option Atlas.KeySchedule.Signing.nonce) : Lemma (holds pub clock rd xs (save nonce)) =
    signed pub clock rd xs j s id offered cap img slot (Call.observed signer (input t) nonce) in
  FStar.Classical.forall_intro one; D.supported_all draw (fun nonce -> holds pub clock rd xs (save nonce));
  D.supported_map draw save (holds pub clock rd xs);
  rets_sample (holds pub clock rd xs) (D.map save draw);
  assert (Sign.command input signer policy j s id offered cap img.R.ticks slot t == O.sample (D.map save draw))
    by (FStar.Tactics.norm [delta_only [`%Sign.command];iota;zeta]; FStar.Tactics.smt ())

// An ingress tick of a session at its flight gate is impossible, so the
// tick begins no flight.
let prefix (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (j:nat) (s:F.state)
  (id offered cap:nat) :
  Lemma (requires SP.hold pub clock rd xs s)
    (ensures (match I.prefix_tick pub clock rd j s id offered cap with | None -> True | Some u -> SP.hold pub clock rd xs u)) =
  let h = s.F.base.C.log in
  match I.replay pub clock rd id h with | None -> () | Some v ->
  let input = TLS13.Bytes.take (min offered (TLS13.Bytes.length v.I.pending)) v.I.pending in
  match I.drive rd v.I.ep input cap with | None -> () | Some q ->
    let u = I.observe j s id offered cap v.I.ep q in
    R.ingress_exact pub clock rd xs id h; SP.exclusive pub clock rd xs id h;
    (if I.gate xs v.I.ep then SP.gate_drive xs rd v.I.ep input cap);
    assert (None? (R.begin_flight xs v));
    SP.push pub clock rd xs s u id (N.Drive id offered cap) (N.Output q.N.emitted q.N.outcome)

module Fin = Atlas.KeySchedule.ActiveAppOriginFinished
module Tail = Atlas.KeySchedule.ActivePairServerTail
module TD = Atlas.KeySchedule.ActiveAppServerTailDispatch
module K = Atlas.KeySchedule.ActiveServerClock

// The Finished write keeps the slot exactly when the tail replay starts.
let finish_observed (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (j:nat) (s:F.state) (id offered cap:nat) (through:TLS13.Bytes.bytes) (r:N.reply) (img:R.image) :
  Lemma (requires SP.hold pub clock rd xs s /\ snd (R.replay pub clock rd xs id s.F.base.C.log) == Some img /\
      R.Finished? img.R.stage /\ Some? (F.lookup id s.F.flights) /\ N.Output? r)
    (ensures SP.hold pub clock rd xs (Fin.observed j s id offered cap through r)) =
  let t = Fin.observed j s id offered cap through r in
  let h = s.F.base.C.log in
  let N.Output bytes status = r in
  SP.exclusive pub clock rd xs id h;
  if status <> N.Running then quiet_drive pub clock rd xs s t id offered cap bytes status
  else SP.push pub clock rd xs s t id (N.Drive id offered cap) r

let fin_k (j:nat) (s:F.state) (id offered cap:nat) (out:Fin.output) : unit -> code F.state =
  fun () -> O.Ret (Fin.observed j s id offered cap out.Fin.through out.Fin.reply)

let finished (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (codec:Atlas.KeySchedule.ActiveProductionLaw.functions n) (mac:Atlas.KeySchedule.Finished.builder)
  (j:nat) (s:F.state) (id offered cap:nat) :
  Lemma (requires SP.hold pub clock rd xs s)
    (ensures (match Fin.locate pub clock rd xs codec mac s id cap with | None -> True | Some out ->
      rets (holds pub clock rd xs) (Fin.command j s id offered cap out))) =
  match Fin.locate pub clock rd xs codec mac s id cap with | None -> () | Some out ->
    let Some img = snd (R.replay pub clock rd xs id s.F.base.C.log) in
    finish_observed pub clock rd xs j s id offered cap out.Fin.through out.Fin.reply img;
    let k = fin_k j s id offered cap out in
    rets_all (fun v -> rets (holds pub clock rd xs) (k v)) (Atlas.KeySchedule.Plan.program out.Fin.ops);
    rets_bind (holds pub clock rd xs) (Atlas.KeySchedule.Plan.program out.Fin.ops) k;
    assert (Fin.command j s id offered cap out == O.bind (Atlas.KeySchedule.Plan.program out.Fin.ops) (fin_k j s id offered cap out))
      by (FStar.Tactics.norm [delta_only [`%Fin.command;`%fin_k];zeta]; FStar.Tactics.trefl ())

let tail_running (rd:Atlas.KeySchedule.RecordRead.message_decoder) (mac:Atlas.KeySchedule.Finished.builder)
  (client:TLS.Secrets.secret) (width:nat -> nat) (fuel:pos) (v:Tail.cursor) (input:TLS13.Bytes.bytes) :
  Lemma (let r = Tail.drive rd mac client width fuel v input in r.Tail.status == N.Running ==> Some? r.Tail.next) = ()

// A tail drive keeps the Finished slot while the tail runs.
let tail (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (sh:Tl.shape)
  (mac:Atlas.KeySchedule.Finished.builder) (j:nat) (s:F.state) (a:N.action) :
  Lemma (requires SP.hold pub clock rd xs s)
    (ensures (match TD.select pub clock rd xs sh mac j s a with | None -> True | Some u -> SP.hold pub clock rd xs u)) =
  match a with | N.Drive id offered cap ->
    (match TD.step pub clock rd xs sh mac s id offered with | None -> () | Some (r,v,arr) ->
      let h = s.F.base.C.log in
      let Some t = Tl.replay pub clock rd xs id h in
      let Some raw_slot = F.lookup id s.F.flights in
      let F.Finished raw = raw_slot.F.progress in
      let kc = raw_slot.F.client.TLS.Store.value in
      let Some (cur,pend) = Tl.current sh.Tl.decoder mac sh.Tl.width (SZ.v sh.Tl.other) kc raw t in
      let rdm = sh.Tl.decoder.Atlas.KeySchedule.ActiveServerFinishedIngress.message t.Tl.alg in
      let input = TLS13.Bytes.take (min offered (TLS13.Bytes.length pend)) pend in
      tail_running rdm mac kc sh.Tl.width (SZ.v sh.Tl.other) cur input;
      let u = Fin.landed j s id offered cap (N.Output TLS13.Bytes.empty r.Tail.status) (if Some? r.Tail.next then Some v else None) arr in
      SP.exclusive pub clock rd xs id h;
      if r.Tail.status <> N.Running then quiet_drive pub clock rd xs s u id offered cap TLS13.Bytes.empty r.Tail.status
      else SP.push pub clock rd xs s u id (N.Drive id offered cap) (N.Output TLS13.Bytes.empty r.Tail.status))
  | _ -> ()

module Start = Atlas.KeySchedule.ActiveAppCachedStartup

// A client startup drive of a fresh session.
let startup (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (e:C.setup)
  (policy:Atlas.KeySchedule.RandomTrace.failure_policy) (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function)
  (cfg:TLS13.Spec.StateMachine.connection_config) (s:F.state) (id offered cap:nat) :
  Lemma (requires SP.hold pub clock rd xs s /\ Some? (Client.fresh id s.F.base.C.log))
    (ensures rets (holds pub clock rd xs) (Start.command e policy p cfg s (N.Drive id offered cap))) =
  let a = N.Drive id offered cap in
  let h = s.F.base.C.log in
  SP.client_quiet pub clock rd xs id h;
  let one (r:Atlas.KeySchedule.ActivePairStartupGame.receipt) :
    Lemma (rets (holds pub clock rd xs) (Start.resume e s a r)) =
    let t = Start.received e s a r in
    (match r.Atlas.KeySchedule.ActivePairStartupGame.reply with
     | N.Output out status -> quiet_drive pub clock rd xs s t id offered cap out status
     | rr -> framed pub clock rd xs s t a rr) in
  FStar.Classical.forall_intro one;
  let cmd = Atlas.KeySchedule.ActiveFocusedStartup.startup policy s.F.base.C.rng (Atlas.KeySchedule.ActivePairStartupGame.send p cfg) in
  rets_all (fun r -> rets (holds pub clock rd xs) (Start.resume e s a r)) cmd;
  rets_bind (holds pub clock rd xs) cmd (Start.resume e s a)

module RT = Atlas.KeySchedule.ActiveAppClientReadTurn
module KT = Atlas.KeySchedule.ActiveAppClientKeyTurn
module CD = Atlas.KeySchedule.ActiveAppClientDispatch
module MT = Atlas.KeySchedule.ActiveAppClientMissTurn
module PT = Atlas.KeySchedule.ActiveAppClientPrimaryTurn
module PF = Atlas.KeySchedule.ActiveAppPeerFlight
module End = Atlas.KeySchedule.ActiveClassicalEndpoints

let read_turn (#pb:N.public_setup) (#time:SZ.t) (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (rt:Atlas.KeySchedule.ActiveAppReadSim.tools) (f:End.parameters pb time n) (k:SZ.t{SZ.v k > 0}) (d:N.directory)
  (j:nat) (s:F.state) (a:N.action) :
  Lemma (requires SP.hold pub clock rd xs s)
    (ensures (match RT.select rt f k d j s a with | None -> True | Some u -> SP.hold pub clock rd xs u)) =
  match a with
  | N.Drive id offered cap ->
    (match Reg.registration k id s.F.base with | None -> () | Some (c,img) ->
      let p = f.End.profiles c.Reg.name in
      match Atlas.KeySchedule.ActiveAppClientKeyed.replay p id c.Reg.start (Some (Atlas.KeySchedule.ActiveAppClientKeyed.Offering img)) s.F.base.C.log with
      | None -> () | Some st ->
      match RT.reply rt f d c.Reg.name id offered cap s st with | None -> () | Some (out,status,ev) ->
        client_turn pub clock rd xs s k j id offered cap (N.Output out status) ev)
  | _ -> ()

let each_reply (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf) (s:F.state)
  (k:SZ.t{SZ.v k > 0}) (j id offered cap:nat) :
  Lemma (requires SP.hold pub clock rd xs s /\ Some? (Reg.registration k id s.F.base))
    (ensures forall (r:N.reply). SP.hold pub clock rd xs (Turn.observed j s id offered cap r)) =
  let one (r:N.reply) : Lemma (SP.hold pub clock rd xs (Turn.observed j s id offered cap r)) =
    client_turn pub clock rd xs s k j id offered cap r Atlas.KeySchedule.ActiveAppNominationJoint.Idle in
  FStar.Classical.forall_intro one

let key_turn (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (profiles:TLS13.Types.hostname -> Atlas.KeySchedule.ActivePairOfferCoupling.profile) (k:SZ.t{SZ.v k > 0})
  (j:nat) (s:F.state) (a:N.action) :
  Lemma (requires SP.hold pub clock rd xs s)
    (ensures (match KT.select profiles k j s a with | None -> True | Some u -> SP.hold pub clock rd xs u)) =
  match a with
  | N.Drive id offered cap ->
    if Some? (Reg.registration k id s.F.base) then each_reply pub clock rd xs s k j id offered cap
  | _ -> ()

let offer_turn (#pb:N.public_setup) (#time:SZ.t) (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (f:End.parameters pb time n) (k:SZ.t{SZ.v k > 0}) (j:nat) (s:F.state) (a:N.action) :
  Lemma (requires SP.hold pub clock rd xs s)
    (ensures (match CD.select f k j s a with | None -> True | Some u -> SP.hold pub clock rd xs u)) =
  match a with
  | N.Drive id offered cap ->
    if Some? (Reg.registration k id s.F.base) then each_reply pub clock rd xs s k j id offered cap
  | _ -> ()

let miss_finish (#pb:N.public_setup) (#time:SZ.t) (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (rt:Atlas.KeySchedule.ActiveAppReadSim.tools) (f:End.parameters pb time n) (k:SZ.t{SZ.v k > 0}) (d:N.directory)
  (name:TLS13.Types.hostname) (id offered cap:nat) (x:Atlas.KeySchedule.ActivePairOfferWait.local) (j:nat) (s:F.state)
  (st:Atlas.KeySchedule.ActiveAppClientKeyed.stage) (c sv:Atlas.KeySchedule.Adaptive.answer) :
  Lemma (requires SP.hold pub clock rd xs s /\ Some? (Reg.registration k id s.F.base))
    (ensures rets (holds pub clock rd xs) (MT.finish rt f d name id offered cap x j s st c sv)) =
  match MT.keyed_reply rt f d name id offered cap x (fst sv).TLS.Store.value (fst c).TLS.Store.value st with
  | Some (out,status,ev) -> client_turn pub clock rd xs s k j id offered cap (N.Output out status) ev
  | None -> ()

let miss_turn (#pb:N.public_setup) (#time:SZ.t) (#n:nat) (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (xs:list Registry.leaf)
  (rt:Atlas.KeySchedule.ActiveAppReadSim.tools) (f:End.parameters pb time n) (k:SZ.t{SZ.v k > 0})
  (parse:TLS.Check.transcript) (d:N.directory) (j:nat) (s:F.state) (a:N.action) :
  Lemma (requires SP.hold pub clock rd xs s)
    (ensures (match MT.select rt f k parse d j s a with | None -> True | Some cmd -> rets (holds pub clock rd xs) cmd)) =
  match a with
  | N.Drive id offered cap ->
    (match MT.miss f k id s with | None -> () | Some (name,st,x,own,peer) ->
      let t = MT.hello_bytes x in
      let y = Atlas.KeySchedule.DH.encode peer in
      let z = Atlas.KeySchedule.DH.encode own in
      if Atlas.KeySchedule.ActivePairPrivateGenerate.matches parse y z t then begin
        let r = Atlas.KeySchedule.NoPSKExecution.make_nodes y z t t in
        let fk = MT.finish rt f d name id offered cap x j s st in
        let two (cl:Atlas.KeySchedule.Adaptive.answer) : Lemma (rets (holds pub clock rd xs) (PF.second r fk cl)) =
          rets_intro (holds pub clock rd xs) (TLS.Core.GetOutput (Atlas.KeySchedule.Plan.address r.Atlas.KeySchedule.NoPSKExecution.server_handshake)) (fk cl) (fun sv -> miss_finish pub clock rd xs rt f k d name id offered cap x j s st cl sv) in
        let one (u:unit) : Lemma (rets (holds pub clock rd xs) (PF.reads r fk u)) =
          rets_intro (holds pub clock rd xs) (TLS.Core.GetOutput (Atlas.KeySchedule.Plan.address r.Atlas.KeySchedule.NoPSKExecution.client_handshake)) (PF.second r fk) two in
        let der (hd:TLS.Handles.handle) : Lemma (rets (holds pub clock rd xs) (PF.derived r fk hd)) =
          FStar.Classical.forall_intro one;
          let p = Atlas.KeySchedule.Plan.program (Atlas.KeySchedule.Adaptive.handshake_commands r) in
          rets_all (fun v -> rets (holds pub clock rd xs) (PF.reads r fk v)) p;
          rets_bind (holds pub clock rd xs) p (PF.reads r fk) in
        rets_intro (holds pub clock rd xs) (TLS.Core.Combine z y) (PF.derived r fk) der
      end)
  | _ -> ()
