module Atlas.KeySchedule.ActiveAppServerComplete

// Completeness of the server replays. Every live server session is tracked
// by one of the public-log replays: its ingress image (before and through
// the ClientHello), its writer image (the first flight up to the Finished
// write), its tail image (after the Finished write), or the apart store
// (P-256/hybrid sessions intercepted by ActiveAppApartWalk). A running drive
// of an X25519 session always lands in the next replay: the verified server
// state machine either advances the replayed phase or stops the session.
// This holds on every attacker schedule, input and random draw; no step is
// conditioned on success.

module R = Atlas.KeySchedule.ActiveAppWriterReplay
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module Tl = Atlas.KeySchedule.ActiveAppServerTailReplay
module First = Atlas.KeySchedule.ActiveAppFirstInstallReplay
module St = Atlas.KeySchedule.ActiveAppApartStore
module RD = Atlas.KeySchedule.ActiveAppReplayDomain
module Live = Atlas.KeySchedule.ActiveAppServerLive
module AS = Atlas.KeySchedule.ActiveServerApartStable
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Refusal = Atlas.KeySchedule.ActiveServerRefreshRefusal
module Flight = Atlas.KeySchedule.ActiveClassicalFlight
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Pre = Atlas.KeySchedule.ActiveClassicalPreplay
module Nonempty = Atlas.KeySchedule.ActiveCertificateNonempty
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module Chain = Atlas.KeySchedule.ActiveSessionChain
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module B = TLS13.Bytes
module SZ = FStar.SizeT
module CS = TLS13.Spec.StateMachine
module Cr = TLS13.Crypto.Spec

#set-options "--fuel 1 --ifuel 1"

let image (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (id:N.sid) (h:N.history) : bool =
  Some? (fst (R.replay pub clock rd xs id h)) || Some? (snd (R.replay pub clock rd xs id h)) ||
  Some? (Tl.replay pub clock rd xs id h)

let present (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf)
  (w:N.world Ep.local) (st:St.store) (id:N.sid) : bool =
  match w.N.at id with
  | None -> true
  | Some c -> not (c.N.live && c.N.side = N.Server) || image pub clock rd xs id w.N.public_log || Some? (St.lookup id st)

let complete (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf)
  (w:N.world Ep.local) (st:St.store) : prop =
  forall (id:N.sid). id < w.N.next ==> present pub clock rd xs w st id

let completed (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (st:St.store) (a:N.action)
  (u:N.world Ep.local) : prop =
  complete pub clock rd xs u (St.after st a u.N.public_log)

// The decidable invariant installed in the apart walk's domain.
let full (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf)
  (w:N.world Ep.local) (st:St.store) : b:bool{b <==> (SZ.v clock = 0 \/ complete pub clock rd xs w st)} =
  SZ.v clock = 0 || RD.all w.N.next (present pub clock rd xs w st)

(* Replays and the store across entries of other sessions *)

let other (id:N.sid) (a:N.action) (r:N.reply) : bool =
  match a,r with
  | N.Start _ _,N.Started i | N.Feed i _,N.Ok | N.Disconnect i,N.Ok | N.Drive i _ _,N.Output _ _ -> i <> id
  | _,_ -> true

let framed (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (id:N.sid) (h:N.history)
  (a:N.action) (r:N.reply) :
  Lemma (requires other id a r)
    (ensures R.replay pub clock rd xs id ((a,r)::h) == R.replay pub clock rd xs id h /\
      Tl.replay pub clock rd xs id ((a,r)::h) == Tl.replay pub clock rd xs id h) = ()

let rec lookup_remove (i j:N.sid) (st:St.store) :
  Lemma (requires i <> j) (ensures St.lookup j (St.remove i st) == St.lookup j st) (decreases st) =
  match st with | [] -> () | _::rest -> lookup_remove i j rest

let rec lookup_extend (i j:N.sid) (bytes:B.bytes) (st:St.store) :
  Lemma (ensures Some? (St.lookup j (St.extend i bytes st)) == Some? (St.lookup j st)) (decreases st) =
  match st with | [] -> () | _::rest -> lookup_extend i j bytes rest

// A feed keeps every replayed image of the fed session.
let fed (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (id:N.sid) (h:N.history)
  (bytes:B.bytes) :
  Lemma (image pub clock rd xs id h ==> image pub clock rd xs id ((N.Feed id bytes,N.Ok)::h)) = ()

(* The world-level step on actions other than a running drive *)

// A logged reply that leaves every other session's cell and the counter in
// place keeps them present.
let others (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf)
  (w u:N.world Ep.local) (st st':St.store) (a:N.action) (r:N.reply) (id:N.sid) :
  Lemma (requires present pub clock rd xs w st id /\ u.N.at id == w.N.at id /\ other id a r /\
      u.N.public_log == (a,r)::w.N.public_log /\ St.lookup id st' == St.lookup id st)
    (ensures present pub clock rd xs u st' id) =
  framed pub clock rd xs id w.N.public_log a r

let entered (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (w:N.world Ep.local)
  (st:St.store) (i:N.sid) (c:N.cell Ep.local) (a:N.action) (r:N.reply) : prop =
  c.N.side == N.Server ==> image pub clock rd xs i ((a,r)::w.N.public_log) \/ Some? (St.lookup i st)

// The answer to a drive keeps every session present when the driven
// session, if still running, lands in a replay.
let answer (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (w:N.world Ep.local) (st:St.store)
  (i:N.sid) (c:N.cell Ep.local{w.N.at i == Some c /\ c.N.live}) (offered:nat) (cap:nat{cap <= w.N.output_left})
  (fuel:nat{fuel <= w.N.work_left}) (q:N.quantum Ep.local c.N.side (min offered (B.length c.N.pending)) cap) :
  Lemma (requires complete pub clock rd xs w st /\
      (q.N.outcome == N.Running ==> entered pub clock rd xs w st i c (N.Drive i offered cap) (N.Output q.N.emitted q.N.outcome)))
    (ensures D.supported (N.drive_answer w i c (min offered (B.length c.N.pending)) cap fuel (N.Drive i offered cap) q)
      (completed pub clock rd xs st (N.Drive i offered cap))) =
  let n = min offered (B.length c.N.pending) in let a = N.Drive i offered cap in
  let reply = N.Output q.N.emitted q.N.outcome in
  Chain.drive_table w i c n cap fuel q;
  let u = N.finish_drive w i c n cap fuel q in
  let sigs = match c.N.side,c.N.intended with | N.Server,Some p -> FStar.List.Tot.append w.N.signatures (N.tag_attempts i p q.N.attempts)
    | _ -> w.N.signatures in
  Atlas.KeySchedule.ActiveAppQuiet.unchanged {w with N.signatures=sigs;work_left=w.N.work_left-fuel;output_left=w.N.output_left-cap;
    rng=FStar.List.Tot.append w.N.rng q.N.draws} i c.N.intended q.N.milestones;
  assert (u.N.public_log == w.N.public_log);
  let u' = {u with N.public_log=(a,reply)::u.N.public_log} in
  assert (St.after st a u'.N.public_log == st);
  let slot (id:N.sid) : Lemma (id < u'.N.next ==> present pub clock rd xs u' st id) =
    if id < u'.N.next then (
      assert (present pub clock rd xs w st id);
      if id <> i then others pub clock rd xs w u' st st a reply id) in
  FStar.Classical.forall_intro slot;
  assert (N.drive_answer w i c n cap fuel a q == D.Return u')

let bounded (d:N.directory) = Pre.bounded_directory d

let kernel_ok (pub:N.public_setup) (k:N.kernel Ep.local) : prop =
  pub.N.certificates == N.public_directory k.N.credentials /\ bounded k.N.credentials

// Every action other than an enabled drive keeps every session present.
let plain (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (b:N.limits)
  (k:N.kernel Ep.local{kernel_ok pub k}) (w:N.world Ep.local) (st:St.store) (a:N.action) :
  Lemma (requires complete pub clock rd xs w st /\ not (T.enabled b w a))
    (ensures D.supported (N.step b k w a) (completed pub clock rd xs st a)) =
  let post = completed pub clock rd xs st a in
  let refused () : Lemma (requires (match a with | N.Disconnect _ -> False | _ -> True))
    (ensures post ({w with N.public_log=(a,N.Refused)::w.N.public_log})) =
    let u = {w with N.public_log=(a,N.Refused)::w.N.public_log} in
    assert (St.after st a u.N.public_log == st);
    let slot (id:N.sid) : Lemma (id < u.N.next ==> present pub clock rd xs u st id) =
      if id < u.N.next then (assert (present pub clock rd xs w st id); others pub clock rd xs w u st st a N.Refused id) in
    FStar.Classical.forall_intro slot in
  match a with
  | N.Start r name ->
    if w.N.next >= b.N.sessions then refused ()
    else (match r,N.lookup name k.N.credentials with
      | N.Server,None -> refused ()
      | N.Client,None | N.Client,Some _ | N.Server,Some _ ->
        let D.Return u = N.step b k w a in
        let j = w.N.next in
        assert (u.N.public_log == (a,N.Started j)::w.N.public_log);
        let st' = St.remove j st in
        assert (St.after st a u.N.public_log == st');
        I.directory k.N.credentials name;
        let slot (id:N.sid) : Lemma (id < u.N.next ==> present pub clock rd xs u st' id) =
          if id < u.N.next then (
            if id = j then (
              match r with
              | N.Client -> ()
              | N.Server -> let Some cred = N.lookup name k.N.credentials in
                assert (I.certificate pub.N.certificates name == Some cred.N.identity);
                assert (Some? (fst (R.replay pub clock rd xs id u.N.public_log))))
            else (assert (present pub clock rd xs w st id); lookup_remove j id st;
              others pub clock rd xs w u st st' a (N.Started j) id)) in
        FStar.Classical.forall_intro slot)
  | N.CorruptSigningKey name -> (match N.lookup name k.N.credentials with
    | None -> refused ()
    | Some cred ->
      let D.Return u = N.step b k w a in
      let r = N.Disclosed cred.N.scalar in
      assert (St.after st a u.N.public_log == st);
      let slot (id:N.sid) : Lemma (id < u.N.next ==> present pub clock rd xs u st id) =
        if id < u.N.next then (assert (present pub clock rd xs w st id); others pub clock rd xs w u st st a r id) in
      FStar.Classical.forall_intro slot)
  | N.Feed i bytes -> (match w.N.at i with
    | Some c -> if c.N.live && B.length bytes <= w.N.input_left then (
        let D.Return u = N.step b k w a in
        let st' = St.extend i bytes st in
        assert (St.after st a u.N.public_log == st');
        let slot (id:N.sid) : Lemma (id < u.N.next ==> present pub clock rd xs u st' id) =
          if id < u.N.next then (
            assert (present pub clock rd xs w st id); lookup_extend i id bytes st;
            if id = i then fed pub clock rd xs i w.N.public_log bytes
            else (assert (St.lookup id st' == St.lookup id st \/ Some? (St.lookup id st'));
              framed pub clock rd xs id w.N.public_log a N.Ok)) in
        FStar.Classical.forall_intro slot)
      else refused ()
    | None -> refused ())
  | N.Disconnect i ->
    let st' = St.remove i st in
    let gone (u:N.world Ep.local) (r:N.reply) : Lemma
      (requires u.N.public_log == (a,r)::w.N.public_log /\ u.N.next == w.N.next /\
        (forall j. j <> i ==> u.N.at j == w.N.at j) /\ (match u.N.at i with | Some c -> not c.N.live | None -> True))
      (ensures post u) =
      assert (St.after st a u.N.public_log == st');
      let slot (id:N.sid) : Lemma (id < u.N.next ==> present pub clock rd xs u st' id) =
        if id < u.N.next && id <> i then (assert (present pub clock rd xs w st id); lookup_remove i id st;
          others pub clock rd xs w u st st' a r id) in
      FStar.Classical.forall_intro slot in
    (match w.N.at i with
    | Some c -> if c.N.live then (let D.Return u = N.step b k w a in gone u N.Ok)
      else gone ({w with N.public_log=(a,N.Refused)::w.N.public_log}) N.Refused
    | None -> gone ({w with N.public_log=(a,N.Refused)::w.N.public_log}) N.Refused)
  | N.Drive i _ _ -> refused ()

(* A running drive of a replayed X25519 session lands in a replay *)

unfold let classical (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n) =
  not TLS13.KEX.client_offers_hybrid /\ Atlas.KeySchedule.X25519.realizes f.End.x /\
  Atlas.KeySchedule.ClientHelloSampling.realizes_p256 f.End.p256

private let sampled (d:N.directory) (f:Flight.functions) (x:Atlas.KeySchedule.X25519.functions)
  (p:Atlas.KeySchedule.ClientHelloSampling.p256_public_function) (ep:Ep.local{Flight.selected d ep}) (av cap:nat)
  (w:D.weight) (post:N.quantum Ep.local N.Server av cap -> prop)
  (each:(v:Flight.draw -> Lemma (post (Flight.issue d f x p ep av cap v)))) :
  Lemma (D.supported (Flight.mapped d f x p ep av cap w) post) =
  FStar.Classical.forall_intro each;
  D.supported_all (Atlas.KeySchedule.Entropy.attempt 128 w) (fun v -> post (Flight.emit d f x p ep av cap v));
  D.supported_map (Atlas.KeySchedule.Entropy.attempt 128 w) (Flight.emit d f x p ep av cap) post;
  let _ = Flight.mapped d f x p ep av cap w in ()

let begins (#av #cap:nat) (xs:list Reg.leaf) (v:I.image) (q:N.quantum Ep.local N.Server av cap) : prop =
  q.N.outcome == N.Running ==> Some? (R.begin_flight xs v)

let stops (#av #cap:nat) (q:N.quantum Ep.local N.Server av cap) : prop = q.N.outcome == N.Failure

// The X25519 first flight: a running refresh begins the writer replay.
#push-options "--z3rlimit 40"
let gated (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{classical f}) (v:I.image{Flight.selected (Alias.directory bs) v.I.ep})
  (peer:Cr.x25519_public{Atlas.KeySchedule.ActivePairHello.peer_selected v.I.ep.Ep.conn peer})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (requires B.length v.I.leaf > 0)
    (ensures D.supported ((End.kernel keys bs f clock tail ()).N.drive N.Server v.I.ep hist input cap work)
      (begins (Reg.leaves (Alias.directory bs)) v)) =
  let d = Alias.directory bs in let ep = v.I.ep in let av = B.length input in
  let Ep.Server (Atlas.KeySchedule.ActiveServerClock.Tick ticks) = ep.Ep.pc in
  I.exact_gate d ep;
  let (|src,actual|) = I.source keys bs v ticks in
  let ok (q:N.quantum Ep.local N.Server av cap) : prop = q.N.outcome == N.Running ==> Some? (R.begin_flight (Reg.leaves d) v) in
  let one (x:Flight.draw) : Lemma (ok (Flight.issue d f.End.hello f.End.x f.End.p256 ep av cap x)) =
    R.refresh d v peer f.End.hello f.End.x f.End.p256 av cap x in
  FStar.Classical.forall_intro one;
  Pre.dispatch_law keys bs f clock tail () ep hist input cap work;
  let rng = Atlas.KeySchedule.RandomTrace.ideal_source f.End.policy in
  let rh = Atlas.KeySchedule.ActiveClientStart.representative hist in
  let run = Flight.emit d f.End.hello f.End.x f.End.p256 ep av cap in
  D.supported_all (rng rh 128) (fun v -> ok (run v));
  D.supported_map (rng rh 128) run ok;
  let law = Atlas.KeySchedule.ActiveRefreshProgram.draw_law run rng f.End.policy rh in
  assert (law == D.map run (rng rh 128));
  assert (D.supported law ok);
  let kd = (End.kernel keys bs f clock tail ()).N.drive N.Server ep hist input cap work in
  assert (kd == law);
  assert (D.supported kd ok);
  D.supported_mono kd ok (begins (Reg.leaves (Alias.directory bs)) v)
#pop-options

// A declined ClientHello stops the session.
#push-options "--z3rlimit 40"
let declined (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:Ep.local{Refusal.selected (Alias.directory bs) ep})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma (D.supported ((End.kernel keys bs f clock tail ()).N.drive N.Server ep hist input cap work) stops) =
  let av = B.length input in let k = End.kernel keys bs f clock tail () in
  let law = Refusal.law f.End.policy hist ep av cap work in
  assert (not (Atlas.KeySchedule.ActiveServerStartupInstance.select ep) /\
    not (Atlas.KeySchedule.ActiveServerStartupInstance.awaits_hello ep) /\ not (Read.selected ep));
  assert (k.N.drive N.Server ep hist input cap work == law);
  Refusal.stopped f.End.policy hist ep av cap work;
  let post (q:N.quantum Ep.local N.Server av cap) : prop = q.N.outcome == N.Failure in
  assert (D.supported law post);
  let kd = k.N.drive N.Server ep hist input cap work in
  assert (kd == law);
  assert (D.supported kd post);
  D.supported_mono kd post stops
#pop-options

let landed (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (i:N.sid) (v:I.image)
  (offered cap:nat) (#r:N.role) (#av:nat) (q:N.quantum Ep.local r av cap) : prop =
  q.N.outcome == N.Running ==>
  Some? (I.update pub clock rd i (Some v) (N.Drive i offered cap) (N.Output q.N.emitted q.N.outcome)) \/
  Some? (R.begin_flight xs v)

// A drive of a replayed ingress image that is not apart: either the ingress
// stage handles it, or the image is at its ClientHello tick and the verified
// dispatcher runs the X25519 flight (beginning the writer replay) or refuses.
let ingressed (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (u:unit{classical f}) (i:N.sid) (v:I.image) (offered cap:nat) (hist:N.rng_history) (work:pos) :
  Lemma (requires Live.shape (Alias.directory bs) v /\ not (AS.apart v.I.ep.Ep.conn))
    (ensures (let input = B.take (min offered (B.length v.I.pending)) v.I.pending in
      D.supported ((End.kernel keys bs f clock tail ()).N.drive N.Server v.I.ep hist input cap work)
      (landed pub clock f.End.reader (Reg.leaves (Alias.directory bs)) i v offered cap))) =
  let d = Alias.directory bs in let ep = v.I.ep in
  let input = B.take (min offered (B.length v.I.pending)) v.I.pending in
  let k = End.kernel keys bs f clock tail () in
  let law = k.N.drive N.Server ep hist input cap work in
  let post = landed pub clock f.End.reader (Reg.leaves d) i v offered cap #N.Server #(B.length input) in
  match I.drive f.End.reader ep input cap with
  | Some q0 ->
    I.provisioned keys bs f clock tail ();
    assert (law == D.Return q0);
    assert (post q0)
  | None ->
    Live.step_shape f.End.reader v input cap;
    Live.hello_route d v;
    Reg.registered d v.I.leaf;
    Nonempty.ecdsa v.I.leaf;
    let Some cfg = ep.Ep.conn.CS.cs_model.CS.model_config.CS.config_server in
    Reg.registered d cfg.CS.server_credential_identity;
    if I.gate (Reg.leaves d) ep then (
      I.exact_gate d ep;
      let Some ch = ep.Ep.conn.CS.cs_model.CS.model_handshake.CS.hs_client_hello in
      assert (not (AS.early ep.Ep.conn));
      let Some peer = CS.client_hello_kex ch Cr.KexX25519 in
      gated keys bs f clock tail () v peer hist input cap work;
      D.supported_mono law (begins #(B.length input) #cap (Reg.leaves d) v) post)
    else (
      assert (Refusal.selected d ep);
      declined keys bs f clock tail () ep hist input cap work;
      D.supported_mono law (stops #(B.length input) #cap) post)

// A kernel drive whose running quanta land in a replay keeps every session present.
let through (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (b:N.limits)
  (k:N.kernel Ep.local) (w:N.world Ep.local) (st:St.store) (i:N.sid) (c:N.cell Ep.local{w.N.at i == Some c /\ c.N.live})
  (offered:nat) (cap:nat{cap <= w.N.output_left /\ w.N.work_left > 0})
  (p:N.quantum Ep.local c.N.side (min offered (B.length c.N.pending)) cap -> prop) :
  Lemma (requires complete pub clock rd xs w st /\
      D.supported (k.N.drive c.N.side c.N.local w.N.rng (B.take (min offered (B.length c.N.pending)) c.N.pending) cap
        (min b.N.per_drive w.N.work_left)) p /\
      (forall q. p q ==> (q.N.outcome == N.Running ==>
        entered pub clock rd xs w st i c (N.Drive i offered cap) (N.Output q.N.emitted q.N.outcome))))
    (ensures D.supported (N.step b k w (N.Drive i offered cap)) (completed pub clock rd xs st (N.Drive i offered cap))) =
  let nn = min offered (B.length c.N.pending) in let fuel = min b.N.per_drive w.N.work_left in
  let a = N.Drive i offered cap in
  N.scheduled_drive b k w i c offered cap;
  let law = k.N.drive c.N.side c.N.local w.N.rng (B.take nn c.N.pending) cap fuel in
  let next = N.drive_answer w i c nn cap fuel a in
  let post = completed pub clock rd xs st a in
  let one (q:N.quantum Ep.local c.N.side nn cap) : Lemma (requires p q) (ensures D.supported (next q) post) =
    answer pub clock rd xs w st i c offered cap fuel q in
  FStar.Classical.forall_intro (FStar.Classical.move_requires one);
  D.supported_mono law p (fun q -> D.supported (next q) post);
  D.supported_bind law next post

let anything (#r:N.role) (#av #cap:nat) (q:N.quantum Ep.local r av cap) : prop = True

// An enabled drive of a present X25519 session (not intercepted by the apart
// walk) keeps every session present.
#push-options "--z3rlimit 40"
let driven (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time TB.limit) (clock:SZ.t) (tail:N.kernel Ep.local)
  (u:unit{classical f}) (b:N.limits) (w:N.world Ep.local) (st:St.store) (i:N.sid) (offered cap:nat) :
  Lemma (requires (let xs = Reg.leaves (Alias.directory bs) in
      SZ.v clock > 0 /\ pub.N.certificates == N.public_directory (Alias.directory bs) /\
      I.tracks pub clock f.End.reader w /\ First.tracks pub clock f.End.reader xs TB.limit w /\
      complete pub clock f.End.reader xs w st /\ T.enabled b w (N.Drive i offered cap) /\ i < w.N.next /\
      (None? (St.lookup i st) ==> (match I.replay pub clock f.End.reader i w.N.public_log with
        | Some v -> not (AS.apart v.I.ep.Ep.conn) | None -> True))))
    (ensures D.supported (N.step b (End.kernel keys bs f clock tail ()) w (N.Drive i offered cap))
      (completed pub clock f.End.reader (Reg.leaves (Alias.directory bs)) st (N.Drive i offered cap))) =
  let d = Alias.directory bs in let xs = Reg.leaves d in let rd = f.End.reader in
  let k = End.kernel keys bs f clock tail () in let a = N.Drive i offered cap in
  let log = w.N.public_log in
  let Some c = w.N.at i in
  let nn = min offered (B.length c.N.pending) in let input = B.take nn c.N.pending in
  let work = min b.N.per_drive w.N.work_left in
  let law = k.N.drive c.N.side c.N.local w.N.rng input cap work in
  assert (B.length input == nn);
  let enters (#r:N.role) (#av #cp:nat) (q:N.quantum Ep.local r av cp) : prop =
    entered pub clock rd xs w st i c a (N.Output q.N.emitted q.N.outcome) in
  if c.N.side <> N.Server || Some? (St.lookup i st) then (
    D.supported_all law anything;
    through pub clock rd xs b k w st i c offered cap anything)
  else (
    assert (present pub clock rd xs w st i);
    R.ingress_exact pub clock rd xs i log;
    let pre,img = R.replay pub clock rd xs i log in
    match pre,img with
    | Some v,_ ->
      assert (I.agrees (I.replay pub clock rd i log) (w.N.at i));
      Live.replay_shape pub clock rd d i log;
      ingressed keys bs f clock tail () i v offered cap w.N.rng work;
      let p = landed pub clock rd xs i v offered cap #c.N.side #nn in
      assert (D.supported law p);
      through pub clock rd xs b k w st i c offered cap p
    | None,Some v ->
      if R.Finished? v.R.stage then (
        assert (First.agrees TB.limit (Some v) (Some c));
        assert_norm (First.verify_table TB.limit);
        assert (First.install_stage TB.limit v);
        assert (First.producing TB.limit c.N.local v);
        First.registered pub clock rd xs i log;
        Reg.registered d v.R.chain; I.bound bs v.R.chain;
        let Some cred = Server.by_leaf bs v.R.chain in
        End.production keys bs f clock tail () b w i c cred offered cap;
        let src = Server.source keys cred c.N.local.Ep.conn.CS.cs_model.CS.model_config in
        let q = Ep.server_finished_write src c.N.local nn cap in
        Tl.begun src v.R.alg v.R.ticks c.N.local nn cap v.R.saved;
        let r = N.Output q.N.emitted q.N.outcome in
        assert (Tl.replay pub clock rd xs i ((a,r)::log) == Tl.update i (Some v) (Tl.replay pub clock rd xs i log) a r);
        answer pub clock rd xs w st i c offered cap work q)
      else (
        First.progress keys bs f clock tail () w i c w.N.rng input cap work;
        assert_norm (First.verify_table TB.limit);
        let one (q:N.quantum Ep.local c.N.side nn cap) : Lemma (requires First.advancing TB.limit (Some v) q)
          (ensures q.N.outcome == N.Running ==> enters q) =
          let r = N.Output q.N.emitted q.N.outcome in
          assert (snd (R.replay pub clock rd xs i ((a,r)::log)) == R.update xs i None (Some v) a r) in
        FStar.Classical.forall_intro (FStar.Classical.move_requires one);
        assert (D.supported law (First.advancing #c.N.side #nn #cap TB.limit (Some v)));
        through pub clock rd xs b k w st i c offered cap (First.advancing TB.limit (Some v)))
    | None,None ->
      let Some t = Tl.replay pub clock rd xs i log in
      let one (q:N.quantum Ep.local c.N.side nn cap) : Lemma (q.N.outcome == N.Running ==> enters q) =
        let r = N.Output q.N.emitted q.N.outcome in
        assert (Tl.replay pub clock rd xs i ((a,r)::log) == Tl.update i None (Some t) a r) in
      FStar.Classical.forall_intro one;
      D.supported_all law anything;
      through pub clock rd xs b k w st i c offered cap anything)
#pop-options
