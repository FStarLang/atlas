module Atlas.KeySchedule.ActiveAppWriterSign

module R = Atlas.KeySchedule.ActiveAppWriterReplay
module W = Atlas.KeySchedule.ActiveAppProtectedWrite
module F = Atlas.KeySchedule.ActiveAppFlightCache
module C = Atlas.KeySchedule.ActiveAppController
module Walk = Atlas.KeySchedule.ActiveAppCachedWalk
module N = Atlas.KeySchedule.ActiveHandshake
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module Clock = Atlas.KeySchedule.ActiveServerClock
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Server = Atlas.KeySchedule.ActiveServerFlightLaw
module Alias = Atlas.KeySchedule.ActiveAliases
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module Sign = Atlas.KeySchedule.Signing
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module Call = Atlas.KeySchedule.ActiveSigningCall
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Instr = Atlas.KeySchedule.ActiveCredentialProgram
module P = Atlas.KeySchedule.ActivePrefix
module J = Atlas.KeySchedule.ActiveAppNominationJoint
module Plan = Atlas.KeySchedule.ActiveAppFlightPlan
module S = TLS13.Spec.StateMachine
module D = SSProve.Distribution
module O = SSProve.Oracle
module B = TLS13.Bytes
module SZ = FStar.SizeT
module E = SSProve.Stopped
module T = Atlas.KeySchedule.ActiveChronology
module Cut = Atlas.KeySchedule.ActiveCut
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Slots = Atlas.KeySchedule.ActiveAppPeerHistory
module Origin = Atlas.KeySchedule.ActiveAppShareOrigin
module Ledger = Atlas.KeySchedule.ActiveAppStartupLedger
module Quiet = Atlas.KeySchedule.ActiveAppQuiet

let record (v:F.entry) (ticks:pos) (reply:Call.reply) =
  match v.progress,W.signed_message reply ticks with
  | F.Certificate t,Some (W.Verify signature) -> Some {v with progress=F.Signature t signature}
  | _,_ -> None

let observed (j:nat) (s:F.state) (id offered cap:nat) (ticks:pos) (v:F.entry) (reply:Call.reply) : F.state =
  let act = N.Drive id offered cap in let pc = s.base in let slot = record v ticks reply in
  let status = if Some? slot then N.Running else N.Failure in
  {base={pc with log=(act,N.Output B.empty status)::pc.log; rng=pc.rng @ [(32,fst reply)];
    monitor=J.advance_ticket j pc.monitor J.Idle; arrivals=Plan.forget act pc.arrivals}; flights=(id,slot)::s.flights}

let command (#n:nat) (input:Sig.input n) (signer:Sign.functions) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (j:nat) (s:F.state) (id offered cap:nat) (ticks:pos) (v:F.entry) (t:B.bytes{B.length t <= n}) :
  Atlas.KeySchedule.ActiveAppScheduler.code F.state =
  let draw = Instr.signing_draw P.signing_nonces (policy s.base.rng 32) in
  O.sample (D.map (fun nonce -> observed j s id offered cap ticks v (Call.observed signer (input t) nonce)) draw)

let dispatch (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:W.expansions)
  (e:C.setup) (rest:Walk.drive e) : Walk.drive e =
  let xs = Reg.leaves (Alias.directory bs) in let next = R.dispatch pub clock f.reader xs f.protected expand e rest in
  fun s a -> match a with | N.Drive id offered cap ->
    (match snd (R.replay pub clock f.reader xs id s.base.log),F.lookup id s.flights with
     | Some img,Some slot -> (match img.R.stage,slot.F.progress with
       | R.Sign,F.Certificate t ->
         (match Server.by_leaf bs img.R.chain with | Some b -> if B.length t <= n then
           command f.protected.signing (keys.signer b.slot) f.policy e.index s id offered cap img.R.ticks slot t else next s a
          | None -> next s a)
       | _,_ -> next s a)
     | _,_ -> next s a)
   | _ -> next s a

let native (#n:nat) (input:Sig.input n) (src:Auth.source)
  (ep:Ep.local{Sig.selected n src ep}) (ticks:pos{ep.pc == Ep.Server (Clock.Tick ticks)})
  (av cap:nat) (nonce:option Sign.nonce) (alg:TLS13.Crypto.Spec.aead_alg) (expand:Atlas.KeySchedule.ActiveTrafficFinished.expand alg)
  (v:F.entry{v.progress == F.Certificate (F.transcript ep) /\ W.keys_for ep alg v expand}) :
  Lemma (let t = F.transcript ep in let reply = Call.observed src.signer (input t) nonce in
    let q = Sig.sample input src ep ticks av cap nonce in
    q.emitted == B.empty /\ q.draws == [(32,fst reply)] /\ q.milestones == [] /\
    q.attempts == [{N.transcript=t;result=snd reply}] /\
    (match record v ticks reply with | None -> q.outcome == N.Failure | Some slot ->
      q.outcome == N.Running /\ (match slot.F.progress with | F.Signature prior signature ->
        prior == F.transcript q.local' /\ Some signature == snd reply /\
        W.aligned q.local' (W.Verify signature) slot /\ W.keys_for q.local' alg slot expand
        | _ -> False))) =
  W.signing_cursor input src ep ticks av cap nonce alg expand v;
  let t = F.transcript ep in let reply = Call.observed src.signer (input t) nonce in
  let q = Sig.sample input src ep ticks av cap nonce in
  let r = Sig.replay input ep.conn ticks av cap in assert (Atlas.KeySchedule.ActiveBufferedSigner.resume ep r reply == Some q);
  let Some u = Atlas.KeySchedule.ActiveServerSignStep.resume t reply in
  assert (q.local'.conn == Sig.commit input ep.conn u);
  match reply with | true,Some bytes -> if ticks > 1 && B.length bytes <= 4096 then () | _,_ -> ()

let routed (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (ep:Ep.local{not ep.conn.cs_model.model_handshake.hs_certificate_verify_verified})
  (b:Alias.binding keys{Server.route bs ep == Some b})
  (src:Auth.source{src == Server.source keys b ep.conn.cs_model.model_config /\ Sig.selected n src ep})
  (hist:N.rng_history) (input:B.bytes) (cap:nat) (work:pos) :
  Lemma ((End.kernel keys bs f clock tail ()).drive N.Server ep hist input cap work ==
    Sig.issue f.protected.signing src ep (B.length input) cap work (f.policy hist 32)) =
  let k = End.kernel keys bs f clock tail () in
  let other = Atlas.KeySchedule.ActiveNamedOfferLaw.kernel f.profiles (End.after_offer f tail) in
  let sk = Server.kernel keys bs f.protected f.policy other in
  assert (k.drive N.Server ep hist input cap work == sk.drive N.Server ep hist input cap work);
  assert (not (Atlas.KeySchedule.ActiveProductionLaw.selected n ep))

private let retained (ts:Slots.past) (v:F.entry) (ticks:pos) (reply:Call.reply)
  (key:TLS13.Crypto.Spec.x25519_shared_secret) (bit:bool) (db:TLS.Components.state{F.tracked ts v key bit db}) :
  Lemma (match record v ticks reply with | None -> True | Some u -> F.tracked ts u key bit db) =
  match v.progress,W.signed_message reply ticks with | F.Certificate _,Some (W.Verify _) | _,_ -> ()

private let vouched_record (ts:Slots.past) (db:TLS.Components.state) (v:F.entry) (ticks:pos) (reply:Call.reply) :
  Lemma (requires F.vouched ts db v) (ensures (match record v ticks reply with | None -> True | Some u -> F.vouched ts db u)) =
  match v.progress,W.signed_message reply ticks with
  | F.Certificate c,Some (W.Verify signature) -> F.vouched_progress ts db v (F.Signature c signature)
  | _,_ -> ()

private let frame (p:TLS.Crypto.primitives) (ts:Slots.past) (t:Cut.tick S.connection_state{Origin.issued t == None})
  (xs:F.cache) (id:N.sid) (v:F.entry{F.lookup id xs == Some v}) (ticks:pos) (reply:Call.reply)
  (db:TLS.Components.state{Atlas.KeySchedule.ActiveSharedSchedule.valid p db /\ F.sound ts xs db}) :
  Lemma (F.sound (t::ts) ((id,record v ticks reply)::xs) db) =
  TLS.StateExtension.reflexive db;
  let ys = (id,record v ticks reply)::xs in
  F.sound_advance p ts t xs db db; F.sound_entry (t::ts) xs db id;
  vouched_record (t::ts) db v ticks reply;
  F.archive_cons (t::ts) xs db id (record v ticks reply); F.archive_sound (t::ts) ys db

let successor (e:C.setup) (z:F.aligned e)
  (id offered cap:nat{let w = (fst (fst z)).world in cap <= w.output_left /\ w.work_left > 0})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server})
  (ticks:pos{c.local.pc == Ep.Server (Clock.Tick ticks)}) (v:F.entry{F.lookup id (snd z) == Some v})
  (reply:Call.reply)
  (q:N.quantum Ep.local N.Server (min offered (B.length c.pending)) cap{
    q.draws == [(32,fst reply)] /\ q.milestones == [] /\ q.emitted == B.empty /\
    q.outcome == (if Some? (record v ticks reply) then N.Running else N.Failure)}) :
  Tot (u:F.aligned e{let st = fst (fst z) in let a = N.Drive id offered cap in
    T.drive_result e.kernel st id c (min offered (B.length c.pending)) cap (min e.limits.per_drive st.world.work_left) a q ==
      D.Return (fst (fst u)) /\ snd (fst u) == snd (fst z) /\
    F.control e u == observed e.index (F.control e z) id offered cap ticks v reply}) =
  let st,db = fst z in let w = st.world in let act = N.Drive id offered cap in let xs = snd z in
  let av = min offered (B.length c.pending) in let work = min e.limits.per_drive w.work_left in
  let input = B.take av c.pending in let tick = Cut.Ran id c input cap work q in
  let next = T.driven e.kernel st id c av cap work act q in
  let ts = Proj.trace Ep.project st.past in let t = Proj.tick Ep.project tick in
  Quiet.drive_counters e.index e.limits e.kernel st (Quiet.replay e.limits w.public_log) id c offered cap q;
  TLS.StateExtension.reflexive db; Ledger.grow st next tick db db;
  assert (Origin.issued t == None); Slots.offer_step e.dh ts t db db;
  assert (Proj.trace Ep.project next.past == t::ts);
  assert (Plan.entry tick == None /\ Ledger.offer_at tick == None);
  assert (Plan.journal_at next.past == (id,None)::(F.control e z).base.arrivals);
  frame e.pr ts t xs id v ticks reply db;
  (next,db),(id,record v ticks reply)::xs

module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw
module Bounds = TLS13.Impl.ConnectionState.Bounds

let sign_entry (n:nat) (src:Auth.source) (ep:Ep.local) =
  let h = ep.conn.cs_model.model_handshake in let w = ep.conn.cs_model.model_record.record_write in
  Sig.selected n src ep /\ Some? h.hs_keys.ks_client_handshake_traffic /\ Some? h.hs_keys.ks_server_handshake_traffic /\
  (match h.hs_encrypted_extensions with | Some [] -> True | _ -> False) /\ not h.hs_certificate_verify_verified /\
  w.seq == 2 /\ w.epoch == TLS13.Record.Spec.Handshake /\
  (match w.key,w.static_iv with | Some k,Some iv -> B.length k == TLS13.Crypto.Spec.aead_key_len w.alg /\ B.length iv == 12
   | _,_ -> False) /\
  (match ep.conn.cs_model.model_config.config_server with | Some cfg ->
    B.length cfg.S.server_certificate_chain <= Bounds.max_server_certificate_chain_len | None -> False)

let certificate (#n:nat) (f:Server.tools n) (src:Auth.source)
  (ep:Ep.local{Cert.selected ep /\ Ep.synchronized ep /\ ep.conn.cs_model.model_config == src.cfg /\
    TLS13.Impl.Server.Types.server_end_to_end_invariant ep.conn /\ Cert.signing_selection src ep /\
    (Some?.v src.cfg.config_server).S.server_credential_identity == src.cred.identity}) (av cap:nat) :
  Lemma (let q = Cert.issue f.certificate ep av cap in
    q.outcome == N.Running /\ B.length (F.transcript q.local') <= n ==> sign_entry n src q.local') =
  Sig.after_certificate n f.certificate src ep av cap;
  let w = ep.conn.cs_model.model_record.record_write in let Some k = w.key in let Some iv = w.static_iv in
  let Some cfg = src.cfg.config_server in let c = cfg.S.server_certificate_chain in
  let cert,body,wire = f.certificate w.alg k iv c in
  assert ((Cert.issue f.certificate ep av cap).local'.conn == Cert.sent ep.conn c cert body wire)

let verify_address (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (f:End.parameters pub time n)
  (clock:SZ.t) (xs:list Reg.leaf) (s:F.state) (j id offered cap av:nat)
  (img:R.image{R.replay pub clock f.reader xs id s.base.log == (None,Some img) /\ img.stage == R.Sign})
  (src:Auth.source) (ep:Ep.local{sign_entry n src ep /\ ep.pc == Ep.Server (Clock.Tick img.ticks)})
  (slot:F.entry{F.lookup id s.flights == Some slot /\ slot.progress == F.Certificate (F.transcript ep) /\
    B.length slot.transcript <= n}) (expand:W.expansions{W.keys_for ep img.alg slot (expand img.alg)})
  (nonce:option Sign.nonce) :
  Lemma (let t = F.transcript ep in let reply = Call.observed src.signer (f.protected.signing t) nonce in
    let s' = observed j s id offered cap img.ticks slot reply in
    let q = Sig.sample f.protected.signing src ep img.ticks av cap nonce in
    match record slot img.ticks reply with | None -> R.locate pub clock f.reader xs n s' id == None /\ q.outcome == N.Failure
    | Some slot' -> match slot'.F.progress with | F.Signature prior signature ->
      q.outcome == N.Running /\ Some signature == snd reply /\ F.lookup id s'.flights == Some slot' /\
      W.keys_for q.local' img.alg slot' (expand img.alg) /\ W.aligned q.local' (W.Verify signature) slot' /\
      (B.length prior + 8 + B.length signature <= Bounds.max_transcript_len ==>
        W.selected q.local' (W.Verify signature) /\
        (if img.ticks > 1 then R.locate pub clock f.reader xs n s' id ==
          Some {W.alg=img.alg;ticks=img.ticks-1;msg=W.Verify signature} else False))
      | _ -> False) =
  let t = F.transcript ep in let reply = Call.observed src.signer (f.protected.signing t) nonce in
  native f.protected.signing src ep img.ticks av cap nonce img.alg (expand img.alg) slot;
  W.signing_cursor f.protected.signing src ep img.ticks av cap nonce img.alg (expand img.alg) slot;
  CV.after_signing f.protected.signing src ep img.ticks av cap nonce;
  if Some? (record slot img.ticks reply) then (
    R.next_replay pub clock f.reader xs id s.base.log img offered cap B.empty [];
    let Some (W.Verify bytes) = W.signed_message reply img.ticks in
    let next = observed j s id offered cap img.ticks slot reply in
    assert (R.replay pub clock f.reader xs id next.base.log == (None,Some {img with stage=R.Verify;ticks=img.ticks-1})))

open FStar.Real
module DB = TLS.Components
module BS = Atlas.KeySchedule.ActiveBufferedSigner

let sample_law (#a #q #s #r #b:Type0) (draw:D.dist a) (emit:a -> q) (finish:q -> D.dist s)
  (tag:a -> b) (left:b -> s) (right:b -> r) (apart:b -> bool) (answer:a -> r)
  (native:D.dist s{native == D.bind (D.map emit draw) finish})
  (core:D.dist r{forall score. D.expect core score == D.expect draw (fun x -> score (answer x))})
  (_:unit{forall x. finish (emit x) == D.Return (left (tag x)) /\ right (tag x) == answer x /\ not (apart (tag x))}) :
  Tot (d:D.dist b{(forall l. D.expect d (fun b -> l (left b)) == D.expect native l) /\
    (forall r. D.expect d (fun b -> r (right b)) == D.expect core r) /\ D.probability d apart == 0.0R}) =
  let d = D.map tag draw in
  let one (score:s -> Tot real) : Lemma (D.expect d (fun b -> score (left b)) == D.expect native score) =
    D.expect_bind (D.map emit draw) finish score; D.expect_map draw emit (fun q -> D.expect (finish q) score);
    D.expect_map_as draw tag (fun b -> score (left b)) (fun x -> D.expect (finish (emit x)) score) in
  let two (score:r -> Tot real) : Lemma (D.expect d (fun b -> score (right b)) == D.expect core score) =
    D.expect_map_as draw tag (fun b -> score (right b)) (fun x -> score (answer x)) in
  FStar.Classical.forall_intro one; FStar.Classical.forall_intro two;
  D.expect_map_as draw tag (D.indicator apart) (fun _ -> 0.0R); Atlas.KeySchedule.EntropyFactor.constant draw 0.0R; d

let score (#n:nat) (input:Sig.input n) (signer:Sign.functions) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (e:C.setup) (s:F.state) (id offered cap:nat) (ticks:pos) (v:F.entry) (t:B.bytes{B.length t <= n})
  (db:DB.state) (test:E.result (F.state & DB.state) -> Tot real) :
  Lemma (let draws = Instr.signing_draw P.signing_nonces (policy s.base.rng 32) in
    D.expect (E.run (command input signer policy e.index s id offered cap ticks v t) (C.step e) db) test ==
    D.expect draws (fun nonce -> test (E.Normal (observed e.index s id offered cap ticks v (Call.observed signer (input t) nonce),db)))) =
  [@@FStar.Attributes.inline_let_vc] let draws = Instr.signing_draw P.signing_nonces (policy s.base.rng 32) in
  [@@FStar.Attributes.inline_let_vc] let save nonce = observed e.index s id offered cap ticks v (Call.observed signer (input t) nonce) in
  assert (command input signer policy e.index s id offered cap ticks v t == O.sample (D.map save draws)) by (FStar.Tactics.trefl ());
  E.run_sample (D.map save draws) (C.step e) db test;
  D.expect_map draws save (fun s -> test (E.Normal (s,db)))

private let prefix_length (b:B.bytes) (n:nat{n <= B.length b}) : Lemma (B.length (B.take n b) == n) = ()

private let rec sample_live (e:C.setup) (db:DB.state{C.checked e.pr C.start db}) (d:D.dist F.state) :
  Lemma (ensures D.supported (E.run (O.sample d) (C.step e) db)
    (Atlas.KeySchedule.ActiveAppScheduler.live (Walk.inv e))) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> sample_live e db l; sample_live e db r | _ -> ()

let command_normal (#n:nat) (input:Sig.input n) (signer:Sign.functions) (policy:Atlas.KeySchedule.RandomTrace.failure_policy)
  (e:C.setup) (s:F.state) (id offered cap:nat) (ticks:pos) (v:F.entry) (t:B.bytes{B.length t <= n})
  (db:DB.state{Walk.inv e s db}) :
  Lemma (Walk.normal e (command input signer policy e.index s id offered cap ticks v t) db) =
  [@@FStar.Attributes.inline_let_vc] let w = policy s.base.rng 32 in
  P.signing_nonces_normalized ();
  D.expect_map_as #Sign.nonce #(option Sign.nonce) P.signing_nonces (fun x -> Some x) (fun _ -> 1.0R) (fun _ -> 1.0R);
  assert (D.mass (Instr.signing_draw P.signing_nonces w) == 1.0R);
  score input signer policy e s id offered cap ticks v t db (fun _ -> 1.0R);
  [@@FStar.Attributes.inline_let_vc] let save nonce = observed e.index s id offered cap ticks v (Call.observed signer (input t) nonce) in
  [@@FStar.Attributes.inline_let_vc] let cmd = command input signer policy e.index s id offered cap ticks v t in
  assert (cmd == O.sample (D.map save (Instr.signing_draw P.signing_nonces w))) by (FStar.Tactics.trefl ());
  sample_live e db (D.map save (Instr.signing_draw P.signing_nonces w));
  assert (D.mass #(E.result (F.state & DB.state)) (E.run cmd (C.step e) db) == 1.0R)

let normal (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (expand:W.expansions)
  (e:C.setup) (rest:Walk.drive e) (rest_normal:Walk.normalized e rest) :
  Walk.normalized e (dispatch keys bs f clock expand e rest) =
  let xs = Reg.leaves (Alias.directory bs) in let next = R.normal pub clock f.reader xs f.protected expand e rest rest_normal in
  fun s a db -> match a with | N.Drive id offered cap ->
    (match snd (R.replay pub clock f.reader xs id s.base.log),F.lookup id s.flights with
     | Some img,Some slot -> (match img.R.stage,slot.F.progress with
       | R.Sign,F.Certificate t -> (match Server.by_leaf bs img.R.chain with | Some b ->
         if B.length t <= n then command_normal f.protected.signing (keys.signer b.slot) f.policy e s id offered cap img.R.ticks slot t db
         else next s a db | None -> next s a db)
       | _,_ -> next s a db)
     | _,_ -> next s a db)
    | _ -> next s a db

private let buffered_map (#n:nat) (input:Sig.input n) (src:Auth.source) (ep:Ep.local{Sig.selected n src ep})
  (ticks:pos{ep.pc == Ep.Server (Clock.Tick ticks)}) (av cap:nat) (work:pos) (weight:D.weight) :
  Lemma (Sig.issue input src ep av cap work weight ==
    D.map (Sig.run input src ep ticks av cap) (Instr.signing_draw P.signing_nonces weight)) =
  let draws = Instr.signing_draw P.signing_nonces weight in let emit = Sig.run input src ep ticks av cap in
  D.bind_ext draws (fun v -> D.Return (emit v)) (fun v -> D.Return (Sig.run input src ep ticks av cap v));
  let d = Sig.law input src ep ticks av cap weight in assert (d == D.map emit draws);
  assert (Sig.issue input src ep av cap work weight == d)

private let carrier (av cap:nat) (d:D.dist (option Sign.nonce)) (emit:option Sign.nonce -> BS.result av cap) :
  Lemma (D.map #(option Sign.nonce) #(BS.result av cap) emit d ==
    D.map #(option Sign.nonce) #(N.quantum Ep.local N.Server av cap) emit d) =
  assert (D.map #(option Sign.nonce) #(BS.result av cap) emit d ==
    D.map #(option Sign.nonce) #(N.quantum Ep.local N.Server av cap) emit d) by (FStar.Tactics.trefl ())

let issue_map (#n:nat) (input:Sig.input n) (src:Auth.source) (ep:Ep.local{Sig.selected n src ep})
  (ticks:pos{ep.pc == Ep.Server (Clock.Tick ticks)}) (av cap:nat) (work:pos) (weight:D.weight) :
  Lemma ((Sig.issue input src ep av cap work weight <: D.dist (N.quantum Ep.local N.Server av cap)) ==
    D.map #(option Sign.nonce) #(N.quantum Ep.local N.Server av cap) (Sig.run input src ep ticks av cap) (Instr.signing_draw P.signing_nonces weight)) =
  buffered_map input src ep ticks av cap work weight;
  carrier av cap (Instr.signing_draw P.signing_nonces weight) (Sig.run input src ep ticks av cap)

private let change (#a #b:Type0) (native actual:D.dist a{native == actual}) (finish:a -> D.dist b)
  (step:D.dist b{step == D.bind native finish}) : Lemma (step == D.bind actual finish) = ()

#push-options "--z3rlimit 40"
let law (#pub:N.public_setup) (#time:SZ.t) (#n:nat) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time n) (clock:SZ.t) (tail:N.kernel Ep.local)
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (e:C.setup{e.kernel == End.kernel keys bs f clock tail ()})
  (z:F.aligned e) (expand:W.expansions) (rest:Walk.drive e)
  (id offered cap:nat{Walk.enabled e (F.control e z) (N.Drive id offered cap)})
  (img:R.image{img.stage == R.Sign /\ snd (R.replay pub clock f.reader (Reg.leaves (Alias.directory bs)) id (F.control e z).base.log) == Some img})
  (c:N.cell Ep.local{(fst (fst z)).world.at id == Some c /\ c.live /\ c.side == N.Server /\ c.local.pc == Ep.Server (Clock.Tick img.ticks)})
  (b:Alias.binding keys{Server.by_leaf bs img.chain == Some b /\ Server.route bs c.local == Some b})
  (src:Auth.source{src == Server.source keys b c.local.conn.cs_model.model_config /\ sign_entry n src c.local})
  (v:F.entry{F.lookup id (snd z) == Some v /\ v.progress == F.Certificate (F.transcript c.local) /\
    W.keys_for c.local img.alg v (expand img.alg)}) :
  Tot (d:D.dist (Walk.branch e){let st,db = fst z in let act = N.Drive id offered cap in
    let cmd = dispatch keys bs f clock expand e rest (F.control e z) act in
    (forall l. D.expect d (fun b -> l (fst (Walk.boundary e b))) == D.expect (T.step e.limits e.kernel st act) l) /\
    (forall r. D.expect d (fun b -> r (snd (Walk.boundary e b))) == D.expect (E.run cmd (C.step e) db) r) /\
    D.probability d Inr? == 0.0R}) =
  let st,db = fst z in let w = st.world in let s = F.control e z in let act = N.Drive id offered cap in
  Quiet.decide e.limits e.kernel w (Quiet.replay e.limits w.public_log) act;
  let ep = c.local in let t = F.transcript ep in let av = min offered (B.length c.pending) in let work = min e.limits.per_drive w.work_left in
  let input = B.take av c.pending in prefix_length c.pending av;
  [@@FStar.Attributes.inline_let_vc] let sign = f.protected.signing in
  [@@FStar.Attributes.inline_let_vc] let weight = f.policy w.rng 32 in
  [@@FStar.Attributes.inline_let_vc] let draw = Instr.signing_draw P.signing_nonces weight in
  routed keys bs f clock tail () ep b src w.rng input cap work;
  [@@FStar.Attributes.inline_let_vc] let emit = Sig.run sign src ep img.ticks av cap in
  [@@FStar.Attributes.inline_let_vc] let finish = T.drive_result e.kernel st id c av cap work act in
  issue_map sign src ep img.ticks av cap work weight;
  let base:D.dist (N.quantum Ep.local N.Server av cap) = e.kernel.drive c.side ep w.rng input cap work in
  let mapped:D.dist (N.quantum Ep.local N.Server av cap) = D.map #(option Sign.nonce) #(N.quantum Ep.local N.Server av cap) emit draw in
  calc (==) {
    (base <: D.dist (N.quantum Ep.local N.Server av cap));
    == {} (e.kernel.drive N.Server ep w.rng input cap work <: D.dist (N.quantum Ep.local N.Server av cap));
    == {} (Sig.issue sign src ep (B.length input) cap work weight <: D.dist (N.quantum Ep.local N.Server av cap));
    == {} (Sig.issue sign src ep av cap work weight <: D.dist (N.quantum Ep.local N.Server av cap));
    == {} mapped;
  };
  T.driven_step e.limits e.kernel st id offered cap c;
  let native_dist = T.step e.limits e.kernel st act in
  change #(N.quantum Ep.local N.Server av cap) #(T.state Ep.local) base mapped finish native_dist;
  let cmd = command sign src.signer f.policy e.index s id offered cap img.ticks v t in
  assert (dispatch keys bs f clock expand e rest s act == cmd);
  [@@FStar.Attributes.inline_let_vc] let answer nonce : E.result (F.state & DB.state) =
    E.Normal (observed e.index s id offered cap img.ticks v (Call.observed src.signer (sign t) nonce),db) in
  let tag (nonce:option Sign.nonce) : b:Walk.branch e{let bnd = Walk.boundary e b in
    finish (emit nonce) == D.Return (fst bnd) /\ snd bnd == answer nonce /\ Inl? b} =
    native sign src ep img.ticks av cap nonce img.alg (expand img.alg) v;
    let reply = Call.observed src.signer (sign t) nonce in let q = Sig.sample sign src ep img.ticks av cap nonce in
    let u = successor e z id offered cap c img.ticks v reply q in Inl u in
  let right (test:E.result (F.state & DB.state) -> Tot real) :
    Lemma (D.expect (E.run cmd (C.step e) db) test == D.expect draw (fun x -> test (answer x))) =
    score sign src.signer f.policy e s id offered cap img.ticks v t db test in
  FStar.Classical.forall_intro right;
  sample_law #(option Sign.nonce) #(N.quantum Ep.local N.Server av cap) #(T.state Ep.local) #(E.result (F.state & DB.state)) #(Walk.branch e)
    draw emit finish tag (fun b -> fst (Walk.boundary e b)) (fun b -> snd (Walk.boundary e b)) Inr? answer native_dist (E.run cmd (C.step e) db) ()
#pop-options
