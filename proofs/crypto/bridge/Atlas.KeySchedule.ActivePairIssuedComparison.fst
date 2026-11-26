module Atlas.KeySchedule.ActivePairIssuedComparison

open FStar.Real
module A = Atlas.KeySchedule.ActivePairInstalledInduction
module P = Atlas.KeySchedule.ActivePairPendingKeys
module Proof = Atlas.KeySchedule.ActivePairPendingWriter
module K = Atlas.KeySchedule.ActivePairInstalledKernel
module J = Atlas.KeySchedule.ActivePairJointState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module F = TLS.OutputFunctionality
module Rep = Atlas.KeySchedule.ActivePairControllerReplay
module Mac = Atlas.KeySchedule.ActiveFinished
module Tr = Atlas.KeySchedule.ActiveTrafficFinished
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module H = Atlas.KeySchedule.ActivePairHelloGame
module Enc = Atlas.KeySchedule.Encoding
module Nodes = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module HK = Atlas.KeySchedule.ActivePairHandshakeKeys
module SK = Atlas.KeySchedule.ActivePairServerInstall
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module Prefix = Atlas.KeySchedule.ActivePairOfferWait
module Mix = Atlas.KeySchedule.ActiveMixedRefresh
module Hdr = Atlas.KeySchedule.ActivePairHello
module Bnd = Atlas.KeySchedule.ActivePairFlightBoundary
module Trace = Atlas.KeySchedule.ActiveTraceProjection
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Domain = Atlas.KeySchedule.ActivePairContinuationDomain
module Pos = Atlas.KeySchedule.ActivePairPositions
module B = TLS13.Bytes
module Refresh = Atlas.KeySchedule.ActivePairRefresh
module Mid = Atlas.KeySchedule.ActivePairOnlineEntryScore
module G = Atlas.KeySchedule.ActivePairControllerGame
module Core = Atlas.KeySchedule.ActivePairControllerFinished
module Select = Atlas.KeySchedule.ActivePairAdaptiveSelection
module D = SSProve.Distribution
module I = Atlas.KeySchedule.ActivePairInterleaving
module Frame = Atlas.KeySchedule.ActivePairRefreshEntry
module Fuel = Atlas.KeySchedule.ActivePairRoundFuel
module L = FStar.List.Tot
module SZ = FStar.SizeT
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module Frag = Atlas.KeySchedule.ActiveFragment
module Sib = Atlas.KeySchedule.ActiveSiblingRecords
module In = Atlas.KeySchedule.ActiveClientIngress
module Score = Atlas.KeySchedule.ActivePairPendingScore
module Online = Atlas.KeySchedule.ActivePairOnlineFlight
module Handle = Atlas.KeySchedule.ActiveFinishedInstall
module Run = Atlas.KeySchedule.ActiveTargetInteraction
module ServerDomain = Atlas.KeySchedule.ActivePairServerDomain
module CutName = Atlas.KeySchedule.ActivePairCutName

let dispatches (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (f:X.functions{X.realizes f}) (fuel:nat) =
  U.dispatch g.profile x.k /\ K.agrees x y.tools /\ Frag.parses 16640 x.tools.parser /\
  (forall seq. seq <= x.b.actions ==> x.tools.opener seq == Sib.open_record g.alg seq In.capacity) /\
  (forall r rd w seen st o c. r < fuel /\ A.case_at x r rd w seen st g.client o c ==> (exists v. A.dispatches x st o c v)) /\
  (forall r rd w seen st o c. r < fuel /\ A.case_at x r rd w seen st g.server o c ==> (exists i. K.dispatches x y.tools st o c i)) /\
  (forall r pc rd w seen st o c. r < fuel /\ Setup.Keys? pc /\ P.case_at x r pc rd w seen st g.client o c ==>
    (exists hist net. P.dispatch x f st o c hist net)) /\
  (forall r (pc:Score.pending) rd w seen st o c. r < fuel /\ P.case_at x r pc rd w seen st g.server o c ==>
    (exists i. K.dispatches x y.tools st o c i))

let all (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (f:X.functions{X.realizes f})
  (sk peer:C.x25519_private{P.material g f sk peer}) (hs:CS.handshake_state{P.checkpoint g hs}) (remaining:nat) :
  Lemma (requires dispatches x y f remaining /\ x.start.start_client_key_share_public == f.public sk /\
    x.start.start_client_key_share_private == Some sk /\ x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width
      y.plan (SZ.v g.profile.other) y.tools.decoder y.tools.builder y.nodes y.kc)
    (ensures forall (r:nat{r < remaining}). P.selected x y r) =
  introduce forall (r:nat{r < remaining}). P.selected x y r with (Proof.comparison x y f sk peer hs r)

private let entrance (#g:J.issued) (#db:Type0) (x:A.context g db) (y:P.online g) (st:T.state E.local{st.world.work_left > 0 /\
  L.length st.past == x.j /\ Peer.owner g.client x.i (Trace.trace E.project st.past)})
  (cell:Refresh.cell st g.server) (o:nat) (c:nat{c <= st.world.output_left}) (remaining:nat)
  (ep:Mix.endpoint g.src y.plan.ticks{ep == cell.local /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (draw:B.bytes_of_len 128) (turns:pos{Fuel.reader remaining <= turns}) :
  Lemma (requires (let n = min o (B.length cell.pending) in let q = Mix.issue g.src y.plan.ticks ep n c (Some draw) in
    let post = T.driven x.k st g.server cell n c (min x.b.per_drive st.world.work_left) (N.Drive g.server o c) q in
    y.out == H.native g.src y.plan.ticks ep n c (Some draw) /\ not (Setup.Closed? (Setup.initial y.out y.prior)) /\
    y.plan.cut == I.DriveAt (Frame.shadow g.client g.server x.blank st.world) g.server o c remaining /\
    P.valid x (Setup.initial y.out y.prior) (Prefix.prior g.profile.cfg y.prior) (Bnd.after_hello y.plan.ticks y.out) [] post /\
    L.length post.past+remaining <= x.b.actions /\ (forall (r:nat{r < remaining}). P.selected x y r)))
    (ensures (match P.wraps x y with | None -> False | Some flight ->
      let n = min o (B.length cell.pending) in
      Refresh.after x.b x.k x.adv remaining x.hash x.i x.j g.server o c st cell (Mix.issue g.src y.plan.ticks ep n c (Some draw)) <=.
        Atlas.KeySchedule.ActiveFinishedRouter.run (Run.run (flight.choose y.out y.nodes) x.hash x.key x.iv turns (flight.start y.out y.nodes y.kc))
          x.handler x.store (x.mac x.fin) [])) =
  let p = g.profile in let n = min o (B.length cell.pending) in let q = Mix.issue g.src y.plan.ticks ep n c (Some draw) in
  let post = T.driven x.k st g.server cell n c (min x.b.per_drive st.world.work_left) (N.Drive g.server o c) q in
  Proof.entry x y remaining turns post;
  assert (P.wraps x y == Online.finish g.client x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.prior
    y.plan (SZ.v p.other) y.tools.decoder y.tools.builder x.tools);
  Mid.entry g.client g.server x.blank x.b x.k x.adv (SZ.v p.network) p.ser p.clear p.cfg p.width y.prior x.i x.j
    st cell o c remaining g.src y.plan ep (Some draw) (SZ.v p.other) y.tools.decoder y.tools.builder x.tools y.out
    y.nodes y.kc x.hash x.key x.iv turns x.handler x.store (x.mac x.fin) []

let leaf (#g:J.issued) (x:A.context g F.state) (y:P.online g)
  (st:T.state E.local{Domain.ready x.k st /\ L.length st.past == x.j /\ st.world.work_left > 0 /\
    Pos.start g.client x.i (Trace.trace E.project st.past) == Some x.start /\ Peer.owner g.client x.i (Trace.trace E.project st.past)})
  (cell:Refresh.cell st g.server) (o:nat) (c:nat{c <= st.world.output_left}) (remaining:nat)
  (ep:Mix.endpoint g.src y.plan.ticks{ep == cell.local /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (draw:B.bytes_of_len 128) (pr:TLS.Crypto.primitives) (f:X.functions{X.realizes f}) (parse:TLS.Check.transcript)
  (sk:C.x25519_private{Hdr.classical ep.conn sk /\ x.start.start_client_key_share_public == f.public sk /\
    x.start.start_client_key_share_private == Some sk}) (turns:pos{Fuel.reader remaining <= turns})
  (expand:Tr.expand g.alg{forall s l. expand s l == Tr.native g.alg s l}) :
  Lemma (requires (let n = min o (B.length cell.pending) in let q = Mix.issue g.src y.plan.ticks ep n c (Some draw) in
    let post = T.driven x.k st g.server cell n c (min x.b.per_drive st.world.work_left) (N.Drive g.server o c) q in
    y.out == H.native g.src y.plan.ticks ep n c (Some draw) /\ not (Setup.Closed? (Setup.initial y.out y.prior)) /\
    y.plan.cut == I.DriveAt (Frame.shadow g.client g.server x.blank st.world) g.server o c remaining /\
    g.alg == CS.aead_alg_of_cipher_suite (Hdr.header_of ep.conn).suite /\ L.length st.past+1+remaining <= x.b.actions /\
    J.joint g (Some (Setup.initial y.out y.prior)) (Prefix.prior g.profile.cfg y.prior) (Bnd.after_hello y.plan.ticks y.out) post /\
    (let u = DH.encode (f.public sk) in let v,raw = Some?.v y.out.issued in let args = Enc.from_bytes raw in
     let shared = f.shared sk (f.public (H.exponent draw)) in Some? shared /\ g.handle == Handle.address u v args /\
     (let m = Mat.atlas (Some?.v shared) raw raw in let kc,ks = HK.answers (Nodes.make_nodes u v args args) m in
      g.kc == SK.decode kc /\ g.ks == SK.decode ks /\ y.nodes == Nodes.make_nodes u v args [] /\ y.kc == kc /\
      x.handler == F.step /\ x.store == Rep.recorded y.nodes kc ks)) /\
    dispatches x y f remaining /\ x.other == Online.tail g.client x.blank x.b x.k x.adv g.profile.width y.plan
      (SZ.v g.profile.other) y.tools.decoder y.tools.builder y.nodes y.kc))
    (ensures (match P.wraps x y with | None -> False | Some flight ->
      let n = min o (B.length cell.pending) in let u = DH.encode (f.public sk) in
      Refresh.after x.b x.k x.adv remaining x.hash x.i x.j g.server o c st cell (Mix.issue g.src y.plan.ticks ep n c (Some draw)) <=.
        HK.leaf pr f parse g.src y.plan.ticks ep n c sk (G.resume u (Core.program flight x.hash turns expand x.mac))
          Select.miss (D.indicator Rep.real_bit) (Some draw))) =
  let p = g.profile in let n = min o (B.length cell.pending) in let q = Mix.issue g.src y.plan.ticks ep n c (Some draw) in
  let post = T.driven x.k st g.server cell n c (min x.b.per_drive st.world.work_left) (N.Drive g.server o c) q in
  P.refresh_material g f sk y.plan.ticks ep draw n c;
  Proof.issued_history x y f sk st cell ep o c draw remaining;
  all x y f sk (H.exponent draw) q.local'.conn.cs_model.model_handshake remaining;
  entrance x y st cell o c remaining ep draw turns;
  let u = DH.encode (f.public sk) in let v,raw = Some?.v y.out.issued in let args = Enc.from_bytes raw in
  let m = Mat.atlas (Some?.v (f.shared sk (f.public (H.exponent draw)))) raw raw in
  let kc,ks = HK.answers (Nodes.make_nodes u v args args) m in
  let secret = Atlas.KeySchedule.ClientStartupReceiving.secret m.server_handshake in
  assert (secret == g.ks);
  assert (expand secret Tr.RecordKey == x.key /\ expand secret Tr.RecordIV == x.iv /\ expand secret Tr.Finished == x.fin);
  let Some flight = P.wraps x y in
  assert (y.nodes == Nodes.make_nodes u v args [] /\ y.kc == kc /\ x.handler == F.step /\ x.store == Rep.recorded y.nodes kc ks);
  Core.issued_leaf flight x.hash turns expand x.mac pr f parse g.src y.plan.ticks ep n c sk draw y.out

module Entry = Atlas.KeySchedule.ActivePairJointEntry
module Plan = Atlas.KeySchedule.ActivePairRefreshSelect
module Src = Atlas.KeySchedule.ActiveAuthBranches
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module Tools = Atlas.KeySchedule.ActivePairFlightTools
module Decoder = Atlas.KeySchedule.RecordRead
module Fin = Atlas.KeySchedule.Finished
module Sign = Atlas.KeySchedule.Signing
module RNG = Atlas.KeySchedule.RandomTrace
module Limit = Atlas.KeySchedule.ActiveTranscriptBounds
module SI = Atlas.KeySchedule.ActiveServerInput
module Client = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock
module Sc = Atlas.KeySchedule.ActivePairSimulatorScore

let encoded (nodes:Nodes.nodes) (m:Mat.material) :
  Lemma (let a,_ = HK.answers nodes m in Enc.encode (SK.decode a) == (fst a).TLS.Store.value) =
  let a,_ = HK.answers nodes m in
  assert ((fst a).TLS.Store.value == m.client_handshake);
  assert (L.length m.client_handshake == 256);
  assert (256 % 8 == 0) by (FStar.Tactics.norm [primops]; FStar.Tactics.trefl ());
  assert (L.length m.client_handshake % 8 == 0) by
    (FStar.Tactics.grewrite (quote (L.length m.client_handshake)) (`256); FStar.Tactics.norm [primops]; FStar.Tactics.trefl ());
  Enc.encode_decode m.client_handshake

let configured (#g:J.issued) (x:A.context g F.state) (y:P.online g) (client server:N.sid) (p:U.profile)
  (src:Src.source) (out:H.receipt{Some? out.issued}) (k:N.kernel E.local) (b:N.limits) (i j:nat)
  (a:N.strategy) (start:CS.handshake_start) (blank:E.local) (plan:Plan.plan) (prior:Prefix.local)
  (m:Tools.material) (decoder:Decoder.message_decoder) (builder:Fin.builder) (capacity:nat) (policy:RNG.failure_policy) =
  g.client == client /\ g.server == server /\ g.profile == p /\ g.src == src /\ g.raw == snd (Some?.v out.issued) /\
  x.k == k /\ x.b == b /\ x.i == i /\ x.j == j /\ x.adv == a /\ x.start == start /\ x.blank == blank /\
  y.plan == plan /\ y.prior == prior /\ y.out == out /\ y.tools.chain == m.chain /\ y.tools.decoder == decoder /\ y.tools.builder == builder /\
  K.agrees x y.tools /\ x.tools == Tools.provision g.alg p.cfg capacity b.actions m policy /\
  Frag.parses 16640 x.tools.parser /\ (forall seq. seq <= b.actions ==> x.tools.opener seq == Sib.open_record g.alg seq In.capacity)

let real (client server:N.sid{client <> server}) (blank:E.local) (p:U.profile) (b:N.limits)
  (k:N.kernel E.local{Domain.admissible k})
  (a:N.strategy) (i j:nat{i < j}) (start:CS.handshake_start) (st:T.state E.local{Domain.ready k st /\ L.length st.past == j /\
    st.world.work_left > 0 /\ Pos.start client i (Trace.trace E.project st.past) == Some start /\ Peer.owner client i (Trace.trace E.project st.past)})
  (prior:Prefix.local{U.tracked client p prior st}) (cell:Refresh.cell st server) (o:nat) (c:nat{c <= st.world.output_left})
  (remaining:nat{j+1+remaining <= b.actions}) (src:Src.source)
  (plan:Plan.plan{plan.server == server /\ plan.cut == I.DriveAt (Frame.shadow client server blank st.world) server o c remaining})
  (f:X.functions{X.realizes f}) (sk:C.x25519_private{start.start_client_key_share_public == f.public sk /\
    start.start_client_key_share_private == Some sk})
  (ep:Mix.endpoint src plan.ticks{ep == cell.local /\ Hdr.classical ep.conn sk /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\
    plan.header == Hdr.header_of ep.conn /\ plan.ingress.physical == ep.physical /\ plan.ingress.ahead == ep.ahead})
  (draw:B.bytes_of_len 128) (out:H.receipt{out == H.native src plan.ticks ep (min o (B.length cell.pending)) c (Some draw) /\
    Some? out.issued /\ not (Setup.Closed? (Setup.initial out prior))})
  (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac})
  (turns:pos{Fuel.reader remaining <= turns}) (expand:Tr.expand (CS.aead_alg_of_cipher_suite plan.header.suite){
    forall s l. expand s l == Tr.native (CS.aead_alg_of_cipher_suite plan.header.suite) s l})
  (decoder:Decoder.message_decoder{Decoder.message_realizes SI.capacity (CS.aead_alg_of_cipher_suite plan.header.suite) 0 decoder})
  (builder:Fin.builder{Fin.realizes Limit.limit builder}) (capacity:nat) (policy:RNG.failure_policy)
  (m:Tools.material{Sign.concrete m.server.identity m.server.scalar == src.signer /\
    (match src.cfg.config_server with | None -> False | Some cfg -> cfg.server_certificate_chain == m.chain)}) :
  Lemma (requires U.dispatch p k /\
    (forall (g:J.issued) (x:A.context g F.state) (y:P.online g).
      configured x y client server p src out k b i j a start blank plan prior m decoder builder capacity policy ==>
      dispatches x y f remaining))
    (ensures (let alg = CS.aead_alg_of_cipher_suite plan.header.suite in
      match Online.finish client blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior plan (SZ.v p.other) decoder builder
        (Tools.provision alg p.cfg capacity b.actions m policy) with | None -> False | Some flight ->
      let n = min o (B.length cell.pending) in let u = DH.encode (f.public sk) in
      Refresh.after b k a remaining hash i j server o c st cell (Mix.issue src plan.ticks ep n c (Some draw)) <=.
        HK.leaf pr f parse src plan.ticks ep n c sk (G.resume u (Core.program flight hash turns expand mac))
          Select.miss (D.indicator Rep.real_bit) (Some draw))) =
  let n = Atlas.KeySchedule.ActivePairWriterSteps.offered_length o cell.pending in
  assert (min b.per_drive st.world.work_left >= 0 /\ min b.per_drive st.world.work_left <= st.world.work_left);
  let g = Entry.issue client server p b k st prior cell o c src plan.ticks ep f sk draw out in
  let alg = CS.aead_alg_of_cipher_suite plan.header.suite in
  let v,raw = Some?.v out.issued in let u = DH.encode (f.public sk) in let args = Enc.from_bytes raw in
  let shared = Some?.v (f.shared sk (f.public (H.exponent draw))) in
  let nodes = Nodes.make_nodes u v args [] in let kc,ks = HK.answers (Nodes.make_nodes u v args args) (Mat.atlas shared raw raw) in
  let tools = Tools.provision alg p.cfg capacity b.actions m policy in
  let t:K.tools g = {chain=m.chain;decoder;builder} in let y:P.online g = {tools=t;prior;plan;out;nodes;kc} in
  let other = Online.tail client blank b k a p.width plan (SZ.v p.other) decoder builder nodes kc in
  let x:A.context g F.state = {blank;b;k;adv=a;i;j;start;hash;mac;tools;
    key=Tr.native alg g.ks Tr.RecordKey;iv=Tr.native alg g.ks Tr.RecordIV;fin=Tr.native alg g.ks Tr.Finished;other;
    handler=F.step;store=Rep.recorded nodes kc ks} in
  encoded (Nodes.make_nodes u v args args) (Mat.atlas shared raw raw);
  K.provision x t m capacity policy plan nodes kc;
  assert (g.client == client /\ g.server == server /\ g.profile == p /\ g.src == src /\ g.raw == raw);
  assert (x.k == k /\ x.b == b /\ x.i == i /\ x.j == j /\ x.adv == a /\ x.start == start /\ x.blank == blank);
  assert (y.plan == plan /\ y.prior == prior /\ y.out == out /\ y.tools == t /\ x.tools == tools);
  assert (K.agrees x y.tools /\ Frag.parses 16640 x.tools.parser);
  assert (configured x y client server p src out k b i j a start blank plan prior m decoder builder capacity policy) by
    (FStar.Tactics.norm [delta_only [`%configured]; iota; zeta]; FStar.Tactics.smt ());
  eliminate forall (g':J.issued) (x':A.context g' F.state) (y':P.online g').
    configured x' y' client server p src out k b i j a start blank plan prior m decoder builder capacity policy ==>
      dispatches x' y' f remaining with g x y;
  leaf x y st cell o c remaining ep draw pr f parse sk turns expand

module Draw = Atlas.KeySchedule.ActiveRefreshProgram
module RT = TLS13.Crypto.RandomTrace
module Prim = Atlas.KeySchedule.Primitives
module Transcript = Atlas.KeySchedule.Transcript
module Bounds = TLS13.Impl.ConnectionState.Bounds
module SH = Atlas.KeySchedule.ActiveServerHelloWrite
module Stopped = SSProve.Stopped
module Focus = Atlas.KeySchedule.ActiveFocusedDH
module Ex = Atlas.KeySchedule.DHExecution
module Cursor = Atlas.KeySchedule.ActivePairOfferCursor

let refresh (client server:N.sid{client <> server}) (blank:E.local) (p:U.profile) (b:N.limits)
  (k:N.kernel E.local{Domain.admissible k})
  (a:N.strategy) (i j:nat{i < j}) (start:CS.handshake_start) (st:T.state E.local{Domain.ready k st /\ L.length st.past == j /\
    st.world.work_left > 0 /\ Pos.start client i (Trace.trace E.project st.past) == Some start /\ Peer.owner client i (Trace.trace E.project st.past)})
  (prior:Prefix.local{U.tracked client p prior st /\ (prior.progress == Prefix.Prefix Cursor.Closed ==> Peer.stopped client (Trace.trace E.project st.past))})
  (cell:Refresh.cell st server) (o:nat) (c:nat{c <= st.world.output_left}) (remaining:nat{j+1+remaining <= b.actions}) (src:Src.source)
  (plan:Plan.plan{plan.server == server /\ plan.cut == I.DriveAt (Frame.shadow client server blank st.world) server o c remaining})
  (f:X.functions{X.realizes f}) (sk:C.x25519_private{start.start_client_key_share_public == f.public sk /\ start.start_client_key_share_private == Some sk})
  (ep:Mix.endpoint src plan.ticks{ep == cell.local /\ Hdr.classical ep.conn sk /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\
    plan.header == Hdr.header_of ep.conn /\ plan.ingress.physical == ep.physical /\ plan.ingress.ahead == ep.ahead})
  (pr:TLS.Crypto.primitives{Prim.agrees Bounds.max_transcript_len pr}) (parse:TLS.Check.transcript{Transcript.agrees Bounds.max_transcript_len parse})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (turns:pos{Fuel.reader remaining <= turns})
  (expand:Tr.expand (CS.aead_alg_of_cipher_suite plan.header.suite){forall s l. expand s l == Tr.native (CS.aead_alg_of_cipher_suite plan.header.suite) s l})
  (decoder:Decoder.message_decoder{Decoder.message_realizes SI.capacity (CS.aead_alg_of_cipher_suite plan.header.suite) 0 decoder})
  (builder:Fin.builder{Fin.realizes Limit.limit builder}) (capacity:nat) (policy:RNG.failure_policy)
  (rng:RNG.source) (refresh_policy:RNG.failure_policy{RNG.per_call rng refresh_policy})
  (hist:RT.trace) (run:Draw.draw -> Tot (N.quantum E.local N.Server (min o (B.length cell.pending)) c))
  (m:Tools.material{Sign.concrete m.server.identity m.server.scalar == src.signer /\
    (match src.cfg.config_server with | None -> False | Some cfg -> cfg.server_certificate_chain == m.chain)}) :
  Lemma (requires U.dispatch p k /\ (forall d. run d == Mix.issue src plan.ticks ep (min o (B.length cell.pending)) c d) /\
    (forall (out:H.receipt{Some? out.issued}) (g:J.issued) (x:A.context g F.state) (y:P.online g).
      configured x y client server p src out k b i j a start blank plan prior m decoder builder capacity policy ==> dispatches x y f remaining))
    (ensures (let tools = Tools.provision (CS.aead_alg_of_cipher_suite plan.header.suite) p.cfg capacity b.actions m policy in
      match Online.finish client blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior plan (SZ.v p.other) decoder builder tools with
      | None -> False | Some flight ->
      let u = DH.encode (f.public sk) in let go = G.resume u (Core.program flight hash turns expand mac) in
      let program = HK.turn (Plan.fresh [] 128) (Hdr.builder (Hdr.header_of ep.conn)) (SH.ready ep.conn) (SH.send_room ep.conn) c plan.ticks u go Select.miss in
      flight.weight == plan.weight /\ flight.build == plan.build /\ flight.ready == plan.ready /\ flight.room == plan.room /\
      flight.cap == c /\ flight.fuel == plan.ticks /\
      Refresh.draw_score run rng hist (Refresh.after b k a remaining hash i j server o c st cell) <=.
        D.expect (Stopped.run program (Focus.step pr f parse) (Ex.written f sk TLS.Components.initial)) (D.indicator Rep.real_bit))) =
  let n = Atlas.KeySchedule.ActivePairWriterSteps.offered_length o cell.pending in let u = DH.encode (f.public sk) in
  assert (0 <= min b.per_drive st.world.work_left /\ min b.per_drive st.world.work_left <= st.world.work_left);
  let tools = Tools.provision (CS.aead_alg_of_cipher_suite plan.header.suite) p.cfg capacity b.actions m policy in
  let tail = Online.tail client blank b k a p.width plan (SZ.v p.other) decoder builder in
  let build = Atlas.KeySchedule.ActivePairCheckedMachine.at_issue client server blank b k a (Prefix.prior p.cfg prior) plan.ticks
    plan.weight plan.build plan.ready plan.room p.width tools.parser tools.checks tools.opener tools.writer tail in
  Frame.issue client server blank st.world o c remaining cell build;
  assert (Some? (Atlas.KeySchedule.ActivePairFlightBoundary.issue client plan.server blank plan.cut build));
  assert (Some? (Atlas.KeySchedule.ActivePairCheckedMachine.flight client plan.server blank b k a (Prefix.prior p.cfg prior)
    plan.ticks plan.weight plan.build plan.ready plan.room p.width tools.parser tools.checks tools.opener tools.writer tail plan.cut))
    by (FStar.Tactics.norm [delta_only [`%Atlas.KeySchedule.ActivePairCheckedMachine.flight]; iota; zeta]; FStar.Tactics.smt ());
  assert (Some? (Online.finish client blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior plan (SZ.v p.other) decoder builder tools))
    by (FStar.Tactics.norm [delta_only [`%Online.finish]; iota; zeta]; FStar.Tactics.smt ());
  let Some flight = Online.finish client blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior plan (SZ.v p.other) decoder builder tools in
  let shadow = Frame.shadow client server blank st.world in
  let base = build shadow (Some?.v (shadow.at server)) o c remaining in
  assert (Atlas.KeySchedule.ActivePairCheckedMachine.flight client plan.server blank b k a (Prefix.prior p.cfg prior)
    plan.ticks plan.weight plan.build plan.ready plan.room p.width tools.parser tools.checks tools.opener tools.writer tail plan.cut == Some base)
    by (FStar.Tactics.norm [delta_only [`%Atlas.KeySchedule.ActivePairCheckedMachine.flight]; iota; zeta]; FStar.Tactics.smt ());
  assert (flight == Online.wrap client server blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior base)
    by (FStar.Tactics.norm [delta_only [`%Online.finish]; iota; zeta]; FStar.Tactics.smt ());
  let go = G.resume u (Core.program flight hash turns expand mac) in let test = D.indicator Rep.real_bit in
  let nonnegative z : Lemma (0.0R <=. test z) = if Rep.real_bit z then () else () in
  FStar.Classical.forall_intro nonnegative;
  let one (draw:B.bytes_of_len 128) : Lemma (let out = H.native src plan.ticks ep n c (Some draw) in
    not (Setup.Closed? (Setup.initial out prior)) ==> Refresh.after b k a remaining hash i j server o c st cell (run (Some draw)) <=.
      HK.leaf pr f parse src plan.ticks ep n c sk go Select.miss test (Some draw)) =
    let out = H.native src plan.ticks ep n c (Some draw) in
    if not (Setup.Closed? (Setup.initial out prior)) then (
      (match out.issued with | None -> false_elim () | Some _ -> ());
      real client server blank p b k a i j start st prior cell o c remaining src plan f sk ep draw out pr parse hash mac
        turns expand decoder builder capacity policy m) in
  FStar.Classical.forall_intro one;
  let suffix (material:B.bytes_of_len 128) : Lemma (
    let q = Mix.issue src plan.ticks ep n c (Some material) in
    let post = T.driven k st server cell n c (min b.per_drive st.world.work_left) (N.Drive server o c) q in
    D.supported (T.run b k a remaining post) (Peer.extends_checked post)) =
    let q = Mix.issue src plan.ticks ep n c (Some material) in
    Domain.server b k st server cell o c q;
    Domain.future b k a remaining (T.driven k st server cell n c (min b.per_drive st.world.work_left) (N.Drive server o c) q) in
  FStar.Classical.forall_intro suffix;
  Peer.compare client server i j p prior hash b k a remaining o c st cell src plan.ticks ep pr f parse sk rng refresh_policy hist run go Select.miss test

module Material = Atlas.KeySchedule.ActivePairRefreshMaterial
module Pair = Atlas.KeySchedule.ActivePairCut

let flight_score (#s:Type0) (#alg:C.aead_alg) (flight:Core.flight s alg) (hash:Hash.hash) (turns:nat)
  (expand:Tr.expand alg) (mac:Mac.mac) (pr:TLS.Crypto.primitives) (f:X.functions) (parse:TLS.Check.transcript) (sk:C.x25519_private) =
  let u = DH.encode (f.public sk) in
  let program = HK.turn flight.weight flight.build flight.ready flight.room flight.cap flight.fuel u
    (G.resume u (Core.program flight hash turns expand mac)) Select.miss in
  D.expect (Stopped.run program (Focus.step pr f parse) (Ex.written f sk TLS.Components.initial)) (D.indicator Rep.real_bit)

let drive (client server:N.sid{client <> server}) (blank:E.local) (p:U.profile) (b:N.limits)
  (k:N.kernel E.local{Domain.admissible k})
  (a:N.strategy) (i j:nat{i < j}) (start:CS.handshake_start) (st:T.state E.local{Domain.ready k st /\ L.length st.past == j /\
    st.world.work_left > 0 /\ Pos.start client i (Trace.trace E.project st.past) == Some start /\ Peer.owner client i (Trace.trace E.project st.past)})
  (prior:Prefix.local{U.tracked client p prior st /\ (prior.progress == Prefix.Prefix Cursor.Closed ==> Peer.stopped client (Trace.trace E.project st.past))})
  (cell:Refresh.cell st server) (o:nat) (c:nat{c <= st.world.output_left}) (remaining:nat{j+1+remaining <= b.actions})
  (plan:Plan.plan{plan.server == server /\ plan.cut == I.DriveAt (Frame.shadow client server blank st.world) server o c remaining /\
    plan.header == Hdr.header_of cell.local.conn /\ plan.build == Hdr.builder plan.header /\ plan.weight == Plan.fresh [] 128 /\
    plan.ready == SH.ready cell.local.conn /\ plan.room == SH.send_room cell.local.conn /\
    plan.ingress.ahead == cell.local.ahead /\ plan.ingress.physical == cell.local.physical})
  (f:X.functions{X.realizes f}) (sk:C.x25519_private{start.start_client_key_share_public == f.public sk /\ start.start_client_key_share_private == Some sk})
  (pr:TLS.Crypto.primitives{Prim.agrees Bounds.max_transcript_len pr}) (parse:TLS.Check.transcript{Transcript.agrees Bounds.max_transcript_len parse})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (turns:pos{Fuel.reader remaining <= turns})
  (expand:Tr.expand (CS.aead_alg_of_cipher_suite plan.header.suite){forall s l. expand s l == Tr.native (CS.aead_alg_of_cipher_suite plan.header.suite) s l})
  (decoder:Decoder.message_decoder{Decoder.message_realizes SI.capacity (CS.aead_alg_of_cipher_suite plan.header.suite) 0 decoder})
  (builder:Fin.builder{Fin.realizes Limit.limit builder}) (capacity:nat) (policy:RNG.failure_policy)
  (m:Tools.material{Tools.resolve client k plan == Some m /\
    (match cell.local.conn.cs_model.model_config.config_server with | None -> False | Some cfg ->
      cfg.server_credential_identity == m.server.identity /\ cfg.server_certificate_chain == m.chain)}) :
  Lemma (requires U.dispatch p k /\ Material.draw_at b k a hash i j server o c remaining st cell plan sk /\
    (let src = Material.credential_source m.server cell.local.conn.cs_model.model_config in
     forall (out:H.receipt{Some? out.issued}) (g:J.issued) (x:A.context g F.state) (y:P.online g).
       configured x y client server p src out k b i j a start blank plan prior m decoder builder capacity policy ==> dispatches x y f remaining))
    (ensures (match Tools.selected client k plan p.cfg capacity b.actions policy with | None -> False | Some tools ->
      match Online.finish client blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior plan (SZ.v p.other) decoder builder tools with
      | None -> False | Some flight ->
        Pair.charged b k a hash i j (Pair.Pending st (Some (N.Drive server o c)) remaining) <=.
          flight_score flight hash turns expand mac pr f parse sk)) =
  let src = Material.credential_source m.server cell.local.conn.cs_model.model_config in
  Material.bound_source b k a hash i j server o c remaining st cell plan sk m.server;
  eliminate exists (ep:Mix.endpoint src plan.ticks) (run:Draw.draw -> Tot (N.quantum E.local N.Server (min o (B.length cell.pending)) c))
    (rng:RNG.source) (pol:RNG.failure_policy{RNG.per_call rng pol}) (hist:RT.trace).
    ep == cell.local /\ Hdr.classical ep.conn sk /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn) /\
    (forall d. run d == Mix.issue src plan.ticks ep (min o (B.length cell.pending)) c d) /\ RT.public_history hist == st.world.rng /\
    Pair.charged b k a hash i j (Pair.Pending st (Some (N.Drive server o c)) remaining) ==
      Refresh.draw_score run rng hist (Refresh.after b k a remaining hash i j server o c st cell)
  with (
    refresh client server blank p b k a i j start st prior cell o c remaining src plan f sk ep pr parse hash mac turns expand
      decoder builder capacity policy rng pol hist run m)

module Residual = Atlas.KeySchedule.ActivePairOfferResidual
module Pre = Atlas.KeySchedule.ActivePreplay
module Journal = Atlas.KeySchedule.ActivePairOfferJournal
module Wait = Atlas.KeySchedule.ActivePairRefreshWait
module Name = Atlas.KeySchedule.ActiveSessionNames
module Tail = Atlas.KeySchedule.ActivePairServerTail
module Server = Atlas.KeySchedule.ActiveServerProvisioning
module NamedCfg = Atlas.KeySchedule.ActiveNamedConfiguration
module Signing = Atlas.KeySchedule.ActiveSigningSource
module Cut = Atlas.KeySchedule.ActiveCut

private let ticket (client:N.sid) (i:nat) (ts:list Atlas.KeySchedule.ActiveFinishedCut.tick) (start:CS.handshake_start) :
  Lemma (requires Peer.owner client i ts /\ Pos.start client i ts == Some start)
    (ensures Pos.ticket i ts == Some (start.start_client_key_share_public <: B.bytes)) =
  match Pos.at i ts with | Some (Cut.Ran sid _ _ _ _ _) -> assert (sid == client) | _ -> false_elim ()

let guessed (client:N.sid) (blank:E.local) (p:U.profile) (b:N.limits) (k:Residual.kernel p{Pre.covers b k})
  (v:N.kernel CS.connection_state{Trace.setup E.project k v /\ Server.initializes v /\ Signing.initializes v /\
    ServerDomain.admissible k v})
  (a:N.strategy) (i j:nat{i < j}) (start:CS.handshake_start)
  (st:T.state E.local{Peer.checked st /\ Pos.start client i (Trace.trace E.project st.past) == Some start /\
    CutName.named client p.cfg.config_server_name st.world})
  (prior:Prefix.local) (server o c remaining:nat) (limit:nat{limit <= b.actions})
  (f:X.functions{X.realizes f}) (sk:C.x25519_private{start.start_client_key_share_public == f.public sk /\ start.start_client_key_share_private == Some sk})
  (pr:TLS.Crypto.primitives{Prim.agrees Bounds.max_transcript_len pr}) (parse:TLS.Check.transcript{Transcript.agrees Bounds.max_transcript_len parse})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (turns:pos{Fuel.reader remaining <= turns})
  (expand:(alg:C.aead_alg -> Tr.expand alg){forall alg s l. expand alg s l == Tr.native alg s l})
  (capacity:nat) (policy:RNG.failure_policy) :
  Lemma (requires (let ch = Some (N.Drive server o c) in
    Residual.good client i j limit k p prior (Journal.Guess st ch remaining) /\ 0.0R <. Pair.charged b k a hash i j (Pair.Pending st ch remaining) /\
    (forall (cell:N.cell E.local) name cred. st.world.at server == Some cell /\ cell.live /\ cell.side == N.Server /\ Name.name N.Server server st.world.public_log == Some name /\
      N.lookup name k.credentials == Some cred ==> NamedCfg.identity cell.local.conn.cs_model.model_config cred) /\
    (forall (plan:Plan.plan) (m:Tools.material) (cell:N.cell E.local) (out:H.receipt{Some? out.issued}) (g:J.issued) (x:A.context g F.state) (y:P.online g).
      let src = Material.credential_source m.server cell.local.conn.cs_model.model_config in let decoder = Tail.record_decoder (CS.aead_alg_of_cipher_suite plan.header.suite) in
      st.world.at server == Some cell /\ Tools.resolve client k plan == Some m /\
      N.lookup p.cfg.config_server_name k.credentials == Some m.client /\
      NamedCfg.identity cell.local.conn.cs_model.model_config m.server /\
      configured x y client server p src out k b i j a start blank plan prior m decoder (Tail.finished_builder ()) capacity policy ==> dispatches x y f remaining)))
    (ensures (let ch = Some (N.Drive server o c) in
      match Plan.select client blank (Some (f.public sk)) Plan.fresh (Wait.visible client blank (Wait.Guessed st.world ch remaining)) with
      | None -> False | Some plan ->
      let alg = CS.aead_alg_of_cipher_suite plan.header.suite in
      match Tools.selected client k plan p.cfg capacity b.actions policy with | None -> False | Some tools ->
      match Online.finish client blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior plan (SZ.v p.other)
        (Tail.record_decoder alg) (Tail.finished_builder ()) tools with | None -> False | Some flight ->
        Pair.charged b k a hash i j (Pair.Pending st ch remaining) <=. flight_score flight hash turns (expand alg) mac pr f parse sk)) =
  let ch = Some (N.Drive server o c) in let ts = Trace.trace E.project st.past in
  ticket client i ts start;
  assert (Pos.ticket i ts == Some (f.public sk <: B.bytes));
  Material.at_guess client i j b p k v a hash prior limit st server o c remaining blank f sk capacity policy;
  Material.selected client i j b k v a hash p prior limit st server o c remaining blank f sk;
  let Some cell = st.world.at server in
  let Some plan = Plan.select client blank (Some (f.public sk)) Plan.fresh (Wait.visible client blank (Wait.Guessed st.world ch remaining)) in
  let Some m = Tools.resolve client k plan in let Some sn = Name.name N.Server server st.world.public_log in
  (match Name.name N.Client client st.world.public_log with | None -> false_elim () | Some _ -> ());
  assert (N.lookup sn k.credentials == Some m.server);
  assert (N.lookup p.cfg.config_server_name k.credentials == Some m.client);
  assert (NamedCfg.identity cell.local.conn.cs_model.model_config m.server);
  let alg = CS.aead_alg_of_cipher_suite plan.header.suite in
  let decoder = Tail.record_decoder alg in let builder = Tail.finished_builder () in
  let src = Material.credential_source m.server cell.local.conn.cs_model.model_config in
  let each (out:H.receipt{Some? out.issued}) (g:J.issued) (x:A.context g F.state) (y:P.online g) :
    Lemma (configured x y client server p src out k b i j a start blank plan prior m decoder builder capacity policy ==> dispatches x y f remaining) =
    () in
  FStar.Classical.forall_intro (fun out -> FStar.Classical.forall_intro (fun g -> FStar.Classical.forall_intro_2 (each out g)));
  Domain.from_history k st;
  drive client server blank p b k a i j start st prior cell o c remaining plan f sk pr parse hash mac turns (expand alg) decoder builder capacity policy m

module Gate = Atlas.KeySchedule.ActivePairGate
module Cont = Atlas.KeySchedule.ActiveProjectedContinuation
module Ghost = Atlas.KeySchedule.ActiveGhostScore
module Hit = Atlas.KeySchedule.ActivePairAuthentication
module Schedule = Atlas.KeySchedule.ActivePairOfferSchedule

let anchored (k:N.kernel E.local) (client:N.sid) (i:nat) (start:CS.handshake_start) (name:B.bytes) (st:T.state E.local) =
  Domain.ready k st /\ Pos.start client i (Trace.trace E.project st.past) == Some start /\ CutName.named client name st.world

private let preserve (client:N.sid) (i:nat) (start:CS.handshake_start) (b:N.limits)
  (k:N.kernel E.local{Domain.admissible k})
  (name:B.bytes) (st:T.state E.local{anchored k client i start name st}) (act:N.action) :
  Lemma (D.supported (T.step b k st act) (anchored k client i start name)) =
  let d = T.step b k st act in let ts = Trace.trace E.project st.past in
  (match Pos.at i ts with | Some (Cut.Ran _ _ _ _ _ _) -> () | _ -> false_elim ());
  Pos.within i ts;
  Domain.step b k st act;
  Gate.suffix_step b k st act; D.supported_conj d (Domain.ready k) (Gate.extends st.past);
  let named (u:T.state E.local) = CutName.named client name u.world in
  CutName.preserve client name b k st act;
  D.supported_conj d (fun u -> Domain.ready k u /\ Gate.extends st.past u) named;
  let one (u:T.state E.local) : Lemma ((Domain.ready k u /\ Gate.extends st.past u) /\ named u ==> anchored k client i start name u) =
    if Gate.extends st.past u then eliminate exists later. u.past == L.append later st.past with (
      FStar.List.Tot.Properties.map_append (Trace.tick E.project) later st.past;
      Gate.fixed (Trace.trace E.project later) ts i;
      match Pos.at i ts with | Some (Cut.Ran _ _ _ _ _ _) -> () | _ -> false_elim ()) in
  FStar.Classical.forall_intro one; D.supported_mono d (fun u -> (Domain.ready k u /\ Gate.extends st.past u) /\ named u) (anchored k client i start name)

let observation (client:N.sid) (blank:E.local) (b:N.limits) (p:U.profile) (k:N.kernel E.local) (a:N.strategy)
  (f:X.functions) (sk:C.x25519_private) (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (hash:Hash.hash) (mac:Mac.mac)
  (turns:nat) (expand:(alg:C.aead_alg -> Tr.expand alg)) (capacity:nat) (policy:RNG.failure_policy)
  (cut:Prefix.local & Wait.boundary E.local) : GTot FStar.Real.real =
  let prior,z = cut in
  match Plan.select client blank (Some (f.public sk)) Plan.fresh z with | None -> 0.0R | Some plan ->
  let alg = CS.aead_alg_of_cipher_suite plan.header.suite in
  match Tools.selected client k plan p.cfg capacity b.actions policy with | None -> 0.0R | Some tools ->
  match Online.finish client blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior plan (SZ.v p.other)
    (Tail.record_decoder alg) (Tail.finished_builder ()) tools with | None -> 0.0R | Some flight ->
    flight_score flight hash turns (expand alg) mac pr f parse sk

private let nonnegative (client:N.sid) (blank:E.local) (b:N.limits) (p:U.profile) (k:N.kernel E.local) (a:N.strategy)
  (f:X.functions) (sk:C.x25519_private) (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (hash:Hash.hash) (mac:Mac.mac)
  (turns:nat) (expand:(alg:C.aead_alg -> Tr.expand alg)) (capacity:nat) (policy:RNG.failure_policy)
  (prior:Prefix.local) (at:Wait.boundary E.local) :
  Lemma (0.0R <=. observation client blank b p k a f sk pr parse hash mac turns expand capacity policy (prior,at)) =
  match Plan.select client blank (Some (f.public sk)) Plan.fresh at with | None -> () | Some plan ->
  let alg = CS.aead_alg_of_cipher_suite plan.header.suite in
  match Tools.selected client k plan p.cfg capacity b.actions policy with | None -> () | Some tools ->
  match Online.finish client blank b k a (SZ.v p.network) p.ser p.clear p.cfg p.width prior plan (SZ.v p.other)
    (Tail.record_decoder alg) (Tail.finished_builder ()) tools with | None -> () | Some flight ->
  let share = DH.encode (f.public sk) in
  let prog = HK.turn flight.weight flight.build flight.ready flight.room flight.cap flight.fuel share
    (G.resume share (Core.program flight hash turns (expand alg) mac)) Select.miss in
  let positive z : Lemma (0.0R <=. D.indicator Rep.real_bit z) = if Rep.real_bit z then () else () in
  FStar.Classical.forall_intro positive;
  Atlas.KeySchedule.ActivePairUniformRefresh.positive (Stopped.run prog (Focus.step pr f parse) (Ex.written f sk TLS.Components.initial)) (D.indicator Rep.real_bit)


let provisioned (client:N.sid) (blank:E.local) (p:U.profile) (b:N.limits) (k:N.kernel E.local)
  (a:N.strategy) (i j:nat) (start:CS.handshake_start) (f:X.functions{X.realizes f}) (capacity:nat) (policy:RNG.failure_policy) =
    NamedCfg.directory k /\
    (forall server prefix r (plan:Plan.plan) (m:Tools.material) (cell:N.cell E.local) (out:H.receipt{Some? out.issued})
      (g:J.issued) (x:A.context g F.state) (y:P.online g).
      let src = Material.credential_source m.server cell.local.conn.cs_model.model_config in let decoder = Tail.record_decoder (CS.aead_alg_of_cipher_suite plan.header.suite) in
      r <= b.actions /\ Tools.resolve client k plan == Some m /\
      N.lookup p.cfg.config_server_name k.credentials == Some m.client /\ NamedCfg.identity src.cfg m.server /\
      configured x y client server p src out k b i j a start blank plan prefix m decoder (Tail.finished_builder ()) capacity policy ==> dispatches x y f r)

let offers (client:N.sid) (blank:E.local) (p:U.profile) (b:N.limits) (k:Residual.kernel p{Pre.covers b k})
  (v:N.kernel CS.connection_state{Trace.setup E.project k v /\ Server.initializes v /\ Signing.initializes v /\ ServerDomain.admissible k v})
  (a:N.strategy) (i j:nat{i < j}) (start:CS.handshake_start) (prior:Prefix.local) (skip fuel:nat)
  (st:T.state E.local{anchored k client i start p.cfg.config_server_name st /\ Residual.reachable client i j k p prior skip st /\ L.length st.past+fuel <= b.actions})
  (f:X.functions{X.realizes f}) (sk:C.x25519_private{start.start_client_key_share_public == f.public sk /\ start.start_client_key_share_private == Some sk})
  (pr:TLS.Crypto.primitives{Prim.agrees Bounds.max_transcript_len pr}) (parse:TLS.Check.transcript{Transcript.agrees Bounds.max_transcript_len parse})
  (hash:Hash.hash{Hash.realizes hash}) (mac:Mac.mac{Mac.realizes mac}) (turns:pos{Fuel.reader b.actions <= turns})
  (expand:(alg:C.aead_alg -> Tr.expand alg){forall alg s l. expand alg s l == Tr.native alg s l}) (capacity:nat) (policy:RNG.failure_policy) :
  Lemma (requires provisioned client blank p b k a i j start f capacity policy)
    (ensures Ghost.probability (T.run b k a fuel st) (Hit.hit hash (i,j)) <=.
      U.score client blank b k a p (observation client blank b p k a f sk pr parse hash mac turns expand capacity policy) prior skip fuel st /\
      Ghost.probability (T.run b k a fuel st) (Hit.hit hash (i,j)) <=.
      Ghost.expect (U.online client blank b k a p prior skip fuel (Schedule.shadow client blank st.world))
        (observation client blank b p k a f sk pr parse hash mac turns expand capacity policy)) =
  let lim = L.length st.past+fuel in let ok = anchored k client i start p.cfg.config_server_name in
  let obs = observation client blank b p k a f sk pr parse hash mac turns expand capacity policy in
  let test = U.visible_test client blank obs in
  let step (u:T.state E.local) act : Lemma (ok u ==> D.supported (T.step b k u act) ok) =
    if ok u then preserve client i start b k p.cfg.config_server_name u act in
  FStar.Classical.forall_intro_2 step;
  let one (prefix:Prefix.local) (z:Journal.boundary E.local) :
    Lemma (Residual.good client i j lim k p prefix z /\ ok (Journal.state_at z) ==> Residual.stop b k a hash i j prefix z <=. test prefix z) =
    if Residual.good client i j lim k p prefix z /\ ok (Journal.state_at z) then (
      let at = U.leaf client blank z in
      nonnegative client blank b p k a f sk pr parse hash mac turns expand capacity policy prefix at;
      assert (U.visible_test client blank obs prefix z == obs (prefix,U.leaf client blank z)) by (FStar.Tactics.trefl ());
      if 0.0R <. Residual.stop b k a hash i j prefix z then match z with
      | Journal.Guess u (Some (N.Drive server o c)) r ->
        assert (Gate.eligible (i,j) u (Some (N.Drive server o c)));
        assert (r <= b.actions);
        if r < b.actions then Fuel.reader_next b.actions r;
        ServerDomain.at_server k v u.world server;
        guessed client blank p b k v a i j start u prefix server o c r lim f sk pr parse hash mac turns expand capacity policy
      | Journal.Guess _ ch _ -> (match ch with | None | Some _ -> false_elim ())
      | _ -> false_elim ()) in
  FStar.Classical.forall_intro_2 one;
  Residual.upper client i j lim b p k a hash ok test prior skip fuel st;
  Schedule.masked client blank st.world;
  U.exact client blank b k a p obs prior skip fuel st (Schedule.shadow client blank st.world)
