module Atlas.KeySchedule.ActivePairJointEntry

#set-options "--z3rlimit_factor 4"

module J = Atlas.KeySchedule.ActivePairJointState
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module Cut = Atlas.KeySchedule.ActivePairJournalCut
module U = Atlas.KeySchedule.ActivePairOfferCoupling
module O = Atlas.KeySchedule.ActivePairOfferWait
module Cursor = Atlas.KeySchedule.ActivePairOfferCursor
module Setup = Atlas.KeySchedule.ActivePairClientSetup
module H = Atlas.KeySchedule.ActiveFinishedInstall
module Hello = Atlas.KeySchedule.ActivePairHelloGame
module Hdr = Atlas.KeySchedule.ActivePairHello
module Mix = Atlas.KeySchedule.ActiveMixedRefresh
module Room = Atlas.KeySchedule.ActivePairWriterRoom
module Boundary = Atlas.KeySchedule.ActivePairFlightBoundary
module Src = Atlas.KeySchedule.ActiveAuthBranches
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module Keys = Atlas.KeySchedule.ActivePairHandshakeKeys
module Nodes = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module I = Atlas.KeySchedule.ActivePairServerInstall
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine
module B = TLS13.Bytes

private let tracked (g:J.issued) (v:O.local) (rd:Atlas.KeySchedule.ActivePairReaderState.result)
  (st:T.state E.local{U.tracked g.client g.profile v st})
  (out:Hello.receipt{Some? out.issued /\ snd (Some?.v out.issued) == g.raw /\ not (Setup.Closed? (Setup.initial out v))}) :
  Lemma (requires
    (match Cut.last g.client st with | Some (_,pt,_,_) -> pt == g.client_point | None -> False))
    (ensures J.client_at g (Some (Setup.initial out v)) rd st /\ (forall n. J.sequence (Some (Setup.initial out v)) rd n)) =
  match Cut.last g.client st with | Some (N.Client,_,ep,_) ->
    assert (U.aligned g.profile v ep);
    (match v.progress with
     | O.Prefix (Cursor.Live _ _ _) -> ()
     | O.Prefix Cursor.Closed -> false_elim ()
     | O.Received _ _ _ _ ->
       introduce exists (a:O.local). O.Received? a.progress /\ U.aligned g.profile a ep /\
         Setup.resume g.raw a == Some (Setup.initial out v) with v and ())
  | _ -> false_elim ()

let issue (client server:N.sid{client <> server}) (p:U.profile) (b:N.limits) (k:N.kernel E.local)
  (st:T.state E.local) (prior:O.local{U.tracked client p prior st})
  (c:N.cell E.local{st.world.at server == Some c /\ c.side == N.Server /\ c.live})
  (o:nat) (cap:nat{cap <= st.world.output_left}) (src:Src.source) (ticks:pos)
  (ep:Mix.endpoint src ticks{ep == c.local /\ not (TLS13.Impl.Server.Driver.BufferedHandshake.uses_hybrid_flight ep.conn)})
  (f:X.functions{X.realizes f}) (sk:C.x25519_private{Hdr.classical ep.conn sk}) (draw:B.bytes_of_len 128)
  (out:Hello.receipt{out == Hello.native src ticks ep (min o (B.length c.pending)) cap (Some draw) /\ Some? out.issued /\
    not (Setup.Closed? (Setup.initial out prior))}) :
  Ghost J.issued (requires True) (ensures fun g ->
    let y,raw = Some?.v out.issued in let u = DH.encode (f.public sk) in let args = Enc.from_bytes raw in
    g.client == client /\ g.server == server /\ g.src == src /\ g.profile == p /\
    g.ingress.physical == ep.physical /\ g.ingress.ahead == ep.ahead /\
    g.raw == raw /\ g.handle == H.address u y args /\ g.alg == CS.aead_alg_of_cipher_suite (Hdr.header_of ep.conn).suite /\
    Some? (f.shared sk (f.public (Hello.exponent draw))) /\
    (let kc,ks = Keys.answers (Nodes.make_nodes u y args args)
      (Mat.atlas (Some?.v (f.shared sk (f.public (Hello.exponent draw)))) raw raw) in
     g.kc == I.decode kc /\ g.ks == I.decode ks) /\
    (let n = min o (B.length c.pending) in let q = Mix.issue src ticks ep n cap (Some draw) in
     let post = T.driven k st server c n cap (min b.per_drive st.world.work_left) (N.Drive server o cap) q in
     J.joint g (Some (Setup.initial out prior)) (O.prior p.cfg prior) (Boundary.after_hello ticks out) post)) =
  let n = min o (B.length c.pending) in
  Room.refresh src ticks ep n cap draw f sk;
  let y,raw = Some?.v out.issued in let u = DH.encode (f.public sk) in let args = Enc.from_bytes raw in
  let kc,ks = Keys.answers (Nodes.make_nodes u y args args)
    (Mat.atlas (Some?.v (f.shared sk (f.public (Hello.exponent draw)))) raw raw) in
  let Some (_,pt,_,_) = Cut.last client st in
  let g:J.issued = {client;server;client_point=pt;server_point=c.intended;profile=p;src;raw;
    handle=H.address u y args;alg=CS.aead_alg_of_cipher_suite (Hdr.header_of ep.conn).suite;
    kc=I.decode kc;ks=I.decode ks;ingress={physical=ep.physical;ahead=ep.ahead}} in
  let pc = Some (Setup.initial out prior) in let rd = O.prior p.cfg prior in
  tracked g prior rd st out;
  let q = Mix.issue src ticks ep n cap (Some draw) in
  J.server_step g pc rd (Boundary.after_hello ticks out) k b st c o cap q;
  g

module Later = Atlas.KeySchedule.ActivePairLaterDrive
module Peer = Atlas.KeySchedule.ActivePairAfterPeer
module Pos = Atlas.KeySchedule.ActivePairPositions
module Trace = Atlas.KeySchedule.ActiveTraceProjection
module Client = Atlas.KeySchedule.ActiveClientSession
module Lock = Atlas.KeySchedule.ActivePairClientLock
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Branch = Atlas.KeySchedule.ActiveCut
module Writer = Atlas.KeySchedule.ActivePairWriterState
module Reader = Atlas.KeySchedule.ActivePairReaderState
module Mac = Atlas.KeySchedule.ActiveFinished
module L = FStar.List.Tot

module Domain = Atlas.KeySchedule.ActivePairContinuationDomain

let later (g:J.issued) (pc:option Setup.cursor) (rd:Reader.result) (w:Writer.progress)
  (b:N.limits) (k:N.kernel E.local{Domain.admissible k})
  (a:N.strategy) (i j:nat{i < j}) (start:CS.handshake_start) (seen:list Mac.word) (fuel:nat)
  (post:T.state E.local{J.joint g pc rd w post /\ Domain.ready k post /\ j < L.length post.past /\
    Pos.start g.client i (Trace.trace E.project post.past) == Some start /\ L.length post.past + fuel <= b.actions})
  (st:T.state E.local) (sid:N.sid) (o cap remaining:nat) :
  Lemma (requires (let z = Cut.DriveAt st sid o cap remaining in
    Branch.branch (Cut.until (Mask.pair g.client g.server) b k a fuel post) z /\
    Later.facts g.client g.server j g.handle seen fuel post z))
    (ensures (J.joint g pc rd w st /\ Domain.ready k st /\ j < L.length st.past /\
      Pos.start g.client i (Trace.trace E.project st.past) == Some start /\
      L.length st.past + 1 + remaining <= b.actions /\
      (match pc with | None -> (match rd.projection with | None -> True | Some pre -> pre.seq+1+remaining <= b.actions)
       | Some (Setup.Installed r) -> (match r.projection with | None -> True | Some pre -> pre.seq+1+remaining <= b.actions)
       | _ -> True))) =
  let z = Cut.DriveAt st sid o cap remaining in let mask = Mask.pair g.client g.server in
  J.transport g pc rd w post st;
  Domain.journal mask b k a fuel post z;
  Later.position_at mask b k a fuel post z i;
  match pc with | Some (Setup.Installed r) -> (match r.projection with | None | Some _ -> ())
  | None -> (match rd.projection with | None | Some _ -> ()) | _ -> ()
