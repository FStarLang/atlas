module Atlas.KeySchedule.ActivePairReaderDispatch

module J = Atlas.KeySchedule.ActivePairJointState
module V = Atlas.KeySchedule.ActivePairReaderState
module View = Atlas.KeySchedule.ActivePairReceiveState
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module K = Atlas.KeySchedule.ActiveClientClock
module CT = TLS13.Impl.Client.Types
module Client = TLS13.Impl.Client
module CS = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module C = TLS13.Crypto.Spec
module N = Atlas.KeySchedule.ActiveHandshake
module Origin = Atlas.KeySchedule.ActiveClientOrigin
module RT = TLS13.Crypto.RandomTrace
module X = TLS13.X509.Spec
module B = TLS13.Bytes
module SZ = FStar.SizeT

let select (ep:E.local) (act:option CT.next_local_action) =
  match ep.pc,act with
  | E.Client (K.Read _),None -> Some V.NetworkRead
  | E.Client (K.Drain _),None -> Some V.LocalDrain
  | E.Client (K.Tick _),Some a ->
    if not a.CT.next_local_ready then Some V.ProbeRead
    else (match a.CT.next_local_kind with
      | CT.LocalValidateCertificate -> Some V.ValidateChain
      | CT.LocalVerifyCertificateSignature -> Some V.VerifyCV
      | _ -> None)
  | _ -> None

let decision (ep:E.local) (net:nat) (act:option CT.next_local_action) =
  match ep.pc,act with
  | E.Client (K.Tick _),Some a -> Client.next_local_action_exact ep.conn net 0 a
  | E.Client (K.Read _),None | E.Client (K.Drain _),None -> True
  | _ -> False

private let checking (st:TLS13.Spec.StateMachine.connection_state) (net:nat)
  (k:CT.local_event_kind{(k == CT.LocalValidateCertificate \/ k == CT.LocalVerifyCertificateSignature) /\
    Client.local_action_enabled st net 0 k}) :
  Lemma (forall j. Client.local_action_enabled st net 0 j ==> j == k) =
  introduce forall j. Client.local_action_enabled st net 0 j ==> j == k with
    (match j with
     | CT.LocalStartHandshake | CT.LocalSendClientHello | CT.LocalDeriveSharedSecret
     | CT.LocalInstallClientHandshakeTrafficKeys | CT.LocalInstallServerHandshakeTrafficKeys
     | CT.LocalValidateCertificate | CT.LocalVerifyCertificateSignature | CT.LocalVerifyFinished
     | CT.LocalInstallClientApplicationTrafficKeys | CT.LocalInstallServerApplicationTrafficKeys
     | CT.LocalSendClientFinished | CT.LocalSendKeyUpdate | _ -> ())

let action_at (g:J.reading) (rd:V.result) (ep:E.local{J.installed_at g rd ep}) (net:nat) :
  GTot (a:option CT.next_local_action{decision ep net a}) =
  J.prepared_at g rd ep;
  J.enabled_at g rd ep net 0;
  let Some r = V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' in
  match rd.pc,r.operation with
  | K.Read _,V.NetworkRead | K.Drain _,V.LocalDrain -> None
  | K.Tick _,V.ProbeRead ->
    Some {CT.next_local_ready=false;next_local_kind=CT.LocalFail;next_local_payload=CT.LocalPayloadNone}
  | K.Tick _,V.ValidateChain ->
    checking ep.conn net CT.LocalValidateCertificate;
    Some {CT.next_local_ready=true;next_local_kind=CT.LocalValidateCertificate;next_local_payload=CT.LocalPayloadCertificatePublicKey}
  | K.Tick _,V.VerifyCV ->
    checking ep.conn net CT.LocalVerifyCertificateSignature;
    Some {CT.next_local_ready=true;next_local_kind=CT.LocalVerifyCertificateSignature;next_local_payload=CT.LocalPayloadNone}
  | _ -> false_elim ()

let action (g:J.issued) (rd:V.result) (ep:E.local{J.installed g rd ep}) (net:nat) :
  GTot (a:option CT.next_local_action{decision ep net a}) = action_at (J.reader g) rd ep net

let enabled (ep:E.local) (net:nat) (op:V.operation) =
  E.synchronized ep /\ Reach.connection_state_consistent ep.conn /\
  (match ep.pc,op with
  | E.Client (K.Read _),V.NetworkRead -> E.reads ep
  | E.Client (K.Drain _),V.LocalDrain -> True
  | E.Client (K.Tick t),V.ProbeRead -> SZ.fits t /\ Atlas.KeySchedule.ActiveClientProbe.idle ep.conn net
  | E.Client (K.Tick _),V.ValidateChain -> Client.local_action_enabled ep.conn net 0 CT.LocalValidateCertificate
  | E.Client (K.Tick _),V.VerifyCV -> Client.local_action_enabled ep.conn net 0 CT.LocalVerifyCertificateSignature /\
    C.credential_signature_scheme (Some?.v ep.conn.cs_model.model_handshake.hs_validated_peer).X.leaf_public_key ==
      TLS13.Types.Ecdsa_secp256r1_sha256
  | _ -> False)

let selected_at (g:J.reading) (rd:V.result) (ep:E.local{J.installed_at g rd ep}) (net:nat)
  (a:option CT.next_local_action{decision ep net a}) :
  Lemma (requires forall peer. Origin.validated g.profile.cfg peer ==>
    C.credential_signature_scheme peer.X.leaf_public_key == TLS13.Types.Ecdsa_secp256r1_sha256)
    (ensures (match V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' with
    | None -> False | Some r -> select ep a == Some r.operation /\ enabled ep net r.operation)) =
  J.prepared_at g rd ep;
  J.enabled_at g rd ep net 0;
  let Some r = V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' in
  match rd.pc,a,r.operation with
  | K.Read _,None,V.NetworkRead | K.Drain _,None,V.LocalDrain -> ()
  | K.Tick _,Some act,V.ValidateChain ->
    assert (act.CT.next_local_ready /\ act.CT.next_local_kind == CT.LocalValidateCertificate)
  | K.Tick _,Some act,V.VerifyCV ->
    assert (act.CT.next_local_ready /\ act.CT.next_local_kind == CT.LocalVerifyCertificateSignature);
    Origin.reachable ep.conn;
    let peer = Some?.v ep.conn.cs_model.model_handshake.hs_validated_peer in
    assert (Origin.validated g.profile.cfg peer)
  | K.Tick _,Some act,V.ProbeRead ->
    assert (~(Client.local_action_enabled ep.conn net 0 act.CT.next_local_kind))
  | _ -> false_elim ()

let selected (g:J.issued) (rd:V.result) (ep:E.local{J.installed g rd ep}) (net:nat)
  (a:option CT.next_local_action{decision ep net a}) :
  Lemma (requires forall peer. Origin.validated g.profile.cfg peer ==>
    C.credential_signature_scheme peer.X.leaf_public_key == TLS13.Types.Ecdsa_secp256r1_sha256)
    (ensures (match V.prepare rd.pc (View.view ep.conn) rd.physical' rd.ahead' with
    | None -> False | Some r -> select ep a == Some r.operation /\ enabled ep net r.operation)) = selected_at (J.reader g) rd ep net a

let drive (ep:E.local) (net app:B.bytes) (op:V.operation{enabled ep (B.length net) op})
  (hist:RT.trace) (input:B.bytes) (cap:nat) (width:nat -> nat) (other:SZ.t{SZ.v other > 0})
  (capacity:nat{capacity <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len}) :
  GTot (N.quantum E.local N.Client (B.length input) cap) =
  let n = B.length input in
  match op with
  | V.NetworkRead -> E.read ep hist input cap width other net app
  | V.LocalDrain -> E.client_drain ep hist n cap
  | V.ProbeRead -> E.client_probe ep hist (B.length net) n cap
  | V.ValidateChain -> E.client_chain ep hist net capacity n cap
  | V.VerifyCV -> E.client_p256_cv ep hist net n cap

module T = Atlas.KeySchedule.ActiveChronology
module Journal = Atlas.KeySchedule.ActivePairJournalCut
module D = SSProve.Distribution

let resume (g:J.issued) (rd:V.result) (b:N.limits) (k:N.kernel E.local) (adv:N.strategy)
  (st:T.state E.local{st.world.work_left > 0})
  (cell:N.cell E.local{st.world.at g.client == Some cell /\ cell.live /\ cell.side == N.Client /\ J.installed g rd cell.local})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (remaining:nat) (hist:RT.trace) (net app:B.bytes)
  (act:option CT.next_local_action{decision cell.local (B.length net) act})
  (capacity:nat{capacity <= TLS13.Impl.ConnectionState.Bounds.max_public_key_len}) :
  Lemma (requires (forall peer. Origin.validated g.profile.cfg peer ==>
    C.credential_signature_scheme peer.X.leaf_public_key == TLS13.Types.Ecdsa_secp256r1_sha256) /\
    (let ep = cell.local in let input = B.take (min offered (B.length cell.pending)) cell.pending in
     forall (op:V.operation). select ep act == Some op /\ enabled ep (B.length net) op ==>
       k.drive N.Client ep st.world.rng input cap (min b.per_drive st.world.work_left) ==
         D.Return (drive ep net app op hist input cap g.profile.width g.profile.other capacity)))
    (ensures (match V.prepare rd.pc (View.view cell.local.conn) rd.physical' rd.ahead' with
      | None -> False | Some r ->
        enabled cell.local (B.length net) r.operation /\
        (let n = min offered (B.length cell.pending) in let input = B.take n cell.pending in
         let work = min b.per_drive st.world.work_left in
         let q = drive cell.local net app r.operation hist input cap g.profile.width g.profile.other capacity in
         let action = N.Drive g.client offered cap in let post = T.driven k st g.client cell n cap work action q in
         T.step b k st action == D.Return post /\
         Journal.resume b k adv (Journal.DriveAt st g.client offered cap remaining) == T.run b k adv remaining post))) =
  selected g rd cell.local (B.length net) act;
  let Some r = V.prepare rd.pc (View.view cell.local.conn) rd.physical' rd.ahead' in
  let n = min offered (B.length cell.pending) in let input = B.take n cell.pending in
  let work = min b.per_drive st.world.work_left in
  let q = drive cell.local net app r.operation hist input cap g.profile.width g.profile.other capacity in
  assert (k.drive N.Client cell.local st.world.rng input cap work == D.Return q);
  T.driven_step b k st g.client offered cap cell;
  assert (Journal.resume b k adv (Journal.DriveAt st g.client offered cap remaining) ==
    D.bind (T.step b k st (N.Drive g.client offered cap)) (T.run b k adv remaining))
