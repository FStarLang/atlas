module Atlas.KeySchedule.ActiveClientSignatureLaw

module V = Atlas.KeySchedule.ClientSignature
module CV = Atlas.KeySchedule.ActiveClientCVStep
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module K = Atlas.KeySchedule.ActiveClientClock
module En = Atlas.KeySchedule.Encoding
module Fin = Atlas.KeySchedule.Finite
module S = TLS13.Spec.StateMachine
module Reach = TLS13.Spec.StateMachine.Reachability
module M = TLS13.Impl.ConnectionState.Model
module C = TLS13.Crypto.Spec
module T = TLS13.Types
module B = TLS13.Bytes
module Sem = TLS13.Wire.Semantics
module Client = TLS13.Impl.Client
module CT = TLS13.Impl.Client.Types
module DS = TLS13.Impl.Client.Driver.State
module RT = TLS13.Crypto.RandomTrace
module D = SSProve.Distribution
module L = FStar.List.Tot

noeq type functions (bound:nat) = {
  p256:(leaf:B.bytes{B.length leaf <= bound} -> Tot (ok:bool{ok <==> C.credential_signature_scheme leaf == T.Ecdsa_secp256r1_sha256}));
  verify:v:V.verifier{V.realizes bound 130 65535 v}
}

let concrete (n:nat) : GTot (functions n) =
  let tab = Fin.tabulate n (fun b -> C.credential_signature_scheme (En.to_bytes b) = T.Ecdsa_secp256r1_sha256) false in
  let p256 (leaf:B.bytes{B.length leaf <= n}) : ok:bool{ok <==> C.credential_signature_scheme leaf == T.Ecdsa_secp256r1_sha256} =
    En.bytes_inverse leaf; tab (En.from_bytes leaf) in
  {p256;verify=V.concrete n 130 65535}

let selected (#n:nat) (f:functions n) (ep:E.local) =
  let m = ep.conn.cs_model in let h = m.model_handshake in
  (match ep.pc with | E.Client (K.Tick _) -> true | _ -> false) &&
  m.model_config.config_role = S.ClientEndpoint && m.model_control = S.ControlHandshaking S.HsCertificateVerifyReceived &&
  not h.hs_certificate_verify_verified &&
  (match h.hs_validated_peer,h.hs_certificate_verify,h.hs_buffers.hb_certificate_verify_input with
   | Some peer,Some cv,Some input -> let leaf = peer.TLS13.X509.Spec.leaf_public_key in
     B.length leaf <= n && f.p256 leaf && B.length input <= 130 && B.length (Sem.certificateVerify_signature_bytes cv) <= 65535
   | _ -> false)

let issue (#n:nat) (f:functions n) (ep:E.local{selected f ep}) (av cap:nat) :
  q:N.quantum E.local N.Client av cap{q.attempts == []} =
  let E.Client (K.Tick ticks) = ep.pc in let h = ep.conn.cs_model.model_handshake in
  let Some peer = h.hs_validated_peer in let Some cv = h.hs_certificate_verify in let Some msg = h.hs_buffers.hb_certificate_verify_input in
  let leaf = peer.TLS13.X509.Spec.leaf_public_key in let sigbytes = Sem.certificateVerify_signature_bytes cv in
  let ok = Sem.certificateVerify_scheme cv = T.Ecdsa_secp256r1_sha256 &&
    f.verify (En.from_bytes leaf) (En.from_bytes msg) (En.from_bytes sigbytes) in
  let pc,after = if ok then K.Drain ticks,M.verified_certificate_signature_state ep.conn cv
    else K.Stop DS.DriverWorkflowStepFailed,ep.conn in
  E.retain ep #av #cap (pc,{N.local'=after;emitted=B.empty;consumed=0;attempts=[];draws=[];milestones=[];outcome=K.public_status pc})

let native (#n:nat) (f:functions n) (ep:E.local{selected f ep /\ E.synchronized ep /\ Reach.connection_state_consistent ep.conn})
  (hist:RT.trace) (net:B.bytes) (av cap:nat) :
  Lemma (Client.local_action_enabled ep.conn (B.length net) 0 CT.LocalVerifyCertificateSignature /\
    issue f ep av cap == E.client_p256_cv ep hist net av cap) =
  let E.Client (K.Tick ticks) = ep.pc in let h = ep.conn.cs_model.model_handshake in
  let Some peer = h.hs_validated_peer in let Some cv = h.hs_certificate_verify in let Some msg = h.hs_buffers.hb_certificate_verify_input in
  let leaf = peer.TLS13.X509.Spec.leaf_public_key in let sigbytes = Sem.certificateVerify_signature_bytes cv in
  assert (f.p256 leaf);
  V.correspondence n 130 65535 f.verify leaf msg sigbytes;
  let q = E.client_p256_cv ep hist net av cap in
  if CV.passes ep.conn then assert (q.outcome == N.Running) else assert (q.outcome == N.Failure)

let kernel (#n:nat) (f:functions n) (tail:N.kernel E.local) =
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (dist:N.law (N.quantum E.local role (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (dist:N.law (N.quantum E.local r (B.length input) cap){D.supported dist (fun q -> L.length q.attempts <= work)}) with
    | N.Server -> tail.drive N.Server ep hist input cap work
    | N.Client -> if work > 0 && selected f ep then D.Return (issue f ep (B.length input) cap)
      else tail.drive N.Client ep hist input cap work in
  {tail with N.drive=drive}
