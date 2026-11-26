module Atlas.KeySchedule.ActiveServerFlightLaw

module A = Atlas.KeySchedule.ActiveAliases
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module U = Atlas.KeySchedule.ActiveCredentialUnion
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module Prod = Atlas.KeySchedule.ActiveProductionLaw
module Cert = Atlas.KeySchedule.ActiveCertificateLaw
module EE = Atlas.KeySchedule.ActiveExtensionsLaw
module CV = Atlas.KeySchedule.ActiveCertificateVerifyLaw
module Sig = Atlas.KeySchedule.ActiveSigningLaw
module I = Atlas.KeySchedule.ActiveInstallLaw
module RNG = Atlas.KeySchedule.RandomTrace
module CS = TLS13.Spec.StateMachine
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module D = SSProve.Distribution
module L = FStar.List.Tot
module ST = TLS13.Impl.Server.Types

let rec by_leaf (#count:pos) (#s:U.provisioning count) (bs:list (A.binding s)) (leaf:B.bytes) :
  Tot (b:option (A.binding s){match b with | None -> (forall x. L.memP x bs ==> x.A.leaf <> leaf)
    | Some x -> L.memP x bs /\ x.leaf == leaf}) (decreases bs) =
  match bs with | [] -> None | b::tl -> if b.leaf = leaf then Some b else by_leaf tl leaf

let route (#count:pos) (#s:U.provisioning count) (bs:list (A.binding s)) (ep:E.local) =
  match ep.conn.cs_model.model_config.config_server with | None -> None | Some cfg -> by_leaf bs cfg.CS.server_credential_identity

let source (#count:pos) (s:U.provisioning count) (b:A.binding s) (cfg:CS.connection_config) : Auth.source =
  let c = A.credential b in C.lemma_credential_signature_scheme_def c.identity; A.signing s b;
  {Auth.cred=c;signer=s.signer b.slot;cfg}

let bound_route (#count:pos) (s:U.provisioning count) (bs:list (A.binding s)) (b:A.binding s{L.memP b bs})
  (ep:E.local{match ep.conn.cs_model.model_config.config_server with | Some cfg -> cfg.CS.server_credential_identity == b.leaf | _ -> False}) :
  Lemma (match route bs ep with | None -> False | Some x -> x.slot == b.slot /\
    source s x ep.conn.cs_model.model_config == source s b ep.conn.cs_model.model_config) =
  let Some cfg = ep.conn.cs_model.model_config.config_server in
  match by_leaf bs cfg.CS.server_credential_identity with
  | None -> false_elim ()
  | Some x -> assert ((s.cred x.slot).verification_point == (s.cred b.slot).verification_point);
    assert (x.slot == b.slot)

noeq type tools (n:nat) = {
  installs:I.tables n;
  extensions:EE.functions;
  certificate:Cert.functions;
  signing:Sig.input n;
  verify:CV.functions;
  finished:Prod.functions n
}
let concrete (n:nat) : GTot (tools n) =
  {installs=I.concrete n;extensions=EE.concrete ();certificate=Cert.concrete ();
   signing=Atlas.KeySchedule.ActivePrefix.concrete_input n;verify=CV.concrete ();finished=Prod.concrete n}

let writes (#n:nat) (f:tools n) (tail:N.kernel E.local) =
  CV.kernel f.verify (Cert.kernel f.certificate f.extensions (I.dispatch f.installs tail))

let kernel (#n:nat) (#count:pos) (s:U.provisioning count) (bs:list (A.binding s)) (f:tools n)
  (policy:RNG.failure_policy) (tail:N.kernel E.local) =
  let rest = writes f tail in
  let drive (role:N.role) (ep:E.local) (hist:N.rng_history) (input:B.bytes) (cap work:nat) :
    Tot (d:N.law (N.quantum E.local role (B.length input) cap){D.supported d (fun q -> L.length q.attempts <= work)}) =
    match role as r returns (d:N.law (N.quantum E.local r (B.length input) cap){
      D.supported d (fun q -> L.length q.attempts <= work)}) with
    | N.Client -> tail.drive N.Client ep hist input cap work
    | N.Server -> match route bs ep with
      | None -> rest.drive N.Server ep hist input cap work
      | Some b ->
        let src = source s b ep.conn.cs_model.model_config in
        let k = Prod.kernel f.installs f.finished src.cred.verification_point (Sig.kernel f.signing src policy rest) in
        k.drive N.Server ep hist input cap work in
  {tail with N.drive=drive}

let production (#n:nat) (#count:pos) (s:U.provisioning count) (bs:list (A.binding s)) (f:tools n)
  (policy:RNG.failure_policy) (tail:N.kernel E.local) (b:N.limits) (w:N.world E.local) (i:N.sid)
  (c:N.cell E.local{w.at i == Some c /\ c.side == N.Server /\ c.live /\ Prod.selected n c.local /\
    E.synchronized c.local /\ ST.server_end_to_end_invariant c.local.conn})
  (cred:A.binding s{L.memP cred bs /\ (match c.local.conn.cs_model.model_config.config_server with
    | Some cfg -> cfg.CS.server_credential_identity == cred.leaf | _ -> False)})
  (o cap:nat{cap <= w.output_left /\ w.work_left > 0}) :
  Lemma (let av = min o (B.length c.pending) in let work = min b.per_drive w.work_left in let act = N.Drive i o cap in
    let src = source s cred c.local.conn.cs_model.model_config in
    Atlas.KeySchedule.ActiveServerFinishedWrite.enabled c.local.conn /\
    (kernel s bs f policy tail).drive N.Server c.local w.rng (B.take av c.pending) cap work ==
      D.Return (Prod.issue f.installs f.finished src.cred.verification_point c.local av cap) /\
    N.step b (kernel s bs f policy tail) w act == N.drive_answer w i c av cap work act (E.server_finished_write src c.local av cap)) =
  bound_route s bs cred c.local;
  let Some x = route bs c.local in
  let src = source s cred c.local.conn.cs_model.model_config in
  let av = min o (B.length c.pending) in let input = B.take av c.pending in let work = min b.per_drive w.work_left in
  let k = kernel s bs f policy tail in
  let routed = Prod.kernel f.installs f.finished src.cred.verification_point (Sig.kernel f.signing src policy (writes f tail)) in
  assert (k.drive N.Server c.local w.rng input cap work == routed.drive N.Server c.local w.rng input cap work);
  let q = Prod.issue f.installs f.finished src.cred.verification_point c.local av cap in
  assert (routed.drive N.Server c.local w.rng input cap work == D.Return q);
  Prod.native f.installs f.finished src c.local av cap;
  N.scheduled_drive b (kernel s bs f policy tail) w i c o cap
