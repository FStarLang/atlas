module Atlas.KeySchedule.ActiveAliases

module N = Atlas.KeySchedule.ActiveHandshake
module U = Atlas.KeySchedule.ActiveCredentialUnion
module P = Atlas.KeySchedule.ActiveCredentialProjection
module S = Atlas.KeySchedule.Signing
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module T = TLS13.Types
module L = FStar.List.Tot

// Provisioning chooses one scalar per point, not one scalar per name or
// certificate encoding. Public routing and actual scalar disclosure agree
// even if two certificates contain the same key.
type binding (#count:pos) (s:U.provisioning count) = {
  name:T.hostname;
  slot:P.index count;
  leaf:b:B.bytes{C.certificate_raw_public_key b ==
    Some (TLS13.Crypto.RawKey.RawP256 (s.cred slot).verification_point)}
}

let credential (#count:pos) (#s:U.provisioning count) (b:binding s) : N.credential =
  {(s.cred b.slot) with identity=b.leaf}

let rec directory (#count:pos) (#s:U.provisioning count) (bs:list (binding s)) : N.directory =
  match bs with | [] -> [] | b::tl -> (b.name,credential b)::directory tl

let rec registered (#c:pos) (prov:U.provisioning c) (bs:list (binding prov)) (nm:T.hostname)
  (cr:N.credential{N.lookup nm (directory bs) == Some cr}) : Ghost (binding prov)
  (requires True) (ensures fun b -> L.memP b bs /\ b.name == nm /\ credential b == cr) (decreases bs) =
  match bs with | [] -> false_elim () | b::tl -> if b.name = nm then b else registered prov tl nm cr

let rec resolve (#count:pos) (#s:U.provisioning count) (name:T.hostname) (bs:list (binding s))
  : Tot (option (P.index count & B.bytes)) (decreases bs) =
  match bs with | [] -> None | b::tl -> if name = b.name then Some (b.slot,b.leaf) else resolve name tl

let rec exact (#count:pos) (s:U.provisioning count) (name:T.hostname) (bs:list (binding s))
  : Lemma (
    N.public_directory (directory bs) == L.map (fun b -> b.name,b.leaf) bs /\
    (match resolve name bs,N.lookup name (directory bs) with
     | None,None -> True
     | Some (i,leaf),Some c -> c.N.identity == leaf /\ c.N.scalar == U.key s i /\
       c.N.verification_point == (s.cred i).verification_point
     | _ -> False)) (decreases bs) =
  match bs with | [] -> () | _::tl -> exact s name tl

let same_slot (#count:pos) (s:U.provisioning count) (bs:list (binding s)) (a b:T.hostname)
  : Lemma (
    match resolve a bs,resolve b bs,N.lookup a (directory bs),N.lookup b (directory bs) with
    | Some (i,_),Some (j,_),Some x,Some y ->
      (x.N.verification_point == y.N.verification_point <==> i == j) /\ (i == j ==> x.N.scalar == y.N.scalar)
    | _ -> True) =
  exact s a bs; exact s b bs

let verifies (a b:N.credential{a.verification_point == b.verification_point}) (msg sigbytes:B.bytes)
  : Lemma (C.verify_signature T.Ecdsa_secp256r1_sha256 a.identity msg sigbytes ==
    C.verify_signature T.Ecdsa_secp256r1_sha256 b.identity msg sigbytes) =
  C.lemma_verify_signature_def T.Ecdsa_secp256r1_sha256 a.identity msg sigbytes;
  C.lemma_verify_signature_def T.Ecdsa_secp256r1_sha256 b.identity msg sigbytes

let signing (#count:pos) (s:U.provisioning count) (b:binding s)
  : Lemma (S.realizes b.leaf (credential b).scalar (s.signer b.slot)) =
  let c = s.cred b.slot in
  let one (m:S.message) (nonce:S.nonce) : Lemma
    ((s.signer b.slot).sign m nonce == TLS13.Crypto.P256Signing.sign b.leaf c.scalar m nonce) =
    match C.ecdsa_secp256r1_sha256_sign c.scalar nonce m with
    | None -> ()
    | Some raw -> verifies c (credential b) m (TLS13.Crypto.ECDSAEncoding.encode raw) in
  FStar.Classical.forall_intro_2 one

module R = Atlas.KeySchedule.ActiveNativeReport
module A = Atlas.KeySchedule.ActivePrefix
module V = Atlas.KeySchedule.ClientSignature
module CS = TLS13.Spec.StateMachine
module J = Atlas.KeySchedule.ActiveClientJournal
module Ledger = Atlas.KeySchedule.ActivePrefixTrace

let report (#count:pos) (s:U.provisioning count) (b:binding s) (n:nat)
  (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{V.realizes (B.length b.leaf) 130 A.signature_limit v /\
    V.realizes (B.length (U.public s b.slot)) 130 A.signature_limit v})
  (candidate:A.candidate n) (prior:A.calls n)
  : Lemma (
    A.unmatched input b.leaf v (Some candidate,prior) ==
    A.unmatched input (U.public s b.slot) v (Some candidate,prior)) =
  let t,sigbytes = candidate in
  let m = input t in
  let c = s.cred b.slot in
  verifies c (credential b) m sigbytes;
  V.correspondence (B.length b.leaf) 130 A.signature_limit v b.leaf m sigbytes;
  V.correspondence (B.length c.identity) 130 A.signature_limit v c.identity m sigbytes

let accepted (#count:pos) (s:U.provisioning count) (b:binding s) (n:nat)
  (input:A.cv_input n{forall t. input t == A.input_spec t})
  (v:V.verifier{V.realizes (B.length b.leaf) 130 A.signature_limit v /\
    V.realizes (B.length (U.public s b.slot)) 130 A.signature_limit v})
  (endstate:CS.connection_state) (index:nat) (m:CS.connection_model)
  (prior:list Ledger.stamped{R.fits n prior}) (st:U.state n count)
  : Ghost (A.candidate n)
    (requires J.exact endstate /\ J.journal endstate == Some (endstate.cs_model,Some (index,m)) /\
      Atlas.KeySchedule.ActiveClient.binds_name endstate.cs_model.model_config b.leaf /\
      B.length m.model_handshake.hs_transcript <= n /\
      (st b.slot).seen == R.seen n (s.cred b.slot).verification_point prior [])
    (ensures fun c ->
      A.valid input (U.public s b.slot) v c /\
      TLS13.Spec.StateMachine.Correspondence.transcript_checkpoint_bytes
        TLS13.Spec.StateMachine.KeyIdentifiers.TH_before_CV m.model_handshake == Some (fst c) /\
      (exists cv. m.model_handshake.hs_certificate_verify == Some cv /\
        TLS13.Wire.Semantics.certificateVerify_signature_bytes cv == snd c) /\
      (let next = U.report_state input (U.public s) v st b.slot c in
       (forall (i:P.index count). i <> b.slot ==> next i == st i) /\
       ((next b.slot).bad <==> (st b.slot).bad \/
         (~(st b.slot).exposed /\ ~(exists sid out. L.memP (sid,(s.cred b.slot).verification_point,
           ({N.transcript=fst c;result=out} <: N.signing_attempt)) prior))))) =
  let c = R.report endstate index m (credential b) n input v prior in
  let t,sigbytes = c in
  verifies (credential b) (s.cred b.slot) (input t) sigbytes;
  V.correspondence (B.length b.leaf) 130 A.signature_limit v b.leaf (input t) sigbytes;
  V.correspondence (B.length (U.public s b.slot)) 130 A.signature_limit v (U.public s b.slot) (input t) sigbytes;
  report s b n input v c (st b.slot).seen;
  c
