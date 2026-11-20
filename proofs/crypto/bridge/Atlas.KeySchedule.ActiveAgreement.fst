module Atlas.KeySchedule.ActiveAgreement

module A = Atlas.KeySchedule.ActivePrefix
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module K = TLS13.Keys
module H = TLS13.Handshake.Spec
module T = TLS13.Types
module M = TLS13.Messages
module W = TLS13.Wire.Spec
module Tr = Atlas.KeySchedule.Transcript
module CP = Atlas.KeySchedule.Checkpoints
module CH = TLS13.Wire.Generated.ClientHello
module SH = TLS13.Wire.Generated.ServerHello
module Fin = TLS13.Wire.Generated.Finished
module L = FStar.List.Tot
module Net = Atlas.KeySchedule.ActiveHandshake

// Each side has its OWN two parsed hellos, not a preselected peer's. The
// suffix fields are the exact bytes appended after SH and after Certificate.
type flight = {
  ch:CH.clientHello;
  sh:SH.serverHello;
  suite:T.cipher_suite;
  through_cert_suffix:B.bytes;
  cv_wire:B.bytes;
  client_public:C.x25519_public;
  server_public:C.x25519_public
}

let hellos (f:flight) : GTot B.bytes =
  B.append (W.serialize_handshake (M.ClientHello f.ch)) (W.serialize_handshake (M.ServerHello f.sh))
let prefix (f:flight) : GTot B.bytes = B.append (hellos f) f.through_cert_suffix
let pre_finished (f:flight) : GTot B.bytes = B.append (prefix f) f.cv_wire
let finished (f:flight) (tag:Fin.finished) : GTot B.bytes =
  B.append (pre_finished f) (W.serialize_handshake (M.Finished tag))

let local_hellos (f:flight) : prop =
  CP.parseback (M.ClientHello f.ch) /\ CP.parseback (M.ServerHello f.sh) /\
  Tr.server_mode f.sh == Some (TLS.Check.WithoutPSK TLS.Types.SHA256) /\
  TLS13.Wire.Semantics.serverHello_cipher_suite f.sh == Some f.suite /\
  CS.client_hello_kex f.ch C.KexX25519 == Some f.client_public /\
  CS.server_hello_kex f.sh == Some (| C.KexX25519,f.server_public |)

let same_hellos (c s:flight) : prop =
  c.ch == s.ch /\ c.sh == s.sh /\ c.suite == s.suite /\
  c.client_public == s.client_public /\ c.server_public == s.server_public

private let parse_prefix (f:flight) : Lemma (requires local_hellos f)
  (ensures Tr.hellos (prefix f) == Some (f.ch,f.sh) /\
    Tr.hellos (pre_finished f) == Some (f.ch,f.sh)) =
  CP.hello_prefix f.ch f.sh f.through_cert_suffix;
  FStar.Seq.append_assoc (hellos f) f.through_cert_suffix f.cv_wire;
  CP.hello_prefix f.ch f.sh (B.append f.through_cert_suffix f.cv_wire)

type local = { messages:flight; seed:C.x25519_private; shared:C.secret }
let client (c:local) : prop =
  local_hellos c.messages /\
  c.messages.client_public == C.x25519_public_from_private c.seed /\
  C.x25519_shared c.seed c.messages.server_public == Some c.shared
let server (s:local) : prop =
  local_hellos s.messages /\
  s.messages.server_public == C.x25519_public_from_private s.seed /\
  C.x25519_shared s.seed s.messages.client_public == Some s.shared

let hs (l:local) : GTot C.secret = K.handshake_secret (K.early_secret B.empty) l.shared
let sht (l:local) : GTot C.secret = K.server_handshake_traffic_secret (hs l) (C.sha256 (hellos l.messages))
let cht (l:local) : GTot C.secret = K.client_handshake_traffic_secret (hs l) (C.sha256 (hellos l.messages))
let mac_key (l:local) : GTot C.secret = K.finished_key (sht l)
let tag (l:local) : GTot Fin.finished = K.finished_verify_data (sht l) (C.sha256 (pre_finished l.messages))
let app (l:local) (fin:Fin.finished) : GTot (C.secret & C.secret) =
  let d = C.sha256 (finished l.messages fin) in
  let master = K.master_secret (hs l) in
  K.client_application_traffic_secret master d, K.server_application_traffic_secret master d

let observation (point:B.bytes_of_len 64) (l:local) (fin:Fin.finished) : GTot Net.agreement =
  let (ck,sk) = app l fin in
  { Net.leaf_point=point; suite=l.messages.suite;
    client_share=l.messages.client_public; server_share=l.messages.server_public;
    through_finished=finished l.messages fin; client_hs=cht l; server_hs=sht l;
    app={Net.client_app=ck; server_app=sk} }

let key_agreement (c s:local)
  : Lemma (requires client c /\ server s /\
     (prefix c.messages == prefix s.messages \/ pre_finished c.messages == pre_finished s.messages))
    (ensures same_hellos c.messages s.messages /\ c.shared == s.shared /\
      hs c == hs s /\ sht c == sht s /\ cht c == cht s) =
  parse_prefix c.messages;
  parse_prefix s.messages;
  C.lemma_x25519_shared_agreement c.seed s.seed c.messages.client_public s.messages.server_public

// Single credential. Keep attempts and Finished production separate: a server
// that signed might be interrupted before computing Finished. Most recent first.
type production = | Signed : sid:nat -> s:local -> production | MadeFinished : sid:nat -> s:local -> production

let rec audit (point:B.bytes_of_len 64) (prior:list production) : GTot Net.audit (decreases prior) =
  match prior with
  | [] -> []
  | Signed _ _::rest -> audit point rest
  | MadeFinished i s::rest -> (i,Net.Server,observation point s (tag s))::audit point rest

let rec prior_match (point:B.bytes_of_len 64) (prior:list production) (i:nat) (s:local)
  : Lemma (requires L.memP (MadeFinished i s) prior)
    (ensures Net.found Net.Server (observation point s (tag s)) (audit point prior)) (decreases prior) =
  match prior with
  | [] -> ()
  | Signed _ _::rest -> prior_match point rest i s
  | MadeFinished j l::rest -> if j <> i || l <> s then prior_match point rest i s
let rec legitimate (prior:list production) : prop =
  match prior with
  | [] -> True
  | Signed _ s::rest | MadeFinished _ s::rest -> server s /\ legitimate rest

let rec signer (c:local) (prior:list production) : GTot (r:option (nat & local){
    forall i s. r == Some (i,s) ==> L.memP (Signed i s) prior /\
      A.input_spec (prefix c.messages) == A.input_spec (prefix s.messages)}) (decreases prior) =
  match prior with
  | [] -> None
  | Signed i s::rest ->
    if A.input_spec (prefix c.messages) = A.input_spec (prefix s.messages)
    then Some (i,s) else signer c rest
  | _::rest -> signer c rest

let rec producer (c:local) (prior:list production) : GTot (r:option (nat & local){
    forall i s. r == Some (i,s) ==> L.memP (MadeFinished i s) prior /\
      mac_key c == mac_key s /\ C.sha256 (pre_finished c.messages) == C.sha256 (pre_finished s.messages)})
    (decreases prior) =
  match prior with
  | [] -> None
  | MadeFinished i s::rest ->
    if mac_key c = mac_key s && C.sha256 (pre_finished c.messages) = C.sha256 (pre_finished s.messages)
    then Some (i,s) else producer c rest
  | _::rest -> producer c rest

private let rec search_complete (c:local) (prior:list production)
  : Lemma (ensures
    (forall i s. L.memP (Signed i s) prior ==>
      (legitimate prior ==> server s) /\
      (A.input_spec (prefix c.messages) == A.input_spec (prefix s.messages) ==> Some? (signer c prior))) /\
    (forall i s. L.memP (MadeFinished i s) prior ==>
      (legitimate prior ==> server s) /\
      (mac_key c == mac_key s /\ C.sha256 (pre_finished c.messages) == C.sha256 (pre_finished s.messages)
       ==> Some? (producer c prior))))
    (decreases prior) =
  match prior with
  | [] -> ()
  | Signed _ _::rest | MadeFinished _ _::rest -> search_complete c rest

type result =
  | Agreement : sid:nat -> local -> result
  | FreshSignature
  | HashCollision : B.bytes -> B.bytes -> result
  | FreshFinished : signing_sid:nat -> local -> result

let classify (c:local) (prior:list production) : GTot result =
  match signer c prior with
  | None -> FreshSignature
  | Some (i,s) ->
    if prefix c.messages <> prefix s.messages then HashCollision (prefix c.messages) (prefix s.messages)
    else match producer c prior with
    | None -> FreshFinished i s
    | Some (j,p) ->
      if pre_finished c.messages <> pre_finished p.messages then
        HashCollision (pre_finished c.messages) (pre_finished p.messages)
      else Agreement j p

// Trace-level authentication alternative, NOT a hardness assumption on the
// probability of its cases. The signer and Finished producer may be different.
let evidence (leaf sigbytes:B.bytes) (c:local) (fin:Fin.finished) (prior:list production) : prop =
  match classify c prior with
    | Agreement i s -> L.memP (MadeFinished i s) prior /\ same_hellos c.messages s.messages /\
      c.shared == s.shared /\ cht c == cht s /\ sht c == sht s /\ fin == tag s /\
      finished c.messages fin == finished s.messages (tag s) /\ app c fin == app s (tag s)
    | FreshSignature ->
      C.verify_signature T.Ecdsa_secp256r1_sha256 leaf (A.input_spec (prefix c.messages)) sigbytes /\
      (forall i s. L.memP (Signed i s) prior ==>
        A.input_spec (prefix c.messages) <> A.input_spec (prefix s.messages))
    | HashCollision x y -> x <> y /\ C.sha256 x == C.sha256 y
    | FreshFinished i s -> L.memP (Signed i s) prior /\ prefix c.messages == prefix s.messages /\
      c.shared == s.shared /\ sht c == sht s /\ cht c == cht s /\ fin == tag c /\
      fin == C.hmac_sha256 (mac_key c) (C.sha256 (pre_finished c.messages)) /\
      (forall j p. L.memP (MadeFinished j p) prior ==> mac_key c <> mac_key p \/
        C.sha256 (pre_finished c.messages) <> C.sha256 (pre_finished p.messages))

let authentication (leaf sigbytes:B.bytes) (c:local) (fin:Fin.finished) (prior:list production)
  : Lemma (requires client c /\ legitimate prior /\
    C.verify_signature T.Ecdsa_secp256r1_sha256 leaf (A.input_spec (prefix c.messages)) sigbytes /\
    H.verify_finished (sht c) (C.sha256 (pre_finished c.messages)) fin)
  (ensures evidence leaf sigbytes c fin prior) =
  search_complete c prior;
  match signer c prior with
  | None -> ()
  | Some (_,s) ->
    if prefix c.messages <> prefix s.messages then A.digest_collision (prefix c.messages) (prefix s.messages)
    else (
      key_agreement c s;
      FStar.Seq.lemma_eq_elim fin (tag c);
      match producer c prior with
      | None -> ()
      | Some (_,p) ->
        if pre_finished c.messages = pre_finished p.messages then key_agreement c p
    )

let monitor (point:B.bytes_of_len 64) (leaf sigbytes:B.bytes) (c:local)
  (fin:Fin.finished) (prior:list production)
  : Lemma (requires evidence leaf sigbytes c fin prior)
    (ensures Agreement? (classify c prior) ==>
      Net.found Net.Server (observation point c fin) (audit point prior)) =
  match classify c prior with | Agreement i s -> prior_match point prior i s | _ -> ()
