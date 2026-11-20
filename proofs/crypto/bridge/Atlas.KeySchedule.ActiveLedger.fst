module Atlas.KeySchedule.ActiveLedger

module G = Atlas.KeySchedule.ActiveAgreement
module N = Atlas.KeySchedule.ActiveHandshake
module L = FStar.List.Tot
module B = TLS13.Bytes
module Fin = TLS13.Wire.Generated.Finished

// Newest first. Key by the actual signing point, not server ID, name or DER.
type ledger = list (N.point & G.production)

let rec project (target:N.point) (xs:ledger) : Tot (list G.production) (decreases xs) =
  match xs with
  | [] -> []
  | (key,e)::tl -> if key = target then e::project target tl else project target tl

let rec member (target:N.point) (e:G.production) (xs:ledger)
  : Lemma (L.memP e (project target xs) <==> L.memP (target,e) xs) (decreases xs) =
  match xs with | [] -> () | _::tl -> member target e tl

let rec productions (xs:ledger) : GTot N.audit (decreases xs) =
  match xs with
  | [] -> []
  | (key,G.MadeFinished i s)::tl ->
    (i,N.Server,G.observation key s (G.tag s))::productions tl
  | _::tl -> productions tl

let rec found (target:N.point) (v:N.agreement{v.leaf_point == target}) (xs:ledger)
  : Lemma (N.found N.Server v (productions xs) ==
           N.found N.Server v (G.audit target (project target xs))) (decreases xs) =
  match xs with
  | [] -> ()
  | (_,G.Signed _ _)::tl | (_,G.MadeFinished _ _)::tl -> found target v tl

let rec legitimate (xs:ledger) : prop =
  match xs with
  | [] -> True
  | (_,G.Signed _ s)::tl | (_,G.MadeFinished _ s)::tl -> G.server s /\ legitimate tl

let rec projected_legitimate (target:N.point) (xs:ledger)
  : Lemma (requires legitimate xs) (ensures G.legitimate (project target xs)) (decreases xs) =
  match xs with
  | [] -> ()
  | (_,G.Signed _ _)::tl | (_,G.MadeFinished _ _)::tl -> projected_legitimate target tl

// Transport the local alternatives to a chronological multi-credential ledger.
// In particular, signing the same message under another key does not prevent
// a fresh-message signature witness under this key.
let classify (target:N.point) (xs:ledger) (leaf sigbytes:B.bytes) (c:G.local) (fin:Fin.finished)
  : Lemma (requires legitimate xs /\ G.client c /\
      TLS13.Crypto.Spec.verify_signature TLS13.Types.Ecdsa_secp256r1_sha256 leaf
        (Atlas.KeySchedule.ActivePrefix.input_spec (G.prefix c.messages)) sigbytes /\
      TLS13.Crypto.Spec.certificate_raw_public_key leaf == Some (TLS13.Crypto.RawKey.RawP256 target) /\
      TLS13.Handshake.Spec.verify_finished (G.sht c)
        (TLS13.Crypto.Spec.sha256 (G.pre_finished c.messages)) fin)
    (ensures (
      let prior = project target xs in
      G.evidence leaf sigbytes c fin prior /\
      (match G.classify c prior with
       | G.Agreement i s -> L.memP (target,G.MadeFinished i s) xs /\
         N.found N.Server (G.observation target c fin) (productions xs)
       | G.FreshSignature -> forall (i:nat) (s:G.local). L.memP (target,G.Signed i s) xs ==>
         Atlas.KeySchedule.ActivePrefix.input_spec (G.prefix c.messages) <>
         Atlas.KeySchedule.ActivePrefix.input_spec (G.prefix s.messages)
       | _ -> True))) =
  let prior = project target xs in
  projected_legitimate target xs;
  G.authentication leaf sigbytes c fin prior;
  G.monitor target leaf sigbytes c fin prior;
  found target (G.observation target c fin) xs;
  match G.classify c prior with
  | G.Agreement i s -> member target (G.MadeFinished i s) xs
  | G.FreshSignature ->
    FStar.Classical.forall_intro_2 (fun (i:nat) (s:G.local) -> member target (G.Signed i s) xs)
  | _ -> ()
