module Atlas.KeySchedule.ActiveRefreshChain

open ASN1.Base
open LowParse.Tot.Combinators
module Id = ASN1.Spec.IdentifierU32
module Enc = ASN1.Spec.IdentifierU32.Enc
module ILC = ASN1.Spec.ILC
module I = ASN1.Spec.Interpreter
module X = TLS13.Wire.Generated.X509
module XP = TLS13.X509.Profile
module B = TLS13.Bytes
module C = TLS13.Crypto.Spec
module N = Atlas.KeySchedule.ActiveHandshake
module CS = TLS13.Spec.StateMachine
module F = Atlas.KeySchedule.ActiveFinishedCut
module ST = TLS13.Impl.Server.Types
module Select = Atlas.KeySchedule.ActivePairRefreshSelect
module Flight = Atlas.KeySchedule.ServerFlight

private let identifier (b:bytes{Seq.length b == 0}) :
  Lemma (parse Id.parse_asn1_identifier_U32 b == None) =
  Enc.parse_asn1_identifier_U32_consumed b;
  match parse Id.parse_asn1_identifier_U32 b with
  | None -> ()
  | Some (id,_) -> let MK_ASN1_ID _ _ n = id in
    assert (Seq.length (Enc.asn1_id_enc id) > 0)

private let tagged (id:asn1_id_t) (#ack:asn1_content_k) (p:asn1_weak_parser (asn1_content_t ack))
  (b:bytes{Seq.length b == 0}) : Lemma (parse (ILC.parse_asn1_ILC id p) b == None) =
  let pf = Id.parse_asn1_identifier_U32 `parse_filter` (fun id' -> id' = id) in
  identifier b;
  parse_filter_eq Id.parse_asn1_identifier_U32 (fun id' -> id' = id) b;
  nondep_then_eq pf (ILC.parse_asn1_LC p) b;
  parse_synth_eq (pf `nondep_then` ILC.parse_asn1_LC p) snd b

let nonempty (b:B.bytes{Some? (C.certificate_raw_public_key b)}) : Lemma (0 < B.length b) =
  if B.length b = 0 then (
    tagged X.id_Certificate (I.asn1_content_as_parser X.c_Certificate) b;
    assert (XP.parse_full X.k_Certificate b == None);
    TLS13.X509.KeySpec.Def.certificate_raw_public_key_def b)

let configured (st:CS.connection_state) (point:N.point) :
  Lemma (requires ST.server_state_core_correct st /\ F.provisioned st point)
    (ensures exists (chain:Flight.chain). Select.certificate st == Some chain) =
  let Some cfg = st.cs_model.model_config.config_server in
  nonempty cfg.server_certificate_chain;
  introduce exists (chain:Flight.chain). Select.certificate st == Some chain with cfg.server_certificate_chain and ()

module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Start = Atlas.KeySchedule.ActiveSessionStart
module Src = Atlas.KeySchedule.ActiveSigningSource
module Server = Atlas.KeySchedule.ActiveServerProvisioning
module P = Atlas.KeySchedule.ActiveTraceProjection

let projected (k:N.kernel E.local) (v:N.kernel CS.connection_state{P.setup E.project k v /\
  Server.initializes v /\ Src.initializes v})
  (st:T.state E.local{T.invariant k st /\ P.steps (Src.contract v) (P.trace E.project st.past)}) (i:N.sid)
  (c:N.cell E.local{st.world.at i == Some c /\ c.side == N.Server /\ c.live}) :
  Lemma (Some? c.intended /\ F.provisioned c.local.conn (Some?.v c.intended)) =
  match Chain.last i st.past with
  | None ->
    assert (Start.fresh k st.world st.past i);
    eliminate exists name. Start.from k c name with (
      match N.lookup name k.credentials with | None -> false_elim () | Some cred ->
        eliminate forall nm cr. N.lookup nm v.credentials == Some cr ==>
          F.provisioned (v.init_server nm cr) cr.N.verification_point with name cred)
  | Some (_,_,_,_) ->
    assert (Chain.slot st.world st.past i);
    let ts = P.trace E.project st.past in
    P.last E.project i st.past; P.starts E.project k v st.past; P.chain E.project st.past;
    Src.valid_positive k st.past; Src.trace_positive E.project st.past;
    Src.derive_steps v ts; Server.resumed v ts i c.intended c.local.conn

let live (k:N.kernel E.local) (v:N.kernel CS.connection_state{P.setup E.project k v /\
  Server.initializes v /\ Src.initializes v /\ P.implements k E.project (Src.contract v)})
  (st:T.state E.local{T.invariant k st}) (i:N.sid)
  (c:N.cell E.local{st.world.at i == Some c /\ c.side == N.Server /\ c.live}) :
  Lemma (Some? c.intended /\ F.provisioned c.local.conn (Some?.v c.intended)) =
  P.project_steps E.project (Src.contract v) k st.past; projected k v st i c
