module Atlas.KeySchedule.ActiveAppOfferExponents

// Every client share recorded in the control ledger has a resident Core
// exponent. The fact mentions only the public control and the Core state,
// so the Core-only continuation after a divergence can maintain it.
module C = Atlas.KeySchedule.ActiveAppController
module Start = Atlas.KeySchedule.ActiveAppStartupLedger
module Hist = Atlas.KeySchedule.ActiveAppPeerHistory
module Primary = Atlas.KeySchedule.ActiveAppClientPrimaryDH
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module Grown = Atlas.KeySchedule.ActiveAppGrownExponents
module Proj = Atlas.KeySchedule.ActiveTraceProjection
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module DH = Atlas.KeySchedule.DH
module DB = TLS.Components
module CS = TLS13.Spec.StateMachine
module L = FStar.List.Tot

let keyed (o:Start.offers) (db:DB.state) =
  forall (id:N.sid) (v:CS.handshake_start). L.mem (id,v) o ==>
    Some? (db.exponents (DH.encode v.CS.start_client_key_share_public))

let rec check (o:Start.offers) (db:DB.state) : Tot (b:bool{b <==> keyed o db}) (decreases o) =
  match o with | [] -> true | (id,v)::rest ->
    let here = Some? (db.exponents (DH.encode v.CS.start_client_key_share_public)) in
    let tail = check rest db in
    here && tail

let grow (o:Start.offers) (db u:DB.state) :
  Lemma (requires keyed o db /\ Grown.grown db u) (ensures keyed o u) = ()

let synchronized (e:C.setup) (z:C.joint e) : Lemma (keyed (C.pc e z).C.offers (snd z)) =
  let st,db = z in let ts = st.Atlas.KeySchedule.ActiveChronology.past in
  let one (id:N.sid) (v:CS.handshake_start) : Lemma (L.mem (id,v) (Start.offers_at ts) ==>
    Some? (db.exponents (DH.encode v.CS.start_client_key_share_public))) =
    introduce _ ==> _ with (
      let w : N.agreement = {N.leaf_point=TLS13.Bytes.zeros 64;suite=TLS13.Types.TLS_AES_128_GCM_SHA256;
        client_share=v.CS.start_client_key_share_public;server_share=v.CS.start_client_key_share_public;
        through_finished=TLS13.Bytes.zeros 64;client_hs=TLS13.Bytes.zeros 32;server_hs=TLS13.Bytes.zeros 32;
        app={N.client_app=TLS13.Bytes.zeros 32;server_app=TLS13.Bytes.zeros 32}} in
      Primary.receipt ts id v w;
      assert (Slot.slot e.C.dh db (DH.encode v.CS.start_client_key_share_public))) in
  FStar.Classical.forall_intro_2 one
