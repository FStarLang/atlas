module Atlas.KeySchedule.ActiveSigningDispatchExact

module Q = Atlas.KeySchedule.ActiveServerSignQuantum
module BS = Atlas.KeySchedule.ActiveBufferedSigner
module S = Atlas.KeySchedule.ActiveSigningLaw

module Call = Atlas.KeySchedule.ActiveSigningCall
module Sign = Atlas.KeySchedule.Signing
module Prefix = Atlas.KeySchedule.ActivePrefix

let exact #n f cv src ep fuel chain av cap fail =
  let r = Q.concrete ep.conn fuel av cap in let t = ep.conn.cs_model.model_handshake.hs_transcript in
  let left = S.run f src ep fuel av cap in
  let one (v:option Sign.nonce) : Lemma (BS.resume ep r (Call.observed src.signer (cv t) v) == Some (left v)) =
    let a = S.sample f src ep fuel av cap v in
    let reply = Call.observed src.signer (Prefix.input_spec t) v in
    assert (S.replay f ep.conn fuel av cap reply == r reply);
    assert (BS.resume ep r reply == Some a) in
  FStar.Classical.forall_intro one;
  BS.native_map ep fuel src chain av cap r cv fail left;
  let draws = Atlas.KeySchedule.ActiveCredentialProgram.signing_draw Prefix.signing_nonces fail in
  SSProve.Distribution.bind_ext draws (fun v -> SSProve.Distribution.Return (left v))
    (fun v -> SSProve.Distribution.Return (S.run f src ep fuel av cap v));
  assert (S.law f src ep fuel av cap fail == SSProve.Distribution.map left draws)

let same_credential #n f a b ep fuel av cap fail =
  let t = ep.conn.cs_model.model_handshake.hs_transcript in
  let left = S.run f a ep fuel av cap in let right = S.run f b ep fuel av cap in
  let one (v:option Sign.nonce) : Lemma (left v == right v) =
    (match v with | None -> () | Some nonce -> assert (a.signer.sign (f t) nonce == b.signer.sign (f t) nonce));
    assert (Call.observed a.signer (f t) v == Call.observed b.signer (f t) v);
    let _ = S.sample f a ep fuel av cap v in let _ = S.sample f b ep fuel av cap v in () in
  FStar.Classical.forall_intro one;
  let draws = Atlas.KeySchedule.ActiveCredentialProgram.signing_draw Prefix.signing_nonces fail in
  let l = S.law f a ep fuel av cap fail in let r = S.law f b ep fuel av cap fail in
  SSProve.Distribution.bind_ext draws (fun v -> SSProve.Distribution.Return (S.run f a ep fuel av cap v))
    (fun v -> SSProve.Distribution.Return (S.run f b ep fuel av cap v))
