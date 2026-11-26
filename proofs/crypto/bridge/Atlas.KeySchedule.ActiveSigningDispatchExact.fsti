module Atlas.KeySchedule.ActiveSigningDispatchExact

module BS = Atlas.KeySchedule.ActiveBufferedSigner
module S = Atlas.KeySchedule.ActiveSigningLaw
module Q = Atlas.KeySchedule.ActiveServerSignQuantum
module Src = Atlas.KeySchedule.ActiveAuthBranches
module B = TLS13.Bytes
module D = SSProve.Distribution

val exact (#n:nat) (f cv:S.input n) (src:Src.source)
  (ep:BS.endpoint{B.length ep.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (chain:B.bytes{BS.ready ep fuel src chain}) (av cap:nat) (fail:D.weight) :
  Lemma (S.law f src ep fuel av cap fail == BS.native ep fuel src chain av cap (Q.concrete ep.conn fuel av cap) cv fail)

val same_credential (#n:nat) (f:S.input n) (a:Src.source) (b:Src.source{a.cred == b.cred})
  (ep:BS.endpoint{B.length ep.conn.cs_model.model_handshake.hs_transcript <= n})
  (fuel:pos) (av cap:nat) (fail:D.weight) :
  Lemma (S.law f a ep fuel av cap fail == S.law f b ep fuel av cap fail)
