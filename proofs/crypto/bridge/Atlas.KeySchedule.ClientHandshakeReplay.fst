module Atlas.KeySchedule.ClientHandshakeReplay

module HT = TLS13.Impl.Client.HandshakeTrace
module E = Atlas.KeySchedule.Encoding
module Run = Atlas.KeySchedule.ClientReceiveController
module Journal = Atlas.KeySchedule.ClientReceiveJournal
module Completion = Atlas.KeySchedule.ClientReceiveCompletion

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let actual fuel input_limit transcript_limit alg hostname anchors time capacity certificate
  key_limit signature_input_limit signature_limit signature more read decoders finished build output
  write write_index initial before client server st0 after middle history final_history steps last =
  Journal.actual fuel input_limit transcript_limit alg hostname anchors time capacity certificate
    key_limit signature_input_limit signature_limit signature more read decoders finished build server
    before st0 after middle history final_history steps last;
  let receiving = Run.run fuel hostname certificate signature more read decoders finished build (E.encode server) before in
  Completion.actual transcript_limit alg 0 output client server write write_index fuel receiving
    st0 after middle history final_history steps last;
  E.bytes_inverse (HT.received (E.to_bytes before.Run.received) steps)
