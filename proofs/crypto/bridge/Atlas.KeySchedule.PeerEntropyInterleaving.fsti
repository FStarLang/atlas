module Atlas.KeySchedule.PeerEntropyInterleaving

module B = TLS13.Bytes
module CH = TLS13.Impl.Client.HandshakeTrace
module RT = TLS13.Crypto.RandomTrace
module Public = Atlas.KeySchedule.PeerPublicClientHello
module Transport = Atlas.KeySchedule.PeerTransport
module Peer = Atlas.KeySchedule.PeerHandshakeProgram
module L = FStar.List.Tot

let client_step (step:CH.step) : RT.trace =
  snd (L.splitAt (L.length step.history) step.final_history)

let rec client_draws (steps:list CH.step) : Tot RT.trace (decreases steps) =
  match steps with
  | [] -> []
  | first::rest -> L.append (client_step first) (client_draws rest)

let rec draws (turns:list Transport.turn) : Tot RT.trace (decreases turns) =
  match turns with
  | [] -> []
  | Transport.Client step::rest -> L.append (client_step step) (draws rest)
  | Transport.Server step::rest ->
    L.append (TLS13.Impl.Server.HandshakeTrace.step_draws step.action) (draws rest)

val actual (identity secret:B.bytes) (r:Public.execution) (turns:list Transport.turn)
  : Lemma
      (requires Public.valid identity secret r /\
        r.client_steps == Transport.client_steps turns /\ r.server_steps == Transport.server_steps turns /\
        Transport.admissible B.empty B.empty B.empty B.empty turns)
      (ensures Peer.whole_history r (draws turns) /\ Peer.recorded r (draws turns))
