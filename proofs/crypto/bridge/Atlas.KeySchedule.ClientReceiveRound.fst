module Atlas.KeySchedule.ClientReceiveRound

module B = TLS13.Bytes
module CT = TLS13.Impl.Client.Types
module HT = TLS13.Impl.Client.HandshakeTrace
module E = Atlas.KeySchedule.Encoding
module Run = Atlas.KeySchedule.ClientReceiveController
module Receive = Atlas.KeySchedule.ClientReceive
module Input = Atlas.KeySchedule.ClientInput
module Auth = Atlas.KeySchedule.ClientAuthenticationInput
module Local = Atlas.KeySchedule.ClientAuthenticationLocal
module Flight = Atlas.KeySchedule.ClientFinished
module BufferedFlight = Atlas.KeySchedule.ClientFlight
module Transport = Atlas.KeySchedule.ClientReceiveTransport
module BN = TLS13.Impl.Client.Driver.BufferedNetwork
module BS = Common.BufferedStream
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

private let rec encoded_count (chunks:list B.bytes)
  : Lemma (L.length (L.map E.from_bytes chunks) == L.length chunks)
      (decreases chunks)
  = match chunks with | [] -> () | _::rest -> encoded_count rest

let drained before step =
  BufferedFlight.empty_drain step.HT.before step.HT.after

let network fuel input_limit transcript_limit alg sequence hostname certificate signature more read
  decoders finished build traffic before st0 st1 old_network network old_app app execution =
  let decode = decoders sequence in
  Transport.input_matches st0 before.received before.pending execution;
  Receive.messages_realize input_limit alg sequence decode;
  Input.actual input_limit transcript_limit alg sequence more read before.read_index
    (Receive.messages decode) finished traffic st0 st1 before.received before.pending
    old_network network old_app app execution;
  Receive.actual input_limit transcript_limit alg sequence more read before.read_index decode finished traffic
    st0 st1 before.received before.pending old_network network old_app app execution;
  Auth.actual input_limit transcript_limit alg sequence more read before.read_index decode finished build traffic
    st0 st1 before.received before.pending old_network network old_app app execution;
  Transport.actual input_limit transcript_limit alg sequence more read before.read_index decode finished traffic
    st0 st1 before.received before.pending old_network network old_app app execution;
  encoded_count (Ghost.reveal execution.BN.completed_drive_read_chunks);
  match execution.completed_drive_outcome with
  | BS.DriveYield _ _ _ _ | BS.DriveReject _ _ _ | BS.DriveExhausted -> ()
  | _ -> false_elim ()

let local fuel hostname anchors time capacity certificate key_limit input_limit signature_limit signature
  more read decoders finished build traffic before step =
  Local.actual hostname anchors time capacity certificate key_limit input_limit signature_limit signature step;
  Flight.receiving_local step;
  match step.HT.action with
  | HT.Local action _ _ ->
    if action.ready_local_processed then Flight.authentication_frame step
  | _ -> false_elim ()
