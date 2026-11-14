module Atlas.KeySchedule.Transcript

module B = TLS13.Bytes
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite
module Check = TLS.Check
module Types = TLS.Types
module Ser = TLS13.Impl.Serializer.Handshake
module Sem = TLS13.Wire.Semantics
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let concrete limit =
  let mode_table = F.tabulate limit (fun bytes -> mode (E.to_bytes bytes)) None in
  let share_table = F.tabulate limit (fun bytes -> shares (E.to_bytes bytes)) None in
  let parse = { Check.mode=mode_table; Check.binder=(fun _ -> None); Check.shares=share_table } in
  let law (bytes:Types.bytes) : Lemma
      (L.length bytes <= limit ==>
        parse.mode bytes == mode (E.to_bytes bytes) /\
        parse.shares bytes == shares (E.to_bytes bytes) /\
        parse.binder bytes == None) = () in
  FStar.Classical.forall_intro law;
  parse

let canonical_no_psk random key session group suite =
  assert (server_mode (Ser.poc_canonical_sh random key session group suite) ==
    Some (Check.WithoutPSK Types.SHA256)) by
    (FStar.Tactics.norm [delta_only [
      `%server_mode; `%Ser.poc_canonical_sh; `%Sem.serverHello_body;
      `%selects_psk; `%L.existsb]; iota; zeta];
     FStar.Tactics.smt ())

let rejects_selected_psk sh body = ()
