module Atlas.KeySchedule.ServerFlightReplay

module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.ServerFlight
module Finite = Atlas.KeySchedule.Finite
module Write = Atlas.KeySchedule.WriteReplay
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

#push-options "--fuel 6"
let command_count chain signer capacity sample alg sequence hello traffic =
  match F.signing_result chain signer capacity sample hello with
  | None -> ()
  | Some _ -> ()
#pop-options

let concrete chain signer capacity sample alg sequence =
  let body (hello key:TLS.Types.bytes)
    : GTot (cmds:list Write.command{L.length cmds <= 5}) =
    if L.length key = 32 then (
      let result = commands chain signer capacity sample alg sequence
        (E.to_bytes hello) (E.to_bytes key) in
      command_count chain signer capacity sample alg sequence
        (E.to_bytes hello) (E.to_bytes key);
      result
    ) else [] in
  let table = Finite.tabulate2 16762 32 body [] in
  let f (hello:TLS.Types.bytes) (traffic:TLS.Secrets.secret)
    : cmds:list Write.command{L.length cmds <= 5} =
    table hello (E.unbits traffic) in
  let law (hello:TLS.Types.bytes) (traffic:SSProve.Word.word 256)
    : Lemma (L.length hello <= 16762 ==>
        f hello traffic ==
          commands chain signer capacity sample alg sequence (E.to_bytes hello) (E.decode traffic)) =
    () in
  FStar.Classical.forall_intro (fun hello -> FStar.Classical.forall_intro (law hello));
  f

let bounded f write index initial hello traffic =
  Write.bounded write index initial (f hello traffic)
