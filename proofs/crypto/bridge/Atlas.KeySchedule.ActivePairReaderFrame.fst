module Atlas.KeySchedule.ActivePairReaderFrame

module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module Pair = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase

#set-options "--z3rlimit 10"

noeq type frame (l:Type0) (client:N.sid) = {
  world:N.world l;
  cell:c:N.cell l{world.at client == Some c /\ c.live /\ c.side == N.Client};
  offered:nat;
  cap:n:nat{n <= world.output_left};
  remaining:nat
}

let select (#l:Type0) (client server:N.sid) (blank:l) (cut:I.boundary l) : option (frame l client) =
  match Mon.boundary (Pair.redact client server blank cut) with
  | I.Ended _ -> None
  | I.DriveAt w i offered cap remaining ->
    if i <> client || cap > w.output_left || w.work_left = 0 then None else
    match w.at client with
    | Some c -> if c.live && c.side = N.Client then Some {world=w;cell=c;offered;cap;remaining} else None
    | None -> None

let exact (#l:Type0) (client server:N.sid) (blank:l) (w:N.world l)
  (c:N.cell l{w.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= w.output_left}) (remaining:nat) :
  Lemma (requires w.work_left > 0)
    (ensures (match select client server blank (I.DriveAt w client offered cap remaining) with
      | None -> False
      | Some f -> f.offered == offered /\ f.cap == cap /\ f.remaining == remaining /\
        f.cell == {c with local=blank} /\ I.agrees (Pair.pair client server) (Mon.erase w) f.world)) =
  let shadow = Pair.table client server blank w in
  let one (i:N.sid) : Lemma (I.slot (Pair.pair client server i) (w.at i) (shadow.at i)) =
    match w.at i with | Some _ | None -> () in
  FStar.Classical.forall_intro one

open Atlas.KeySchedule.ActivePairReaderState

noeq type machine (l s:Type0) (client:N.sid) =
  | Inside : frame l client -> reader -> pc:cursor s{not (Resume? pc)} -> machine l s client
  | Outside : s -> machine l s client

let pack (#l #s:Type0) (#client:N.sid) (f:frame l client) (r:reader) (pc:cursor s) : machine l s client =
  match pc with | Resume st -> Outside st | Open | CheckTag _ | CommitRead _ -> Inside f r pc

let initial (#s:Type0) : pc:cursor s{not (Resume? pc)} = Open

let advance (#l #s:Type0) (#client:N.sid) (f:frame l client) (r:reader)
  (pc:cursor s{not (Resume? pc)}) (next:bounded_successor r pc) :
  m:machine l s client{match m with | Outside _ -> True | Inside frame reader cursor ->
    frame == f /\ reader == r /\ rank cursor < rank pc /\
    (match cursor with | CommitRead post -> sequence_bound (r.pre.seq+1) post | _ -> True)} =
  match next with | Resume st -> Outside st | Open | CheckTag _ | CommitRead _ -> Inside f r next
