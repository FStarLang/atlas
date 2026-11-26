module Atlas.KeySchedule.ActivePairFlightBoundary

module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActivePairInterleaving
module V = Atlas.KeySchedule.ActivePairReaderState
module Writer = Atlas.KeySchedule.ActivePairWriterState
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase

noeq type boundary (l:Type0) = {
  client_state:V.result;
  server_state:Writer.progress;
  cut:I.boundary l
}

let client_next (#l:Type0) (server:Writer.progress) (post:V.result) (cut:I.boundary l) : boundary l =
  {client_state=post;server_state=server;cut}
let server_next (#l:Type0) (client:V.result) (post:Writer.progress) (cut:I.boundary l) : boundary l =
  {client_state=client;server_state=post;cut}

module Hello = Atlas.KeySchedule.ActivePairHelloGame
module Commit = Atlas.KeySchedule.ActivePairFlightCommit
module D = SSProve.Distribution

let after_hello (ticks:pos) (out:Hello.receipt) =
  match out.issued,out.reply with
  | Some (_,raw),N.Output _ N.Running ->
    if ticks > 1 then Writer.Live {phase=Writer.InstallWrite;ticks=ticks-1;transcript=raw} else Writer.Closed
  | _ -> Writer.Closed

let initial_boundary (#l:Type0) (client server:N.sid) (blank:l) (c:V.result) (ticks:pos)
  (out:Hello.receipt) (z:I.boundary l) =
  server_next c (after_hello ticks out) (Mon.boundary (Mask.redact client server blank z))

let start (#l:Type0) (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (c:V.result) (ticks:pos) (remaining:nat) (shadow:N.world l) (cell:N.cell l)
  (offered:nat) (cap:nat{cap <= shadow.output_left}) (out:Hello.receipt) : D.dist (boundary l) =
  match out.issued,out.reply with
  | Some _,N.Output _ _ ->
    let u = Commit.commit shadow server cell offered cap (min b.per_drive shadow.work_left) blank true out.reply in
    D.map (initial_boundary client server blank c ticks out)
      (I.until (Mask.pair client server) b k a remaining u)
  | _ -> D.Abort

let start_expect (#l:Type0) (client server:N.sid) (blank:l) (b:N.limits) (k:N.kernel l) (a:N.strategy)
  (c:V.result) (ticks:pos) (remaining:nat) (shadow:N.world l) (cell:N.cell l)
  (offered:nat) (cap:nat{cap <= shadow.output_left}) (out:Hello.receipt{Some? out.issued /\ N.Output? out.reply})
  (test:boundary l -> Tot FStar.Real.real) (value:I.boundary l -> Tot FStar.Real.real) :
  Lemma (requires forall z. value z == test (initial_boundary client server blank c ticks out z))
    (ensures (let u = Commit.commit shadow server cell offered cap (min b.per_drive shadow.work_left) blank true out.reply in
      D.expect (start client server blank b k a c ticks remaining shadow cell offered cap out) test ==
      D.expect (I.until (Mask.pair client server) b k a remaining u) value)) =
  let u = Commit.commit shadow server cell offered cap (min b.per_drive shadow.work_left) blank true out.reply in
  match out.issued,out.reply with | Some _,N.Output _ _ ->
    D.expect_map_as (I.until (Mask.pair client server) b k a remaining u)
      (initial_boundary client server blank c ticks out) test value

let issue (#l #s:Type0) (client server:N.sid) (blank:l) (cut:I.boundary l)
  (go:(shadow:N.world l -> N.cell l -> nat -> cap:nat{cap <= shadow.output_left} -> nat -> s)) : option s =
  match Mon.boundary (Mask.redact client server blank cut) with
  | I.Ended _ -> None
  | I.DriveAt shadow id offered cap remaining ->
    if id <> server || cap > shadow.output_left || shadow.work_left = 0 then None else
    match shadow.at server with
    | None -> None
    | Some cell -> if cell.live && cell.side = N.Server then Some (go shadow cell offered cap remaining) else None

let dispatch (#l #s:Type0) (client server:N.sid) (blank:l) (raw:boundary l)
  (stop:unit -> s) (other:boundary l -> s)
  (read:Writer.progress -> V.reader -> I.boundary l -> option s)
  (write:V.result -> Writer.writer -> I.boundary l -> option s) =
  let z = {raw with cut=Mon.boundary (Mask.redact client server blank raw.cut)} in
  let c = z.client_state in let w = z.server_state in
  match z.cut with
  | I.Ended _ -> stop ()
  | I.DriveAt _ id _ _ _ ->
    let owned = if id = client then
      (match c.projection with | None -> None | Some pre ->
        match V.prepare c.pc pre c.physical' c.ahead' with
        | None -> None | Some r -> read w r z.cut)
      else if id = server then (match w with | Writer.Live v -> write c v z.cut | _ -> None) else None in
    match owned with | Some r -> r | None -> other z

let dispatch_writer (#l #s:Type0) (w:Writer.writer) (client server:N.sid) (blank:l) (raw:boundary l)
  (stop:unit -> s) (other:boundary l -> s)
  (read:Writer.progress -> V.reader -> I.boundary l -> option s)
  (write:V.result -> Writer.writer -> I.boundary l -> option s) (v:s) :
  Lemma (requires (let cut = Mon.boundary (Mask.redact client server blank raw.cut) in client =!= server /\
    raw.server_state == Writer.Live w /\ (match cut with | I.DriveAt _ id _ _ _ -> id == server | _ -> False) /\
    write raw.client_state w cut == Some v))
    (ensures dispatch client server blank raw stop other read write == v) =
  let I.DriveAt _ _ _ _ _ = Mon.boundary (Mask.redact client server blank raw.cut) in ()

let mapped_some (#a #b:Type0) (f:a -> b) (o:option a) (v:a) (eq:squash (o == Some v)) :
  Lemma ((match o with | None -> None | Some t -> Some (f t)) == Some (f v)) =
  match o with | None -> false_elim () | Some _ -> ()

let dispatch_tail (#l #s:Type0) (client server:N.sid) (blank:l) (raw:boundary l)
  (stop:unit -> s) (other:boundary l -> s)
  (read:Writer.progress -> V.reader -> I.boundary l -> option s)
  (write:V.result -> Writer.writer -> I.boundary l -> option s) :
  Lemma (requires (let cut = Mon.boundary (Mask.redact client server blank raw.cut) in client =!= server /\
    not (Writer.Live? raw.server_state) /\ (match cut with | I.DriveAt _ id _ _ _ -> id == server | _ -> False)))
    (ensures dispatch client server blank raw stop other read write ==
      other {raw with cut=Mon.boundary (Mask.redact client server blank raw.cut)}) =
  let I.DriveAt _ _ _ _ _ = Mon.boundary (Mask.redact client server blank raw.cut) in
  match raw.server_state with | Writer.Produced _ _ _ | Writer.AwaitClient _ | Writer.Closed -> ()
