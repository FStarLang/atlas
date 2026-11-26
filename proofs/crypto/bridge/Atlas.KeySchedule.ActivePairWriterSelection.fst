module Atlas.KeySchedule.ActivePairWriterSelection

module M = Atlas.KeySchedule.ActivePairFlightMachine
module J = Atlas.KeySchedule.ActivePairFlightBoundary
module V = Atlas.KeySchedule.ActivePairWriterState
module Writer = Atlas.KeySchedule.ActivePairServerWriter
module Client = Atlas.KeySchedule.ActivePairClientReader
module Reader = Atlas.KeySchedule.ActivePairReaderState
module I = Atlas.KeySchedule.ActivePairInterleaving
module Mask = Atlas.KeySchedule.ActivePairFlightSuffix
module Mon = Atlas.KeySchedule.ActivePairMonitorErase
module N = Atlas.KeySchedule.ActiveHandshake
module C = TLS13.Crypto.Spec
module H = Atlas.KeySchedule.ActiveFinishedInstall
module T = Atlas.KeySchedule.ActiveTargetInteraction
module Map = Atlas.KeySchedule.ActivePairControllerRounds
module Rd = Atlas.KeySchedule.ActiveClientRecord
module S = Atlas.KeySchedule.ActiveSiblingRecords
module G = Atlas.KeySchedule.ActiveFragment
module Checks = Atlas.KeySchedule.ActivePairClientChecks

noeq type config (l:Type0) (alg:C.aead_alg) (h:H.handle) = {
  client:N.sid; server:N.sid; blank:l; b:N.limits; k:N.kernel l; a:N.strategy;
  width:nat -> nat; p:G.parser; checks:Checks.checks; op:nat -> S.operation alg (option Rd.opened);
  tools:V.tools alg; other:J.boundary l -> T.turn h alg (M.state l client)
}

let choose (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (x:config l alg h) =
  M.choose x.client x.server x.blank x.b x.k x.a x.width x.p x.checks x.op x.tools x.other

let read (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (x:config l alg h) (w:V.progress) (r:Reader.reader) (cut:I.boundary l) =
  match Client.enter #l #(J.boundary l) #h #alg x.client x.server x.blank x.b x.k x.a x.width x.p x.checks x.op (J.client_next w) r cut with
  | None -> None | Some turn -> Some (Map.map_turn (M.reading #l #x.client w) turn)

let write (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (x:config l alg h) (c:Reader.result) (w:V.writer) (cut:I.boundary l) =
  match Writer.enter #l #(J.boundary l) #alg #h x.client x.server x.blank x.b x.k x.a x.tools w (J.server_next c) cut with
  | None -> None | Some turn -> Some (Map.map_turn (M.writing #l #x.client) turn)

let boundary (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (x:config l alg h) (z:J.boundary l) :
  Lemma (choose x (M.Boundary z) == J.dispatch x.client x.server x.blank z (fun _ -> T.Stop) x.other
    (fun w r cut -> read x w r cut) (fun c w cut -> write x c w cut)) =
  assert (choose x (M.Boundary z) == J.dispatch x.client x.server x.blank z (fun _ -> T.Stop) x.other
    (fun w r cut -> read x w r cut) (fun c w cut -> write x c w cut)) by
    (FStar.Tactics.norm [delta_only [`%choose;`%M.choose;`%read;`%write]; iota; zeta]; FStar.Tactics.trefl ())

let cut (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (x:config l alg h) (z:J.boundary l) =
  Mon.boundary (Mask.redact x.client x.server x.blank z.cut)

let selected (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (x:config l alg h) (z:J.boundary l) (w:V.writer)
  (v:T.turn h alg (M.state l x.client))
  (sel:squash (x.client =!= x.server /\ z.server_state == V.Live w /\
    (match cut x z with | I.DriveAt _ id _ _ _ -> id == x.server | _ -> False) /\
    write x z.client_state w (cut x z) == Some v)) :
  Lemma (choose x (M.Boundary z) == v) =
  assert (choose x (M.Boundary z) == v) by (
    FStar.Tactics.norm [delta_only [`%choose;`%M.choose]; iota; zeta];
    FStar.Tactics.apply_lemma (quote (J.dispatch_writer #l #(T.turn h alg (M.state l x.client)) w)); FStar.Tactics.exact (quote sel))

let action (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (x:config l alg h) (c:Reader.result)
  (w:V.writer{V.ready w}) (u:N.world l) (cell:N.cell l) (o:nat) (cap:nat{cap <= u.output_left}) (r:nat) =
  Writer.drive #l #(J.boundary l) #alg #h x.client x.server x.blank x.b x.k x.a x.tools w u cell o cap r (J.server_next c)

let tail (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (x:config l alg h) (z:J.boundary l)
  (sel:squash (x.client =!= x.server /\ not (V.Live? z.server_state) /\
    (match cut x z with | I.DriveAt _ id _ _ _ -> id == x.server | _ -> False))) :
  Lemma (choose x (M.Boundary z) == x.other {z with cut=cut x z}) =
  assert (choose x (M.Boundary z) == x.other {z with cut=cut x z}) by (
    FStar.Tactics.norm [delta_only [`%choose;`%M.choose;`%cut]; iota; zeta];
    FStar.Tactics.apply_lemma (quote (J.dispatch_tail #l #(T.turn h alg (M.state l x.client))));
    FStar.Tactics.exact (quote sel))

let entered (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (x:config l alg h) (c:Reader.result)
  (w:V.writer{V.ready w}) (cut:I.boundary l) (u:N.world l{u.work_left > 0})
  (cell:N.cell l{u.at x.server == Some cell /\ cell.live /\ cell.side == N.Server}) (o:nat) (cap:nat{cap <= u.output_left}) (r:nat)
  (sel:squash (Mon.boundary (Mask.redact x.client x.server x.blank cut) == I.DriveAt u x.server o cap r)) :
  Lemma (Writer.enter #l #(J.boundary l) #alg #h x.client x.server x.blank x.b x.k x.a x.tools w (J.server_next c) cut ==
    Some (Map.map_turn Map.Between (action x c w u cell o cap r))) =
  assert (Writer.enter #l #(J.boundary l) #alg #h x.client x.server x.blank x.b x.k x.a x.tools w (J.server_next c) cut ==
    Some (Map.map_turn Map.Between (action x c w u cell o cap r))) by (
    FStar.Tactics.norm [delta_only [`%Writer.enter;`%action]; iota; zeta];
    FStar.Tactics.apply_lemma (`V.selected_drive); FStar.Tactics.exact (quote sel))

let write_at (#l:Type0) (#alg:C.aead_alg) (#h:H.handle) (x:config l alg h) (c:Reader.result)
  (w:V.writer{V.ready w}) (cut:I.boundary l) (u:N.world l{u.work_left > 0})
  (cell:N.cell l{u.at x.server == Some cell /\ cell.live /\ cell.side == N.Server}) (o:nat) (cap:nat{cap <= u.output_left}) (r:nat)
  (sel:squash (Mon.boundary (Mask.redact x.client x.server x.blank cut) == I.DriveAt u x.server o cap r)) :
  Lemma (write x c w cut == Some (Map.map_turn (M.writing #l #x.client) (Map.map_turn Map.Between (action x c w u cell o cap r)))) =
  assert (write x c w cut == Some (Map.map_turn (M.writing #l #x.client) (Map.map_turn Map.Between (action x c w u cell o cap r)))) by (
    FStar.Tactics.norm [delta_only [`%write]; iota; zeta];
    FStar.Tactics.apply_lemma (quote (J.mapped_some (Map.map_turn #(Map.cursor (J.boundary l)) #(M.state l x.client) #h #alg (M.writing #l #x.client))));
    FStar.Tactics.apply_lemma (quote (entered x c w cut u cell o cap r sel)))

