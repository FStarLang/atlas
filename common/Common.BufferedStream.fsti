module Common.BufferedStream

#lang-pulse

open Pulse.Lib.Pervasives

module Seq = FStar.Seq
module SZ  = FStar.SizeT
module TCP = Common.TCP
module BT  = Common.BufferedTCP
module L = FStar.List.Tot
module GR = Pulse.Lib.GhostReference

let rec received_after (initial:TCP.bytes) (chunks:list TCP.bytes)
  : Tot TCP.bytes (decreases chunks) =
  match chunks with
  | [] -> initial
  | chunk::rest -> received_after (Seq.append initial chunk) rest

let rec reads_authorized
  (needs_more:TCP.bytes -> prop) (pending:TCP.bytes) (chunks:list TCP.bytes)
  : Tot prop (decreases chunks) =
  match chunks with
  | [] -> True
  | chunk::rest ->
    needs_more pending /\
    reads_authorized needs_more (Seq.append pending chunk) rest

type classification (output:Type0) (error:Type0) =
  | NeedMore : classification output error
  | Progress : consumed:SZ.t -> classification output error
  | Yield    : consumed:SZ.t -> out:output -> classification output error
  | Reject   : err:error -> classification output error

type process_outcome (output error result:Type0) =
  | Processed :
      result ->
      classification output error ->
      process_outcome output error result
  | ProcessBufferFull :
      result ->
      process_outcome output error result

type drive_outcome (output error result:Type0) =
  | DriveProgress :
      result ->
      SZ.t ->
      SZ.t ->
      drive_outcome output error result
  | DriveYield :
      result ->
      SZ.t ->
      output ->
      SZ.t ->
      drive_outcome output error result
  | DriveReject :
      result ->
      error ->
      FStar.SizeT.t ->
      drive_outcome output error result
  | DriveBufferFull :
      result ->
      FStar.SizeT.t ->
      drive_outcome output error result
  | DriveExhausted :
      drive_outcome output error result

let consumed_of (#output #error:Type0) (d:classification output error) : SZ.t =
  match d with
  | NeedMore -> 0sz
  | Progress k -> k
  | Yield k _ -> k
  | Reject _ -> 0sz

let drive_fuel_left
  (#output #error #result:Type0)
  (outcome:drive_outcome output error result)
  : FStar.SizeT.t =
  match outcome with
  | DriveProgress _ _ fuel_left
  | DriveYield _ _ _ fuel_left
  | DriveReject _ _ fuel_left
  | DriveBufferFull _ fuel_left ->
    fuel_left
  | DriveExhausted ->
    0sz

let process_transition
  (#output #error:Type0)
  (d:classification output error)
  (committed committed':TCP.bytes)
  (b b':BT.phys_buffer)
  : prop =
  match d with
  | NeedMore ->
    Seq.equal committed' committed /\ b' == b
  | Reject _ ->
    True
  | Progress k ->
    0 < SZ.v k /\ SZ.v k <= Seq.length (BT.pending b) /\
    Seq.equal committed' (BT.committed_after committed b (SZ.v k)) /\
    b' == BT.compact b (SZ.v k)
  | Yield k _ ->
    0 < SZ.v k /\ SZ.v k <= Seq.length (BT.pending b) /\
    Seq.equal committed' (BT.committed_after committed b (SZ.v k)) /\
    b' == BT.compact b (SZ.v k)

let read_delivers
  (received received':TCP.bytes)
  (b b':BT.phys_buffer)
  : prop =
  BT.buffer_wf b' /\
  BT.capacity b' == BT.capacity b /\
  (exists (chunk:TCP.bytes).
     BT.chunk_fits b chunk /\
     Seq.equal (BT.pending b') (Seq.append (BT.pending b) chunk) /\
     Seq.equal received' (Seq.append received chunk))

let process_input_matches
  (#output #error #result:Type0)
  (result_input:result -> GTot TCP.bytes)
  (pending:TCP.bytes)
  (outcome:process_outcome output error result) : prop =
  match outcome with
  | ProcessBufferFull r | Processed r _ -> Seq.equal (result_input r) pending

let drive_input_matches
  (#output #error #result:Type0)
  (result_input:result -> GTot TCP.bytes)
  (pending:TCP.bytes)
  (outcome:drive_outcome output error result) : prop =
  match outcome with
  | DriveExhausted -> True
  | DriveBufferFull r _ | DriveProgress r _ _ | DriveYield r _ _ _ | DriveReject r _ _ ->
    Seq.equal (result_input r) pending

noextract
let process_post
  (#endpoint #state #output #error #result:Type0)
  (decide:result -> GTot (classification output error))
  (needs_more:state -> TCP.bytes -> prop)
  (result_valid:endpoint -> state -> result -> state -> prop)
  (result_input:result -> GTot TCP.bytes)
  (owns:endpoint -> state -> TCP.bytes -> TCP.bytes -> BT.phys_buffer -> slprop)
  (terminal:endpoint -> state -> TCP.bytes -> slprop)
  (buffer_full:endpoint -> state -> TCP.bytes -> slprop)
  (read_auth:endpoint -> state -> TCP.bytes -> TCP.bytes -> BT.phys_buffer -> slprop)
  (e:endpoint)
  (st:state)
  (received committed:TCP.bytes)
  (b:BT.phys_buffer)
  (outcome:process_outcome output error result)
  : slprop =
  pure (process_input_matches result_input (BT.pending b) outcome) **
  (match outcome with
  | ProcessBufferFull r ->
    exists* st' committed' b'.
      buffer_full e st' received **
      pure (
        decide r == NeedMore /\
        result_valid e st r st' /\
        needs_more st (BT.pending b) /\
        process_transition
          (decide r)
          committed
          committed'
          b
          b' /\
        st' == st /\
        BT.free_space b == 0)
  | Processed r decision ->
    match decision with
    | Reject _ ->
      exists* st'.
        terminal e st' received **
        pure (
          decision == decide r /\
          result_valid e st r st')
    | NeedMore ->
      exists* st' committed' b'.
        read_auth e st' received committed' b' **
        pure (
          decision == decide r /\
          result_valid e st r st' /\
          needs_more st (BT.pending b) /\
          process_transition
            decision
            committed
            committed'
            b
            b' /\
          st' == st /\
          BT.can_read b)
    | Progress _ ->
      exists* st' committed' b'.
        owns e st' received committed' b' **
        pure (
          decision == decide r /\
          result_valid e st r st' /\
          process_transition
            decision
            committed
            committed'
            b
            b')
    | Yield _ _ ->
      exists* st' committed' b'.
        owns e st' received committed' b' **
        pure (
          decision == decide r /\
          result_valid e st r st' /\
          process_transition
            decision
            committed
            committed'
            b
            b'))

noextract
class buffered_stream_endpoint
  (endpoint:Type0)
  (state:Type0)
  (output:Type0)
  (error:Type0)
  (result:Type0)
  =
{
  bse_decide:
    result -> GTot (classification output error);

  bse_needs_more:
    state -> TCP.bytes -> prop;

  bse_result_valid:
    endpoint -> before:state -> result -> after:state -> prop;

  bse_result_input:
    result -> GTot TCP.bytes;

  bse_owns:
    endpoint -> state -> TCP.bytes -> TCP.bytes -> BT.phys_buffer -> slprop;

  bse_terminal:
    endpoint -> state -> TCP.bytes -> slprop;

  bse_buffer_full:
    endpoint -> state -> TCP.bytes -> slprop;

  bse_read_auth:
    endpoint -> state -> TCP.bytes -> TCP.bytes -> BT.phys_buffer -> slprop;

  bse_owns_wf:
    e:endpoint ->
    st:Ghost.erased state ->
    received:Ghost.erased TCP.bytes ->
    committed:Ghost.erased TCP.bytes ->
    b:Ghost.erased BT.phys_buffer ->
      stt_ghost unit emp_inames
        (bse_owns
          e
          (Ghost.reveal st)
          (Ghost.reveal received)
          (Ghost.reveal committed)
          (Ghost.reveal b))
        (fun _ ->
          bse_owns
            e
            (Ghost.reveal st)
            (Ghost.reveal received)
            (Ghost.reveal committed)
            (Ghost.reveal b) **
          pure (
            BT.buffer_wf (Ghost.reveal b) /\
            BT.received_split
              (Ghost.reveal received)
              (Ghost.reveal committed)
              (Ghost.reveal b)));

  bse_process:
    e:endpoint ->
    st:Ghost.erased state ->
    received:Ghost.erased TCP.bytes ->
    committed:Ghost.erased TCP.bytes ->
    b:Ghost.erased BT.phys_buffer ->
      stt (process_outcome output error result)
        (bse_owns
          e
          (Ghost.reveal st)
          (Ghost.reveal received)
          (Ghost.reveal committed)
          (Ghost.reveal b))
        (fun outcome ->
          process_post
            bse_decide
            bse_needs_more
            bse_result_valid
            bse_result_input
            bse_owns
            bse_terminal
            bse_buffer_full
            bse_read_auth
            e
            (Ghost.reveal st)
            (Ghost.reveal received)
            (Ghost.reveal committed)
            (Ghost.reveal b)
            outcome);

  bse_read:
    e:endpoint ->
    st:Ghost.erased state ->
    received:Ghost.erased TCP.bytes ->
    committed:Ghost.erased TCP.bytes ->
    b:Ghost.erased BT.phys_buffer ->
      stt unit
        (bse_read_auth
           e
           (Ghost.reveal st)
           (Ghost.reveal received)
           (Ghost.reveal committed)
           (Ghost.reveal b) **
         pure (
           BT.buffer_wf (Ghost.reveal b) /\
           BT.can_read (Ghost.reveal b) /\
           bse_needs_more
             (Ghost.reveal st)
             (BT.pending (Ghost.reveal b))))
        (fun _ ->
          exists* received' b'.
            bse_owns
              e
              (Ghost.reveal st)
              received'
              (Ghost.reveal committed)
              b' **
            pure (
              read_delivers
                (Ghost.reveal received)
                received'
                (Ghost.reveal b)
                b'));
}

noextract
let drive_post
  (#endpoint #state #output #error #result:Type0)
  (ep:buffered_stream_endpoint endpoint state output error result)
  (e:endpoint)
  (initial:state)
  (outcome:drive_outcome output error result)
  : slprop =
  match outcome with
  | DriveExhausted ->
    exists* st' received' committed' b'.
      ep.bse_owns e st' received' committed' b' **
      pure (st' == initial)
  | DriveBufferFull r _ ->
    exists* st' received'.
      ep.bse_buffer_full e st' received' **
      pure (ep.bse_result_valid e initial r st')
  | DriveProgress r consumed _ ->
    exists* st' received' committed' b'.
      ep.bse_owns e st' received' committed' b' **
      pure (
        ep.bse_decide r == Progress consumed /\
        ep.bse_result_valid e initial r st')
  | DriveYield r consumed output _ ->
    exists* st' received' committed' b'.
      ep.bse_owns e st' received' committed' b' **
      pure (
        ep.bse_decide r == Yield consumed output /\
        ep.bse_result_valid e initial r st')
  | DriveReject r error _ ->
    exists* st' received'.
      ep.bse_terminal e st' received' **
      pure (
        ep.bse_decide r == Reject error /\
        ep.bse_result_valid e initial r st')

noextract
let drive_post_received
  (#endpoint #state #output #error #result:Type0)
  (ep:buffered_stream_endpoint endpoint state output error result)
  (e:endpoint) (initial:state) (received:TCP.bytes)
  (outcome:drive_outcome output error result) : slprop =
  match outcome with
  | DriveExhausted ->
    exists* st' committed' b'.
      ep.bse_owns e st' received committed' b' ** pure (st' == initial)
  | DriveBufferFull r _ ->
    exists* st'. ep.bse_buffer_full e st' received **
      pure (ep.bse_result_valid e initial r st')
  | DriveProgress r consumed _ ->
    exists* st' committed' b'.
      ep.bse_owns e st' received committed' b' **
      pure (ep.bse_decide r == Progress consumed /\ ep.bse_result_valid e initial r st')
  | DriveYield r consumed output _ ->
    exists* st' committed' b'.
      ep.bse_owns e st' received committed' b' **
      pure (ep.bse_decide r == Yield consumed output /\ ep.bse_result_valid e initial r st')
  | DriveReject r error _ ->
    exists* st'. ep.bse_terminal e st' received **
      pure (ep.bse_decide r == Reject error /\ ep.bse_result_valid e initial r st')

noextract
let traced_drive_post
  (#endpoint #state #output #error #result:Type0)
  (ep:buffered_stream_endpoint endpoint state output error result)
  (e:endpoint) (initial:state) (received pending:TCP.bytes)
  (log:GR.ref (list TCP.bytes)) (history:list TCP.bytes)
  (fuel:nat) (outcome:drive_outcome output error result) : slprop =
  exists* (chunks:list TCP.bytes).
    GR.pts_to log (L.append history chunks) **
    drive_post_received ep e initial (received_after received chunks) outcome **
    pure (L.length chunks + SZ.v (drive_fuel_left outcome) == fuel /\
      (DriveExhausted? outcome \/ 0 < SZ.v (drive_fuel_left outcome)) /\
      reads_authorized (ep.bse_needs_more initial) pending chunks /\
      drive_input_matches ep.bse_result_input (received_after pending chunks) outcome)

val reads_authorized_ext
  (left right:TCP.bytes -> prop) (pending:TCP.bytes) (chunks:list TCP.bytes)
  : Lemma
      (requires forall bytes. left bytes <==> right bytes)
      (ensures reads_authorized left pending chunks <==>
        reads_authorized right pending chunks)

inline_for_extraction noextract
fn drive_until_conclusive_traced
  (#log:GR.ref (list TCP.bytes))
  (#endpoint #state #output #error #result:Type0)
  (ep:buffered_stream_endpoint endpoint state output error result)
  (e:endpoint) (st:Ghost.erased state)
  (received committed:Ghost.erased TCP.bytes) (b:Ghost.erased BT.phys_buffer)
  (fuel:SZ.t)
  requires GR.pts_to log 'history **
    ep.bse_owns e (Ghost.reveal st) (Ghost.reveal received) (Ghost.reveal committed) (Ghost.reveal b)
  returns outcome:drive_outcome output error result
  ensures traced_drive_post ep e (Ghost.reveal st) (Ghost.reveal received)
    (BT.pending (Ghost.reveal b)) log 'history (SZ.v fuel) outcome

ghost fn forget_read_journal
  (#log:GR.ref (list TCP.bytes))
  (#endpoint #state #output #error #result:Type0)
  (ep:buffered_stream_endpoint endpoint state output error result)
  (e:endpoint) (#st:state) (#initial:TCP.bytes) (#pending:TCP.bytes) (#history:list TCP.bytes)
  (fuel:nat) (outcome:drive_outcome output error result)
  requires traced_drive_post ep e st initial pending log history fuel outcome
  ensures drive_post ep e st outcome **
    (exists* chunks. GR.pts_to log (L.append history chunks)) **
    pure (SZ.v (drive_fuel_left outcome) <= fuel)

inline_for_extraction noextract
fn drive_until_conclusive
  (#endpoint #state #output #error #result:Type0)
  (ep:buffered_stream_endpoint endpoint state output error result)
  (e:endpoint)
  (st:Ghost.erased state)
  (received:Ghost.erased TCP.bytes)
  (committed:Ghost.erased TCP.bytes)
  (b:Ghost.erased BT.phys_buffer)
  (fuel:FStar.SizeT.t)
  requires
    ep.bse_owns
      e
      (Ghost.reveal st)
      (Ghost.reveal received)
      (Ghost.reveal committed)
      (Ghost.reveal b)
  returns outcome:drive_outcome output error result
  ensures
    drive_post ep e (Ghost.reveal st) outcome **
    pure (
      FStar.SizeT.v (drive_fuel_left outcome) <=
        FStar.SizeT.v fuel)
