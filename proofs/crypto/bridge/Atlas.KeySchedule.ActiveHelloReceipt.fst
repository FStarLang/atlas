module Atlas.KeySchedule.ActiveHelloReceipt

module A = Atlas.KeySchedule.ActiveReportHandle
module I = Atlas.KeySchedule.ActiveFinishedInstall
module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module FC = Atlas.KeySchedule.ActiveFinishedCut
module Obs = Atlas.KeySchedule.ActiveCutObservation
module Rep = Atlas.KeySchedule.ActiveFirstReport
module Auth = Atlas.KeySchedule.ActiveAuthBranches
module Flight = Atlas.KeySchedule.ActiveFlightHistory
module Session = Atlas.KeySchedule.ActiveSessionFlight
module CS = TLS13.Spec.StateMachine
module H = TLS13.Impl.Server.HandshakeTrace
module BH = TLS13.Impl.Server.Driver.BufferedHandshake
module Cr = TLS13.Crypto.Spec
module B = TLS13.Bytes
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

type receipt = { handle:I.handle; side:N.role; sid:N.sid }

// One candidate at most per sampled quantum, determined before the next
// scheduler choice. In particular, this does not inspect future reports.
let emitted (tick:FC.tick) : GTot (option receipt) =
  match tick with
  | Cut.Quiet _ -> None
  | Cut.Ran sid cell _ _ _ q ->
    match A.address cell.local.CS.cs_model.model_handshake,A.address q.local'.CS.cs_model.model_handshake with
    | None,Some h -> Some {handle=h;side=cell.side;sid}
    | _ -> None

let rec contains (ts:list FC.tick) (v:receipt) : GTot prop =
  match ts with | [] -> False | t::rest -> emitted t == Some v \/ contains rest v

private let rec aligned (sid:N.sid) (src:Auth.source) (ts:list FC.tick) (ss:list H.step)
  (e:H.step) (h:I.handle)
  : Lemma (requires Session.aligned sid src.cred src.signer ts ss /\ L.memP e ss /\
      A.address e.before.cs_model.model_handshake == None /\ A.address e.after.cs_model.model_handshake == Some h)
    (ensures contains ts {handle=h;side=N.Server;sid}) (decreases ts) =
  match ts with
  | [] -> false_elim ()
  | Cut.Quiet _::prior -> aligned sid src prior ss e h
  | Cut.Ran i cell inp cap w q::prior ->
    if i <> sid then aligned sid src prior ss e h else
    if FStar.IndefiniteDescription.strong_excluded_middle (Session.aligned sid src.cred src.signer prior ss)
    then aligned sid src prior ss e h else
    match ss with | [] -> false_elim () | a::rest ->
      if L.memP e rest then aligned sid src prior rest e h

let before_flight (id sk:B.bytes) (e:H.step{H.valid id sk e}) (d:B.bytes_of_len 128) (out:BH.flight_output)
  : Lemma (requires e.action == H.Flight BH.ServerFlightOk d out)
    (ensures A.address e.before.cs_model.model_handshake == None) =
  assert (BH.server_hello_produced e.before e.after d BH.ServerFlightOk);
  reveal_opaque (`%BH.server_hello_produced) BH.server_hello_produced;
  TLS13.ConnectionState.ServerHelloSelectionLink.lemma_consistent_server_hello_none_pre_send e.before

let prior (r:Cut.cut CS.connection_state) (msg:B.bytes) (tag:Cr.digest32)
  : Lemma (requires Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg tag))
    (ensures Some? (A.report_address r) /\
      (exists sid. contains r.prior {handle=Some?.v (A.report_address r);side=N.Server;sid})) =
  A.prior_flight r msg tag;
  let p = Some?.v r.intended in let h = Some?.v (A.report_address r) in
  eliminate exists sid (src:Auth.source) ss start sh a pre step post earlier material output ds.
    src.cred.verification_point == p /\ Session.aligned sid src.cred src.signer r.prior (L.rev ss) /\
    Flight.witness src.cred src.signer ss start sh a pre step post earlier material output ds /\
    A.address earlier.H.after.cs_model.model_handshake == Some h
  with (
    assert (H.valid src.cred.identity src.cred.scalar earlier);
    assert (earlier.action == H.Flight BH.ServerFlightOk material output);
    before_flight src.cred.identity src.cred.scalar earlier material output;
    LP.append_memP pre (step::post) earlier;
    LP.rev_memP ss earlier;
    aligned sid src r.prior (L.rev ss) earlier h;
    introduce exists i. contains r.prior {handle=h;side=N.Server;sid=i} with sid and ())

type entry = { origin:receipt; index:nat }
type book = I.handle -> GTot (option entry)
let empty : book = fun _ -> None

let advance (n:nat) (b:book) (v:option receipt) (h:I.handle) : GTot (option entry) =
  match b h,v with
  | None,Some r -> if r.handle = h then Some {origin=r;index=n} else None
  | old,_ -> old

let rec replay (ts:list FC.tick) (h:I.handle) : GTot (option entry) =
  match ts with | [] -> empty h
  | t::prior -> advance (L.length prior) (replay prior) (emitted t) h

#push-options "--z3rlimit 60"
let rec indexed (ts:list FC.tick) (h:I.handle)
  : Lemma (match replay ts h with
    | Some e -> e.index < L.length ts /\ e.origin.handle == h /\
      emitted (L.index ts (L.length ts - 1 - e.index)) == Some e.origin
    | None -> forall v. v.handle == h ==> ~(contains ts v)) (decreases ts) =
  match ts with | [] -> () | t::prior ->
    indexed prior h;
    match replay prior h,emitted t with | Some _,_ | None,Some _ | None,None -> ()
#pop-options

let first_origin (r:Cut.cut CS.connection_state) (msg:B.bytes) (tag:Cr.digest32)
  : Lemma (requires Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg tag))
    (ensures Some? (A.report_address r) /\ Some? (replay r.prior (Some?.v (A.report_address r)))) =
  prior r msg tag;
  let h = Some?.v (A.report_address r) in
  indexed r.prior h;
  eliminate exists sid. contains r.prior {handle=h;side=N.Server;sid} with (
    let v:receipt = {handle=h;side=N.Server;sid} in
    match replay r.prior h with | Some _ -> () | None ->
      eliminate forall u. u.handle == h ==> ~(contains r.prior u) with v)

let rec handles (ts:list FC.tick) : GTot (hs:list I.handle{L.length hs <= L.length ts}) =
  match ts with | [] -> [] | t::prior ->
    match emitted t with | None -> handles prior | Some v -> v.handle::handles prior

let rec seen (ts:list FC.tick) (h:I.handle) : Lemma (Some? (replay ts h) <==> L.memP h (handles ts))
  (decreases ts) =
  match ts with | [] -> () | t::prior ->
    seen prior h;
    match replay prior h,emitted t with | Some _,_ | None,None | None,Some _ -> ()

// If the first observer was a client, every server occurrence of the
// same handle (in particular the matched flight) found it in its own past.
let rec persists (later prior:list FC.tick) (h:I.handle)
  : Lemma (requires Some? (replay prior h))
    (ensures replay (L.append later prior) h == replay prior h) (decreases later) =
  match later with | [] -> () | _::rest -> persists rest prior h

let preexisting (later prior:list FC.tick) (t:FC.tick) (r:receipt{r.side == N.Server /\ emitted t == Some r})
  : Lemma (let o = replay (L.append later (t::prior)) r.handle in
    Some? o /\ ((Some?.v o).origin.side == N.Client ==> L.memP r.handle (handles prior))) =
  seen prior r.handle;
  (match replay prior r.handle with | Some _ | None -> assert (Some? (replay (t::prior) r.handle)));
  persists later (t::prior) r.handle

let rec locate (ts:list FC.tick) (v:receipt{contains ts v})
  : Ghost (list FC.tick & FC.tick & list FC.tick) (requires True)
    (ensures fun (later,t,prior) -> ts == L.append later (t::prior) /\ emitted t == Some v)
    (decreases ts) =
  match ts with | [] -> false_elim () | t::prior ->
    if emitted t = Some v then [],t,prior else
    let later,u,older = locate prior v in t::later,u,older

let client_first (r:Cut.cut CS.connection_state) (msg:B.bytes) (tag:Cr.digest32)
  : Lemma (requires Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg tag))
    (ensures (let h = A.report_address r in Some? h /\
      (let h = Some?.v h in let e = replay r.prior h in Some? e /\
       ((Some?.v e).origin.side == N.Client ==> exists later t prior sid.
         r.prior == L.append later (t::prior) /\ emitted t == Some {handle=h;side=N.Server;sid} /\
         L.memP h (handles prior))))) =
  first_origin r msg tag; prior r msg tag;
  let h = Some?.v (A.report_address r) in
  eliminate exists sid. contains r.prior {handle=h;side=N.Server;sid} with (
    let v = {handle=h;side=N.Server;sid} in
    let later,t,older = locate r.prior v in
    preexisting later older t v;
    if (Some?.v (replay r.prior h)).origin.side = N.Client then
      introduce exists l u p i. r.prior == L.append l (u::p) /\ emitted u == Some {handle=h;side=N.Server;sid=i} /\
        L.memP h (handles p) with later t older sid and ())

let repeated (t:FC.tick) (past:list FC.tick) : GTot bool =
  match emitted t with
  | Some v -> v.side = N.Server && L.mem v.handle (handles past)
  | None -> false

let rec alarm (ts:list FC.tick) : GTot bool =
  match ts with | [] -> false | t::past -> repeated t past || alarm past

private let rec subsequent (later past:list FC.tick) (t:FC.tick{repeated t past})
  : Lemma (alarm (L.append later (t::past))) (decreases later) =
  match later with | [] -> () | _::rest -> subsequent rest past t

let report_alarm (r:Cut.cut CS.connection_state) (msg:B.bytes) (tag:Cr.digest32)
  : Lemma (requires Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg tag))
    (ensures (let h = A.report_address r in Some? h /\
      (let e = replay r.prior (Some?.v h) in Some? e /\
       ((Some?.v e).origin.side == N.Client ==> alarm r.prior)))) =
  client_first r msg tag;
  let h = Some?.v (A.report_address r) in
  if (Some?.v (replay r.prior h)).origin.side = N.Client then
    eliminate exists l t p i. r.prior == L.append l (t::p) /\
      emitted t == Some {handle=h;side=N.Server;sid=i} /\ L.memP h (handles p)
    with (subsequent l p t)

private let rec keep_alarm (future:list FC.tick) (past:list FC.tick{alarm past})
  : Lemma (alarm (L.append future past)) (decreases future) =
  match future with | [] -> () | _::rest -> keep_alarm rest past

let terminal (ts:list FC.tick) (i:N.sid) (r:Cut.cut CS.connection_state)
  (msg:B.bytes) (tag:Cr.digest32)
  : Lemma (requires Cut.first i ts == Some r /\ Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg tag))
    (ensures (let h = A.report_address r in Some? h /\
      (let e = replay r.prior (Some?.v h) in Some? e /\
       ((Some?.v e).origin.side == N.Client ==> alarm ts)))) =
  report_alarm r msg tag;
  if alarm r.prior then (
    Cut.original i ts r;
    eliminate exists future t. ts == L.append future (t::r.prior) /\
      Cut.first i r.prior == None /\ Cut.here i t r.prior == Some r
    with (keep_alarm future (t::r.prior)))

let matches (sid:N.sid) (op:H.step) (t:FC.tick) =
  match t with | Cut.Quiet _ -> False | Cut.Ran i c _ _ _ q ->
    i == sid /\ c.side == N.Server /\ c.local == op.before /\ q.local' == op.after

let issue_at (sid:N.sid) (op:H.step) (t:FC.tick) (h:I.handle)
  : Lemma (requires matches sid op t /\ A.address op.before.cs_model.model_handshake == None /\
    A.address op.after.cs_model.model_handshake == Some h)
    (ensures emitted t == Some {handle=h;side=N.Server;sid}) =
  match t with | Cut.Quiet _ -> false_elim () | Cut.Ran _ _ _ _ _ _ -> ()

let rec position (sid:N.sid) (src:Auth.source) (ts:list FC.tick) (ss:list H.step)
  (op:H.step) : Ghost (list FC.tick & FC.tick & list FC.tick)
    (requires Session.aligned sid src.cred src.signer ts ss /\ L.memP op ss)
    (ensures fun (later,t,past) -> ts == L.append later (t::past) /\ matches sid op t)
    (decreases ts) =
  match ts with | [] -> false_elim () | t::past ->
    match t with
    | Cut.Ran i _ _ _ _ _ ->
      if i <> sid then let later,h,old = position sid src past ss op in t::later,h,old else
      if FStar.IndefiniteDescription.strong_excluded_middle (Session.aligned sid src.cred src.signer past ss)
      then let later,h,old = position sid src past ss op in t::later,h,old else
      let node::tail = ss in
      if L.memP op tail then let later,h,old = position sid src past tail op in t::later,h,old
      else [],t,past
    | Cut.Quiet _ -> let later,h,old = position sid src past ss op in t::later,h,old

let clean_first (later past:list FC.tick) (t:FC.tick) (sid:N.sid) (h:I.handle)
  : Lemma (requires not (alarm (L.append later (t::past))) /\ emitted t == Some {handle=h;side=N.Server;sid})
    (ensures replay past h == None /\ replay (L.append later (t::past)) h ==
      Some {origin={handle=h;side=N.Server;sid}; index=L.length past}) =
  if alarm (t::past) then keep_alarm later (t::past);
  seen past h;
  persists later (t::past) h

let matched_first (r:Cut.cut CS.connection_state) (msg:B.bytes) (tag:Cr.digest32)
  : Lemma (requires Obs.recorded r.after r.keys r.observed /\ Rep.justified r (Rep.Finished msg tag) /\
      not (alarm r.prior))
    (ensures (let h = A.report_address r in Some? h /\ (let h = Some?.v h in
      exists sid (src:Auth.source) ss start sh a pre step post earlier material output ds later t past.
        r.intended == Some (src.cred.verification_point <: N.point) /\ Session.aligned sid src.cred src.signer r.prior (L.rev ss) /\
        Flight.witness src.cred src.signer ss start sh a pre step post earlier material output ds /\
        r.prior == L.append later (t::past) /\ matches sid earlier t /\
        emitted t == Some {handle=h;side=N.Server;sid} /\ replay past h == None /\
        replay r.prior h == Some {origin={handle=h;side=N.Server;sid};index=L.length past}))) =
  A.prior_flight r msg tag;
  let p = Some?.v r.intended in let h = Some?.v (A.report_address r) in
  eliminate exists sid (src:Auth.source) ss start sh a pre step post earlier material output ds.
    src.cred.verification_point == p /\ Session.aligned sid src.cred src.signer r.prior (L.rev ss) /\
    Flight.witness src.cred src.signer ss start sh a pre step post earlier material output ds /\
    A.address earlier.H.after.cs_model.model_handshake == Some h
  with (
    LP.append_memP pre (step::post) earlier; LP.rev_memP ss earlier;
    let later,t,past = position sid src r.prior (L.rev ss) earlier in
    before_flight src.cred.identity src.cred.scalar earlier material output;
    issue_at sid earlier t h;
    clean_first later past t sid h;
    introduce exists i (s:Auth.source) ys start' sh' a' pre' step' post' e mat out ds' l u old.
      r.intended == Some (s.cred.verification_point <: N.point) /\ Session.aligned i s.cred s.signer r.prior (L.rev ys) /\
      Flight.witness s.cred s.signer ys start' sh' a' pre' step' post' e mat out ds' /\
      r.prior == L.append l (u::old) /\ matches i e u /\ emitted u == Some {handle=h;side=N.Server;sid=i} /\
      replay old h == None /\ replay r.prior h == Some {origin={handle=h;side=N.Server;sid=i};index=L.length old}
    with sid src ss start sh a pre step post earlier material output ds later t past and ())
