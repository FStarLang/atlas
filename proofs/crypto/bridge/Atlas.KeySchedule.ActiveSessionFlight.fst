module Atlas.KeySchedule.ActiveSessionFlight

module N = Atlas.KeySchedule.ActiveHandshake
module Cut = Atlas.KeySchedule.ActiveCut
module Chain = Atlas.KeySchedule.ActiveSessionChain
module J = Atlas.KeySchedule.ActiveServerJournal
module Flight = Atlas.KeySchedule.ActiveFlightHistory
module H = TLS13.Impl.Server.HandshakeTrace
module S = Atlas.KeySchedule.Signing
module CS = TLS13.Spec.StateMachine
module CM = TLS13.Impl.ConnectionState.Model
module Tr = Atlas.KeySchedule.Transcript
module SH = TLS13.Wire.Generated.ServerHello
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

// A server drive that took no native step: the state, attempts and
// milestones are unchanged. The implementation may stutter
// (HandshakeTrace.Output.empty); a stutter produces nothing an attacker or a
// peer can observe.
let idle_quantum (#s:Type0) (#r:N.role) (#av #cap:nat) (st:s) (q:N.quantum s r av cap) : prop =
  q.local' == st /\ q.attempts == [] /\ q.milestones == []

let idle (#s:Type0) (t:Cut.tick s) : prop =
  match t with
  | Cut.Ran _ cell _ _ _ q -> cell.side == N.Server /\ idle_quantum cell.local q
  | Cut.Quiet _ -> False

// Both lists are newest first. Consume exactly one native action for each
// drive of this session that is not idle, even if it produced no attempt,
// and no other action.
let rec aligned (sid:N.sid) (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (ts:list (Cut.tick CS.connection_state)) (ss:list H.step) : GTot prop (decreases ts) =
  match ts with
  | [] -> ss == []
  | Cut.Ran i cell inp cap w q::prior ->
    if i <> sid then aligned sid c f prior ss else
    (idle (Cut.Ran i cell inp cap w q) /\ cell.intended == Some c.verification_point /\ aligned sid c f prior ss) \/
    (match ss with | [] -> False | s::tail ->
      cell.side == N.Server /\ cell.intended == Some c.verification_point /\
      cell.local == s.before /\ q.local' == s.after /\ H.valid c.identity c.scalar s /\
      q.attempts == J.signing_attempts (J.quantum c f s) /\ aligned sid c f prior tail)
  | Cut.Quiet _::prior -> aligned sid c f prior ss

let rec tagged (sid i:N.sid) (p pt:N.point) (a:N.signing_attempt) (xs:list N.signing_attempt)
  : Lemma (L.memP (sid,p,a) (N.tag_attempts i pt xs) <==> sid == i /\ p == pt /\ L.memP a xs)
    (decreases xs) =
  match xs with | [] -> () | _::tl -> tagged sid i p pt a tl

let rec locate (sid:N.sid) (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (ts:list (Cut.tick CS.connection_state)) (ss:list H.step) (a:N.signing_attempt)
  : Lemma (requires aligned sid c f ts ss /\ L.memP (sid,c.verification_point,a) (Cut.ledger ts))
    (ensures exists (s:H.step). L.memP s ss /\ H.valid c.identity c.scalar s /\
      L.memP a (J.signing_attempts (J.quantum c f s))) (decreases ts) =
  match ts with
  | [] -> false_elim ()
  | Cut.Quiet _::prior -> locate sid c f prior ss a
  | Cut.Ran i cell input cap fuel q::prior ->
    let key = (sid,c.verification_point,a) in
    (match cell.side,cell.intended with
     | N.Server,Some p ->
       LP.append_memP (Cut.ledger prior) (N.tag_attempts i p q.attempts) key;
       tagged sid i c.verification_point p a q.attempts
     | _,_ -> ());
    if i <> sid then locate sid c f prior ss a else
    if FStar.IndefiniteDescription.strong_excluded_middle (idle (Cut.Ran i cell input cap fuel q) /\
      cell.intended == Some c.verification_point /\ aligned sid c f prior ss)
    then locate sid c f prior ss a else
    match ss with
    | [] -> false_elim ()
    | s::tl ->
      if L.memP key (Cut.ledger prior) then locate sid c f prior tl a else
      introduce exists (v:H.step). L.memP v ss /\ H.valid c.identity c.scalar v /\
        L.memP a (J.signing_attempts (J.quantum c f v)) with s and ()

private let rec in_journal (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (x y:CS.connection_state) (ss:list H.step{H.follows c.identity c.scalar x y ss})
  (s:H.step{H.valid c.identity c.scalar s}) (a:N.signing_attempt)
  : Lemma (requires L.memP s ss /\ L.memP a (J.signing_attempts (J.quantum c f s)))
    (ensures L.memP a (J.signing_attempts (J.journal c f x y ss))) (decreases ss) =
  match ss with
  | [] -> false_elim ()
  | h::tl ->
    let l = J.quantum c f h in
    let r = J.journal c f h.after y tl in
    if L.memP s tl then in_journal c f h.after y tl s a;
    J.attempts_exact a l; J.attempts_exact a r; J.attempts_exact a (L.append l r);
    let one (ds:TLS13.Crypto.RandomTrace.trace) : Lemma (
      let v = J.Attempt a.transcript a.result ds in
      L.memP v (L.append l r) <==> L.memP v l \/ L.memP v r) =
      LP.append_memP l r (J.Attempt a.transcript a.result ds) in
    FStar.Classical.forall_intro one

let signed (sid:N.sid) (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (cfg:CS.connection_config) (y:CS.connection_state)
  (ss:list H.step{H.follows c.identity c.scalar (CS.initial cfg) y ss /\ H.ordered ss})
  (ts:list (Cut.tick CS.connection_state)) (a:N.signing_attempt)
  (start:CS.handshake_start{start.start_client_hybrid_private == None}) (sh:SH.serverHello)
  : Lemma (requires aligned sid c f ts (L.rev ss) /\
      L.memP (sid,c.verification_point,a) (Cut.ledger ts) /\
      Tr.hellos a.transcript == Some (CM.client_hello_of_start start,sh))
    (ensures Tr.server_mode sh == Some (TLS.Check.WithoutPSK TLS.Types.SHA256) /\
      (exists pre step post earlier material output ds.
        Flight.witness c f ss start sh a pre step post earlier material output ds)) =
  locate sid c f ts (L.rev ss) a;
  eliminate exists (s:H.step). L.memP s (L.rev ss) /\ H.valid c.identity c.scalar s /\
    L.memP a (J.signing_attempts (J.quantum c f s))
  with (
    LP.rev_memP ss s;
    in_journal c f (CS.initial cfg) y ss s a;
    Flight.signed_flight c f cfg y ss start sh a)

unfold let ticks = list (Cut.tick CS.connection_state)

let rec latest (sid:N.sid) (initial:CS.connection_state) (ts:ticks)
  : GTot (CS.connection_state & bool) (decreases ts) =
  match ts with
  | [] -> initial,true
  | Cut.Ran i _ _ _ _ q::prior ->
    if i = sid then q.local',q.outcome = N.Running else latest sid initial prior
  | Cut.Quiet _::prior -> latest sid initial prior

// The local witness is for one sampled quantum, not a previously chosen
// whole native invocation. A terminal quantum need not complete its write.
let rec local_steps (sid:N.sid) (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (initial:CS.connection_state) (ts:ticks) : GTot prop (decreases ts) =
  match ts with
  | [] -> True
  | Cut.Quiet _::prior -> local_steps sid c f initial prior
  | Cut.Ran i cell _ _ _ q::prior ->
    local_steps sid c f initial prior /\
    (i == sid ==> latest sid initial prior == (cell.local,true) /\
      cell.side == N.Server /\ cell.intended == Some c.verification_point /\
      (idle_quantum cell.local q \/ exists (s:H.step). H.valid c.identity c.scalar s /\ s.before == cell.local /\
        s.after == q.local' /\ J.signing_attempts (J.quantum c f s) == q.attempts /\
        (q.outcome == N.Running ==> H.continuing s.action /\ H.write_complete s.action)))

let rec assemble (sid:N.sid) (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (initial:CS.connection_state) (ts:ticks{local_steps sid c f initial ts})
  : Ghost (list H.step) (requires True)
    (ensures fun ss -> let last,live = latest sid initial ts in
      aligned sid c f ts (L.rev ss) /\ H.follows c.identity c.scalar initial last ss /\
      H.ordered ss /\ (live ==> H.successful ss)) (decreases ts) =
  match ts with
  | [] -> []
  | Cut.Quiet _::prior -> assemble sid c f initial prior
  | Cut.Ran i cell _ _ _ q::prior ->
    let ss = assemble sid c f initial prior in
    if i <> sid then ss else
    if FStar.IndefiniteDescription.strong_excluded_middle (idle_quantum cell.local q) then ss else
    let s = FStar.IndefiniteDescription.indefinite_description_ghost H.step
      (fun s -> H.valid c.identity c.scalar s /\ s.before == cell.local /\
        s.after == q.local' /\ J.signing_attempts (J.quantum c f s) == q.attempts /\
        (q.outcome == N.Running ==> H.continuing s.action /\ H.write_complete s.action)) in
    H.single c.identity c.scalar s;
    H.append c.identity c.scalar initial s.before s.after ss [s];
    LP.rev_append ss [s];
    L.append ss [s]

let flight_from_ticks (sid:N.sid) (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (cfg:CS.connection_config) (ts:ticks{local_steps sid c f (CS.initial cfg) ts}) (a:N.signing_attempt)
  (start:CS.handshake_start{start.start_client_hybrid_private == None}) (sh:SH.serverHello)
  : Lemma (requires L.memP (sid,c.verification_point,a) (Cut.ledger ts) /\
      Tr.hellos a.transcript == Some (CM.client_hello_of_start start,sh))
    (ensures (let ss = assemble sid c f (CS.initial cfg) ts in
      Tr.server_mode sh == Some (TLS.Check.WithoutPSK TLS.Types.SHA256) /\
      (exists pre step post earlier material output ds.
        Flight.witness c f ss start sh a pre step post earlier material output ds))) =
  let ss = assemble sid c f (CS.initial cfg) ts in
  signed sid c f cfg (fst (latest sid (CS.initial cfg) ts)) ss ts a start sh

// Per-drive correspondence for the endpoint kernel. Only its first drive
// needs an initialization fact; continuity for later drives is scheduler-owned.
let rec projects (sid:N.sid) (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (initial:CS.connection_state) (ts:ticks) : GTot prop (decreases ts) =
  match ts with
  | [] -> True
  | Cut.Quiet _::prior -> projects sid c f initial prior
  | Cut.Ran i cell _ _ _ q::prior ->
    projects sid c f initial prior /\
    (i == sid ==> (None? (Chain.last sid prior) ==>
      cell.side == N.Server /\ cell.intended == Some c.verification_point /\ cell.local == initial) /\
      (idle_quantum cell.local q \/ exists (s:H.step). H.valid c.identity c.scalar s /\ s.before == cell.local /\
        s.after == q.local' /\ J.signing_attempts (J.quantum c f s) == q.attempts /\
        (q.outcome == N.Running ==> H.continuing s.action /\ H.write_complete s.action)))

module Start = Atlas.KeySchedule.ActiveSessionStart

// The endpoint supplies the meaning of its initializer, not a claim that
// the scheduler called it. In particular, aliases need not have equal DER.
let rec from_initializer (k:N.kernel CS.connection_state) (sid:N.sid)
  (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (initial:CS.connection_state) (ts:ticks)
  (initialize:(v:N.cell CS.connection_state -> Lemma
    (requires Start.initial k v /\ v.side == N.Server /\ v.intended == Some c.verification_point)
    (ensures v.local == initial)))
  : Lemma (requires Start.firsts k ts /\
      (forall (t:Cut.tick CS.connection_state). L.memP t ts ==>
        (match t with
         | Cut.Ran i v _ _ _ q -> i == sid ==>
           v.side == N.Server /\ v.intended == Some c.verification_point /\
           (idle_quantum v.local q \/ exists (s:H.step). H.valid c.identity c.scalar s /\ s.before == v.local /\
             s.after == q.local' /\ J.signing_attempts (J.quantum c f s) == q.attempts /\
             (q.outcome == N.Running ==> H.continuing s.action /\ H.write_complete s.action))
         | _ -> True)))
    (ensures projects sid c f initial ts) (decreases ts) =
  match ts with
  | [] -> ()
  | t::prior ->
    (match t with
     | Cut.Quiet _ -> ()
     | Cut.Ran i v _ _ _ _ -> if i = sid && None? (Chain.last sid prior) then initialize v);
    from_initializer k sid c f initial prior initialize

let rec continuous (sid:N.sid) (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (initial:CS.connection_state) (ts:ticks)
  : Lemma (requires Chain.chain ts /\ projects sid c f initial ts)
    (ensures local_steps sid c f initial ts /\
      (match Chain.last sid ts with
       | None -> latest sid initial ts == (initial,true)
       | Some (r,p,x,live) -> r == N.Server /\ p == Some c.verification_point /\ latest sid initial ts == (x,live)))
    (decreases ts) =
  match ts with
  | [] -> ()
  | Cut.Quiet _::prior -> continuous sid c f initial prior
  | Cut.Ran i cell _ _ _ q::prior ->
    continuous sid c f initial prior;
    if i = sid then match Chain.last sid prior with | None | Some (_,_,_,_) -> ()

private let projected_flight (ts:ticks)
  (sid:N.sid) (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (cfg:CS.connection_config) (a:N.signing_attempt)
  (start:CS.handshake_start{start.start_client_hybrid_private == None}) (sh:SH.serverHello)
  : Lemma (requires Chain.chain ts /\ projects sid c f (CS.initial cfg) ts /\
      L.memP (sid,c.verification_point,a) (Cut.ledger ts) /\
      Tr.hellos a.transcript == Some (CM.client_hello_of_start start,sh))
    (ensures Tr.server_mode sh == Some (TLS.Check.WithoutPSK TLS.Types.SHA256) /\
      (exists ss pre step post earlier material output ds.
        aligned sid c f ts (L.rev ss) /\
        H.follows c.identity c.scalar (CS.initial cfg) (fst (latest sid (CS.initial cfg) ts)) ss /\
        H.ordered ss /\ Flight.witness c f ss start sh a pre step post earlier material output ds)) =
  continuous sid c f (CS.initial cfg) ts;
  flight_from_ticks sid c f cfg ts a start sh;
  let ss = assemble sid c f (CS.initial cfg) ts in
  eliminate exists pre step post earlier material output ds.
    Flight.witness c f ss start sh a pre step post earlier material output ds
  with (
    introduce exists xs a0 a1 a2 a3 m o d.
      aligned sid c f ts (L.rev xs) /\
      H.follows c.identity c.scalar (CS.initial cfg) (fst (latest sid (CS.initial cfg) ts)) xs /\
      H.ordered xs /\ Flight.witness c f xs start sh a a0 a1 a2 a3 m o d
    with ss pre step post earlier material output ds and ())

let rec prefix_facts (sid:N.sid) (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (initial:CS.connection_state) (later prior:ticks)
  : Lemma (requires Chain.chain (L.append later prior) /\ projects sid c f initial (L.append later prior))
    (ensures Chain.chain prior /\ projects sid c f initial prior) (decreases later) =
  match later with
  | [] -> ()
  | h::tl -> (match h with | Cut.Quiet _ | Cut.Ran _ _ _ _ _ _ -> prefix_facts sid c f initial tl prior)

let before_first (st:Atlas.KeySchedule.ActiveChronology.state CS.connection_state)
  (client server:N.sid) (r:Cut.cut CS.connection_state)
  (c:N.credential{J.profile c}) (f:S.functions{S.realizes c.identity c.scalar f})
  (cfg:CS.connection_config) (a:N.signing_attempt)
  (start:CS.handshake_start{start.start_client_hybrid_private == None}) (sh:SH.serverHello)
  : Lemma (requires Cut.first client st.past == Some r /\ projects server c f (CS.initial cfg) st.past /\
      L.memP (server,c.verification_point,a) (Cut.ledger r.prior) /\
      Tr.hellos a.transcript == Some (CM.client_hello_of_start start,sh))
    (ensures Tr.server_mode sh == Some (TLS.Check.WithoutPSK TLS.Types.SHA256) /\
      (exists ss pre step post earlier material output ds.
        aligned server c f r.prior (L.rev ss) /\
        H.follows c.identity c.scalar (CS.initial cfg) (fst (latest server (CS.initial cfg) r.prior)) ss /\
        H.ordered ss /\ Flight.witness c f ss start sh a pre step post earlier material output ds)) =
  Cut.original client st.past r;
  eliminate exists future h. st.past == L.append future (h::r.prior) /\
    Cut.first client r.prior == None /\ Cut.here client h r.prior == Some r
  with (
    prefix_facts server c f (CS.initial cfg) future (h::r.prior);
    prefix_facts server c f (CS.initial cfg) [h] r.prior;
    assert (Chain.chain r.prior /\ projects server c f (CS.initial cfg) r.prior));
  projected_flight r.prior server c f cfg a start sh
