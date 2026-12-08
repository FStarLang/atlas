module Atlas.KeySchedule.ActiveSharedFlight

#set-options "--z3rlimit_factor 4"

module N = Atlas.KeySchedule.ActiveHandshake
module Ag = Atlas.KeySchedule.ActiveAgreement
module T = Atlas.KeySchedule.ActiveAppCoreTest
module S = Atlas.KeySchedule.ActiveSharedSchedule
module Root = Atlas.KeySchedule.ActiveSharedDH
module Slot = Atlas.KeySchedule.ActiveExponentPrefix
module DH = Atlas.KeySchedule.DH
module Ex = Atlas.KeySchedule.X25519
module X = Atlas.KeySchedule.Encoding
module Sch = Atlas.KeySchedule.NoPSKExecution
module Mat = Atlas.KeySchedule.Derivations
module Plan = Atlas.KeySchedule.Plan
module Tr = Atlas.KeySchedule.Transcript
module Native = TLS13.Crypto.Spec
module Bytes = TLS13.Bytes
module Fin = TLS13.Wire.Generated.Finished
module H = TLS.Handles
module B = TLS.Components
module K = TLS.Store
module Core = TLS.Core
module E = SSProve.Stopped
module O = SSProve.Oracle
module D = SSProve.Distribution
module Q = SSProve.QueryBound

// The program only takes public shares and the two transcript checkpoints.
let program (x y:nat) (hello fin:TLS.Types.bytes) : O.code Core.request Core.response unit =
  O.Call (Core.Combine x y) (fun _ -> Plan.program (Sch.commands (Sch.make_nodes x y hello fin)))

let bounded (x y:nat) (hello fin:TLS.Types.bytes) :
  Lemma (Q.bounded (program x y hello fin) 10) =
  Sch.bounded (Sch.make_nodes x y hello fin);
  Q.call (Core.Combine x y) (fun _ -> Plan.program (Sch.commands (Sch.make_nodes x y hello fin))) 9

let installed (point:N.point) (client:Ag.local{Ag.client client})
  (server:Ag.local{Ag.server server /\ Ag.same_hellos client.messages server.messages}) (tag:Fin.finished)
  (limit:nat{Bytes.length (Ag.hellos server.messages) <= limit /\ Bytes.length (Ag.finished server.messages tag) <= limit})
  (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit pr})
  (parse:TLS.Check.transcript{Tr.agrees limit parse}) (f:Ex.functions{Ex.realizes f}) (db:B.state) :
  Lemma (requires S.valid pr db /\ Root.roots db /\
    Slot.slot f db (DH.encode server.messages.client_public) /\ Some? (db.exponents (DH.encode server.messages.server_public)) /\
    (let h = H.dh_handle (DH.encode server.messages.client_public) (DH.encode server.messages.server_public) in
      None? (S.target db h) \/ S.key db h == Some {K.value=X.encode server.shared;honest=true}))
    (ensures (let msg = server.messages in let x = DH.encode msg.client_public in let y = DH.encode msg.server_public in
      let hello = X.from_bytes (Ag.hellos msg) in let fin = X.from_bytes (Ag.finished msg tag) in
      let dhdb = Root.after db x y (X.encode server.shared) in
      let next = S.finish pr dhdb (Sch.witnesses (Sch.make_nodes x y hello fin) (Mat.no_psk pr (X.encode server.shared) hello fin)) in
      E.run (program x y hello fin) (Plan.checked_handler pr parse (DH.completion f)) db == D.Return (E.Normal ((),next)) /\
      S.valid pr next /\ T.real_rows (Ag.observation point server tag) next)) =
  let msg = server.messages in let x = DH.encode msg.client_public in let y = DH.encode msg.server_public in
  let hello = X.from_bytes (Ag.hellos msg) in let fin = X.from_bytes (Ag.finished msg tag) in let h = H.dh_handle x y in
  let dh = DH.completion f in let dhdb = Root.after db x y (X.encode server.shared) in
  Native.lemma_x25519_shared_agreement client.seed server.seed msg.client_public msg.server_public;
  assert (f.public client.seed == msg.client_public /\ f.public server.seed == msg.server_public);
  DH.roundtrip client.seed; DH.roundtrip msg.server_public;
  assert (DH.shared f (DH.encode client.seed) y == X.encode server.shared);
  eliminate exists (v:Native.x25519_private). db.exponents x == Some (DH.encode v) /\ Slot.key f v == x
    with (Root.combine pr parse f client.seed server.seed v db);
  T.shared_install point server tag limit pr parse dh dhdb;
  E.call_normal (Core.Combine x y) (fun _ -> Plan.program (Sch.commands (Sch.make_nodes x y hello fin)))
    (Plan.checked_handler pr parse dh) db dhdb h

module Prior = Atlas.KeySchedule.ActiveSharedPreplay
module Slots = Atlas.KeySchedule.ActiveSharedSlots
module Hoare = SSProve.Hoare
module Link = Atlas.KeySchedule.CoreLink
module Ext = TLS.StateExtension
let ready_schedule (#a:Type0) (pr:TLS.Crypto.primitives) (h:H.handle) (shared:TLS.Secrets.secret) (_:a) (next:B.state) =
  S.valid pr next /\ Link.roots next h {K.value=shared;honest=true}

// Commit the DH row at ServerHello. Finished and its transcript need
// not yet exist: arbitrary public Core work can run before the schedule.
let committed (#a:Type0) (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:Ex.functions{Ex.realizes f})
  (client server:Native.x25519_private) (db:B.state)
  (between:O.code Core.request Core.response a) :
  Lemma (requires (let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in
    S.valid pr db /\ Root.roots db /\ Slot.slot f db x /\ Some? (db.exponents y) /\ None? (S.target db (H.dh_handle x y))))
    (ensures (let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in
      let h = H.dh_handle x y in let shared = DH.shared f (DH.encode client) y in
      let step = Plan.checked_handler pr parse (DH.completion f) in
      D.supported (E.run (O.Call (Core.Combine x y) (fun _ -> between)) step db)
        (Hoare.outcome #a (ready_schedule pr h shared)))) =
  let x = DH.encode (f.public client) in let y = DH.encode (f.public server) in
  let h = H.dh_handle x y in let shared = DH.shared f (DH.encode client) y in
  let post = ready_schedule #a pr h shared in
  let dh = DH.completion f in let step = Plan.checked_handler pr parse dh in let first = Root.after db x y shared in
  eliminate exists (v:Native.x25519_private). db.exponents x == Some (DH.encode v) /\ Slot.key f v == x
    with (Root.combine pr parse f client server v db);
  assert (S.valid pr first /\ Root.roots first /\ S.key first h == Some {K.value=shared;honest=true});
  Hoare.invariant between step (S.valid pr) (S.checked pr parse dh) first;
  Hoare.sound between step (fun _ next -> S.valid pr next) first;
  S.suffix pr parse dh first between;
  let keep (v:a) (next:B.state) : Lemma (S.valid pr next /\ Ext.extends first next ==> post v next) =
    if Ext.extends first next then (
      Ext.lookup first next TLS.Types.ZERO_SALT H.ZeroSalt {K.value=[false];honest=false};
      Ext.lookup first next TLS.Types.ZERO_IKM (H.ZeroIKM TLS.Types.SHA256) {K.value=TLS.Secrets.zeros 256;honest=false};
      Ext.lookup first next TLS.Types.PSK (H.NoPSK TLS.Types.SHA256) {K.value=TLS.Secrets.zeros 256;honest=false};
      Ext.lookup first next (H.name_of h) h {K.value=shared;honest=true}) in
  FStar.Classical.forall_intro_2 keep;
  Hoare.join (E.run between (Plan.checked_handler pr parse (DH.completion f)) first)
    (fun _ next -> S.valid pr next) (fun _ next -> Ext.extends first next)
    (ready_schedule pr (H.dh_handle (DH.encode (f.public client)) (DH.encode (f.public server)))
      (DH.shared f (DH.encode client) (DH.encode (f.public server))));
  E.call_normal (Core.Combine (DH.encode (f.public client)) (DH.encode (f.public server))) (fun _ -> between)
    (Plan.checked_handler pr parse (DH.completion f)) db first h

type checkpoints = TLS.Types.bytes & TLS.Types.bytes
let returned (v:option checkpoints) (_:unit) : O.code Core.request Core.response (option checkpoints) = O.Ret v
unfold let later (x y:nat) (v:option checkpoints) : O.code Core.request Core.response (option checkpoints) =
  match v with | None -> O.Ret None | Some (hello,fin) ->
    O.bind (Plan.program (Sch.commands (Sch.make_nodes x y hello fin))) (returned v)
let delayed (x y:nat) (between:O.code Core.request Core.response (option checkpoints)) =
  O.bind (O.Call (Core.Combine x y) (fun _ -> between)) (later x y)

let delayed_budget (x y:nat) (between:O.code Core.request Core.response (option checkpoints)) (q:nat{Q.bounded between q}) :
  Lemma (Q.bounded (delayed x y between) (q+10)) =
  let one (v:option checkpoints) : Lemma (Q.bounded (later x y v) 9) =
    match v with | None -> () | Some (hello,fin) ->
      let r = Sch.make_nodes x y hello fin in Sch.bounded r;
      Q.bind (Plan.program (Sch.commands r)) (returned v) 9 0 in
  FStar.Classical.forall_intro one;
  Q.call (Core.Combine x y) (fun _ -> between) q;
  Q.bind (O.Call (Core.Combine x y) (fun _ -> between)) (later x y) (q+1) 9

unfold let matches_rows (point:N.point) (server:Ag.local) (tag:Fin.finished) (v:option checkpoints) (next:B.state) =
  v == Some (X.from_bytes (Ag.hellos server.messages),X.from_bytes (Ag.finished server.messages tag)) ==>
    T.real_rows (Ag.observation point server tag) next

private let return_wp (v:option checkpoints) (step:E.handler Core.request Core.response B.state)
  (post:option checkpoints -> B.state -> prop) (s:B.state) :
  Lemma (Hoare.wp (returned v ()) step post s == post v s) =
  assert (Hoare.wp (returned v ()) step post s == post v s) by (FStar.Tactics.trefl ())

private let finish_return (v:option checkpoints) (prog:O.code Core.request Core.response unit)
  (step:E.handler Core.request Core.response B.state) (post:option checkpoints -> B.state -> prop) (s:B.state) :
  Lemma (requires D.supported (E.run prog step s) (Hoare.outcome #unit (fun _ next -> post v next)))
    (ensures Hoare.wp (O.bind prog (returned v)) step post s) =
  Atlas.KeySchedule.StoppedSupport.complete prog step (fun _ next -> post v next) s;
  let one (_:unit) (next:B.state{post v next}) : Lemma (Hoare.wp (returned v ()) step post next) = return_wp v step post next in
  Hoare.bind_rule prog (returned v) step (fun _ next -> post v next) post one s

private let singleton (#a:Type0) (d:D.dist (E.result (a & B.state))) (v:a) (s:B.state)
  (post:a -> B.state -> prop) : Lemma (requires d == D.Return (E.Normal (v,s)) /\ post v s)
    (ensures D.supported d (Hoare.outcome post)) = ()

private let compose (x y:nat) (between:O.code Core.request Core.response (option checkpoints))
  (step:E.handler Core.request Core.response B.state) (db:B.state) (middle post:option checkpoints -> B.state -> prop) :
  Lemma (requires D.supported (E.run (O.Call (Core.Combine x y) (fun _ -> between)) step db) (Hoare.outcome middle) /\
      (forall v s. middle v s ==> Hoare.wp (later x y v) step post s))
    (ensures D.supported (E.run (delayed x y between) step db) (Hoare.outcome post)) =
  let pre = O.Call (Core.Combine x y) (fun _ -> between) in
  Atlas.KeySchedule.StoppedSupport.complete pre step middle db;
  Hoare.consequence pre step middle (fun v s -> Hoare.wp (later x y v) step post s) db;
  Hoare.bind pre (later x y) step post db;
  Hoare.sound (delayed x y between) step post db

let delayed_install (point:N.point) (client:Ag.local{Ag.client client})
  (server:Ag.local{Ag.server server /\ Ag.same_hellos client.messages server.messages}) (tag:Fin.finished)
  (limit:nat{Bytes.length (Ag.hellos server.messages) <= limit /\ Bytes.length (Ag.finished server.messages tag) <= limit})
  (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit pr})
  (parse:TLS.Check.transcript{Tr.agrees limit parse}) (f:Ex.functions{Ex.realizes f}) (db:B.state)
  (between:O.code Core.request Core.response (option checkpoints)) :
  Lemma (requires (let x = DH.encode server.messages.client_public in let y = DH.encode server.messages.server_public in
    S.valid pr db /\ Root.roots db /\ Slot.slot f db x /\ Some? (db.exponents y) /\ None? (S.target db (H.dh_handle x y))))
    (ensures D.supported (E.run (delayed (DH.encode server.messages.client_public) (DH.encode server.messages.server_public) between)
      (Plan.checked_handler pr parse (DH.completion f)) db) (Hoare.outcome (matches_rows point server tag))) =
  let msg = server.messages in let x = DH.encode msg.client_public in let y = DH.encode msg.server_public in
  let h = H.dh_handle x y in let dh = DH.completion f in let step = Plan.checked_handler pr parse dh in
  let hello = X.from_bytes (Ag.hellos msg) in let fin = X.from_bytes (Ag.finished msg tag) in
  let shared = X.encode server.shared in let r = Sch.make_nodes x y hello fin in
  let post = matches_rows point server tag in
  Native.lemma_x25519_shared_agreement client.seed server.seed msg.client_public msg.server_public;
  DH.roundtrip client.seed; DH.roundtrip msg.server_public;
  assert (f.public client.seed == msg.client_public /\ f.public server.seed == msg.server_public /\ DH.shared f (DH.encode client.seed) y == shared);
  committed pr parse f client.seed server.seed db between;
  let one (v:option checkpoints) (s:B.state) : Lemma (ready_schedule pr h shared v s ==>
    Hoare.wp (later x y v) step post s) =
    if ready_schedule pr h shared v s then match v with
    | None -> return_wp None step post s
    | Some (a,b) ->
      let prog = Plan.program (Sch.commands (Sch.make_nodes x y a b)) in
      if a = hello && b = fin then (
        T.shared_install point server tag limit pr parse dh s;
        let next = S.finish pr s (Sch.witnesses r (Mat.no_psk pr shared hello fin)) in
        assert (E.run prog step s == D.Return (E.Normal ((),next)));
        assert (post v next);
        singleton #unit (E.run prog step s) () next (fun _ next -> post v next);
        finish_return v prog step post s)
      else (
        D.supported_all (E.run prog step s) (Hoare.outcome #unit (fun _ next -> post v next));
        finish_return v prog step post s) in
  FStar.Classical.forall_intro_2 one;
  compose (DH.encode msg.client_public) (DH.encode msg.server_public) between
    (Plan.checked_handler pr parse (DH.completion f)) db
    (ready_schedule pr (H.dh_handle (DH.encode (f.public client.seed)) (DH.encode (f.public server.seed)))
      (DH.shared f (DH.encode client.seed) (DH.encode (f.public server.seed))))
    (matches_rows point server tag)

// Quantify the matched native observations after the public Generate reply.
// No choice of server seed or successful future nomination conditions its law.
let installation (limit:nat) (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit pr})
  (parse:TLS.Check.transcript{Tr.agrees limit parse}) (f:Ex.functions{Ex.realizes f})
  (before:B.state{Slot.populated f before /\ S.valid pr before /\ Root.roots before})
  (y:nat) (db:B.state)
    (point:N.point) (client:Ag.local{Ag.client client})
    (server:Ag.local{Ag.server server /\ Ag.same_hellos client.messages server.messages})
    (tag:Fin.finished) = let msg = server.messages in let x = DH.encode msg.client_public in
    y == DH.encode msg.server_public /\ Some? (before.exponents x) /\
    Bytes.length (Ag.hellos msg) <= limit /\ Bytes.length (Ag.finished msg tag) <= limit ==>
    (let hello = X.from_bytes (Ag.hellos msg) in let fin = X.from_bytes (Ag.finished msg tag) in
     let code = program x y hello fin in
     exists next. E.run code (Plan.checked_handler pr parse (DH.completion f)) db == D.Return (E.Normal ((),next)) /\
       S.valid pr next /\ T.real_rows (Ag.observation point server tag) next)

let at_generation limit pr parse f before y db =
  forall (point:N.point) (client:Ag.local{Ag.client client})
    (server:Ag.local{Ag.server server /\ Ag.same_hellos client.messages server.messages})
    (tag:Fin.finished). installation limit pr parse f before y db point client server tag

let generated (limit:nat) (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit pr})
  (parse:TLS.Check.transcript{Tr.agrees limit parse}) (f:Ex.functions{Ex.realizes f})
  (before:B.state{Slot.populated f before /\ S.valid pr before /\ Root.roots before}) :
  Lemma (D.supported (Prior.generated pr parse f before)
    (Hoare.outcome (fun y db -> Prior.event (E.Normal (y,db)) \/ at_generation limit pr parse f before y db))) =
  let d = Plan.checked_handler pr parse (DH.completion f) (Core.Generate DH.group_id) before in
  Slots.generate pr parse f before;
  S.checked pr parse (DH.completion f) (Core.Generate DH.group_id) before;
  let one (y:nat) (db:B.state) : Lemma
    (Slot.slot f db y /\ Slots.preserves f before db /\ db.stores == before.stores /\ S.valid pr db ==>
     Prior.event (E.Normal (y,db)) \/ at_generation limit pr parse f before y db) =
    if Slot.slot f db y /\ Slots.preserves f before db /\ db.stores == before.stores /\ S.valid pr db /\
      not (Prior.event (E.Normal (y,db))) then (
      let witness (point:N.point) (client:Ag.local{Ag.client client})
        (server:Ag.local{Ag.server server /\ Ag.same_hellos client.messages server.messages}) (tag:Fin.finished) :
        Lemma (installation limit pr parse f before y db point client server tag) =
        let msg = server.messages in let x = DH.encode msg.client_public in
        if y = DH.encode msg.server_public && Some? (before.exponents x) &&
          Bytes.length (Ag.hellos msg) <= limit && Bytes.length (Ag.finished msg tag) <= limit then (
          Prior.fresh (E.Normal (y,db)) x; DH.roundtrip msg.client_public;
          installed point client server tag limit pr parse f db) in
      FStar.Classical.forall_intro_4 witness) in
  FStar.Classical.forall_intro_2 one;
  Hoare.join d (fun y db -> Slot.slot f db y /\ Slots.preserves f before db /\ db.stores == before.stores)
    (fun _ db -> S.valid pr db)
    (fun y db -> Prior.event (E.Normal (y,db)) \/ at_generation limit pr parse f before y db)

// The intervening checked program sees the actual first public share; it
// can create sessions and combine arbitrary shares, including the target.
let share_pair (x y:nat) : O.code Core.request Core.response (nat & nat) = O.Ret (x,y)
unfold let second (x:nat) (_:unit) : O.code Core.request Core.response (nat & nat) =
  O.Call (Core.Generate DH.group_id) (share_pair x)
let first (between:nat -> O.code Core.request Core.response unit) (x:nat) =
  O.bind (between x) (second x)
let pair (between:nat -> O.code Core.request Core.response unit) =
  O.Call (Core.Generate DH.group_id) (first between)

let pair_bound (between:nat -> O.code Core.request Core.response unit) (q:nat{forall x. Q.bounded (between x) q}) :
  Lemma (Q.bounded (pair between) (q+2)) =
  let one x : Lemma (Q.bounded (first between x) (q+1)) =
    Q.call #Core.request #(nat & nat) #Core.response (Core.Generate DH.group_id) (share_pair x) 0;
    Q.bind (between x) (second x) q 1 in
  FStar.Classical.forall_intro one; Q.call (Core.Generate DH.group_id) (first between) (q+1)

let state_ok pr f s = S.valid pr s /\ Root.roots s /\ Slot.populated f s
let state_after pr f x s = state_ok pr f s /\ Some? (s.B.exponents x)
unfold let handler pr parse f = Plan.checked_handler pr parse (DH.completion f)
unfold let generate = Core.Generate DH.group_id
let issued (limit:nat) (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit pr})
  (parse:TLS.Check.transcript{Tr.agrees limit parse}) (f:Ex.functions{Ex.realizes f}) (xy:nat & nat) (db:B.state) =
  let x,y = xy in Prior.event (E.Normal (y,db)) \/
    (exists (before:B.state{state_ok pr f before}). Some? (before.exponents x) /\ at_generation limit pr parse f before y db)

let pair_issued (limit:nat) (pr:TLS.Crypto.primitives{Atlas.KeySchedule.Primitives.agrees limit pr})
  (parse:TLS.Check.transcript{Tr.agrees limit parse}) (f:Ex.functions{Ex.realizes f})
  (between:nat -> O.code Core.request Core.response unit) (start:B.state{state_ok pr f start}) :
  Lemma (D.supported (E.run (pair between) (Plan.checked_handler pr parse (DH.completion f)) start)
    (Hoare.outcome (issued limit pr parse f))) =
  let last (x:nat) (v:unit) (st:B.state) :
    Lemma (state_after pr f x st ==> Hoare.wp (second x v) (handler pr parse f) (issued limit pr parse f) st) =
    if state_after pr f x st then (
    generated limit pr parse f st;
    let one (y:nat) (db:B.state{Prior.event (E.Normal (y,db)) \/ at_generation limit pr parse f st y db}) :
      Lemma (Hoare.wp (share_pair x y) (handler pr parse f) (issued limit pr parse f) db) =
      if not (Prior.event (E.Normal (y,db))) then
        introduce exists (before:B.state{state_ok pr f before}). Some? (before.exponents x) /\
          at_generation limit pr parse f before y db with st and () in
    assert (Prior.generated pr parse f st == handler pr parse f generate st) by (FStar.Tactics.trefl ());
    Hoare.call_rule generate (share_pair x) (handler pr parse f) (fun y db -> Prior.event (E.Normal (y,db)) \/
      at_generation limit pr parse f st y db) (issued limit pr parse f) one st) in
  let mid (x:nat) (st:B.state{state_after pr f x st}) :
    Lemma (Hoare.wp (first between x) (handler pr parse f) (issued limit pr parse f) st) =
    let keep (req:Core.request) (db:B.state{state_after pr f x db}) :
      Lemma (D.supported (handler pr parse f req db) (Hoare.outcome #(Core.response req) (fun _ next -> state_after pr f x next))) =
      S.checked pr parse (DH.completion f) req db; Slots.checked pr parse f db req db;
      let code = O.invoke #Core.request #Core.response req in
      S.suffix pr parse (DH.completion f) db code; E.run_invoke req (handler pr parse f) db;
      let both = fun (_:Core.response req) next -> S.valid pr next /\ Slots.preserves f db next in
      Hoare.join (handler pr parse f req db) (fun _ next -> S.valid pr next) (fun _ next -> Slots.preserves f db next) both;
      let one (_:Core.response req) (next:B.state) : Lemma
        (S.valid pr next /\ Slots.preserves f db next /\ TLS.StateExtension.extends db next ==> state_after pr f x next) =
        if TLS.StateExtension.extends db next then (
          TLS.StateExtension.lookup db next TLS.Types.ZERO_SALT H.ZeroSalt {K.value=[false];honest=false};
          TLS.StateExtension.lookup db next TLS.Types.ZERO_IKM (H.ZeroIKM TLS.Types.SHA256) {K.value=TLS.Secrets.zeros 256;honest=false};
          TLS.StateExtension.lookup db next TLS.Types.PSK (H.NoPSK TLS.Types.SHA256) {K.value=TLS.Secrets.zeros 256;honest=false}) in
      FStar.Classical.forall_intro_2 one; Hoare.join (handler pr parse f req db) both
        (fun _ next -> TLS.StateExtension.extends db next) (fun _ next -> state_after pr f x next) in
    Hoare.invariant (between x) (handler pr parse f) (state_after pr f x) keep st;
    FStar.Classical.forall_intro_2 (last x);
    Hoare.consequence (between x) (handler pr parse f) (fun _ next -> state_after pr f x next)
      (fun v next -> Hoare.wp (second x v) (handler pr parse f) (issued limit pr parse f) next) st;
    Hoare.bind (between x) (second x) (handler pr parse f) (issued limit pr parse f) st in
  Slots.generate pr parse f start; S.checked pr parse (DH.completion f) generate start;
  Hoare.join (handler pr parse f generate start) (fun y db -> Slot.slot f db y /\ Slots.preserves f start db /\ db.stores == start.stores)
    (fun _ db -> S.valid pr db) (state_after pr f);
  Hoare.call_rule generate (first between) (handler pr parse f) (state_after pr f) (issued limit pr parse f) mid start;
  Hoare.sound (pair between) (handler pr parse f) (issued limit pr parse f) start

open FStar.Real
let collision (z:E.result ((nat & nat) & B.state)) =
  match z with | E.Win -> false | E.Normal ((_,y),s) -> Prior.event (E.Normal (y,s))
let charge (f:Ex.functions) (z:E.result (unit & B.state)) = Prior.cost f z
let middle_cost pr parse f between (z:E.result (nat & B.state)) =
  match z with | E.Win -> 0.0R | E.Normal (x,s) ->
    D.expect (E.run (between x) (handler pr parse f) s) (charge f)

private let call_run (#a:Type0) (req:Core.request) (k:Core.response req -> O.code Core.request Core.response a)
  (step:E.handler Core.request Core.response B.state) (s:B.state) :
  Lemma (E.run (O.Call req k) step s == E.bind (step req s) (fun v -> E.run (k (fst v)) step (snd v))) =
  assert (E.run (O.Call req k) step s == E.bind (step req s) (fun v -> E.run (k (fst v)) step (snd v)))
    by (FStar.Tactics.trefl ())

let second_score (pr:TLS.Crypto.primitives) (parse:TLS.Check.transcript) (f:Ex.functions) (x:nat) (s:B.state) :
  Lemma (D.probability (E.run (second x ()) (handler pr parse f) s) collision ==
    D.probability (Prior.generated pr parse f s) Prior.event) =
  let k (vs:nat & B.state) = E.run (share_pair x (fst vs)) (handler pr parse f) (snd vs) in
  let d = Prior.generated pr parse f s in
  call_run generate (share_pair x) (handler pr parse f) s;
  E.expect_bind d k (D.indicator collision);
  D.expect_ext d (fun z -> match z with | E.Win -> D.indicator collision E.Win
    | E.Normal v -> D.expect (k v) (D.indicator collision)) (D.indicator Prior.event)

private let first_cost pr parse f (between:nat -> O.code Core.request Core.response unit) x s :
  Lemma (D.probability (E.run (first between x) (handler pr parse f) s) collision <=.
    D.expect (E.run (between x) (handler pr parse f) s) (charge f)) =
  let d = E.run (between x) (handler pr parse f) s in
  let k (v:unit & B.state) = E.run (second x (fst v)) (handler pr parse f) (snd v) in
  let row z = match z with | E.Win -> D.indicator collision E.Win | E.Normal v -> D.probability (k v) collision in
  let one (z:E.result (unit & B.state)) : Lemma (row z <=. charge f z) =
    match z with | E.Win -> () | E.Normal ((),db) -> second_score pr parse f x db; Prior.exposure pr parse f db in
  FStar.Classical.forall_intro one; D.supported_all d (fun z -> row z <=. charge f z); D.expect_mono d row (charge f);
  E.run_bind (between x) (second x) (handler pr parse f) s (D.indicator collision);
  E.expect_bind d k (D.indicator collision)

let pair_cost pr parse f (between:nat -> O.code Core.request Core.response unit) s :
  Lemma (D.probability (E.run (pair between) (handler pr parse f) s) collision <=.
    D.expect (Prior.generated pr parse f s) (middle_cost pr parse f between)) =
  let d = Prior.generated pr parse f s in
  let k (v:nat & B.state) = E.run (first between (fst v)) (handler pr parse f) (snd v) in
  let row z = match z with | E.Win -> D.indicator collision E.Win | E.Normal v -> D.probability (k v) collision in
  let one (z:E.result (nat & B.state)) : Lemma (row z <=. middle_cost pr parse f between z) =
    match z with | E.Win -> () | E.Normal (x,db) -> first_cost pr parse f between x db in
  FStar.Classical.forall_intro one; D.supported_all d (fun z -> row z <=. middle_cost pr parse f between z);
  D.expect_mono d row (middle_cost pr parse f between);
  call_run generate (first between) (handler pr parse f) s;
  E.expect_bind d k (D.indicator collision)
