module Atlas.KeySchedule.ActivePairSimulatorIssuance

open TLS.Types
module T = Atlas.KeySchedule.ActivePairSimulatorExpand
module Core = TLS.Core
module Check = TLS.Check
module Sim = TLS.OutputSimulator
module F = TLS.OutputFunctionality
module H = TLS.Handles
module M = TLS.Mapping
module B = TLS.Components
module K = TLS.Store
module O = SSProve.Oracle
module E = SSProve.Stopped
module X = SSProve.Context
module C = TLS.Crypto

#set-options "--z3rlimit 10"

noeq type addresses (n:T.traffic_output) (a:hash_algorithm) (args:bytes) (parent canon:H.handle) = {
  label:(v:bytes{Core.label n false == Some v});
  src:(h:H.output_handle{h == H.Expand n label parent args /\ H.algorithm h == Some a});
  dst:(h:H.handle{h == H.Expand n label canon args /\ H.algorithm h == Some a})
}

type code (b:Type0) = O.code Core.request Core.response b
type output (b:Type0) = O.code F.request F.response b
type handler = q:Core.request -> Sim.state -> output (E.result (Core.response q & Sim.state))
let turn (#b:Type0) (n:T.traffic_output) (p:H.handle) (args:bytes) (k:code b) : code b =
  O.Call (Core.Expand n p false args) (fun _ -> k)
let issue (#b:Type0) (req:F.request) (k:output b) : output b = O.Call req (fun _ -> k)
let fresh (#b:Type0) (h:H.output_handle) (k:output b) : output b = issue (F.Fresh h) k

private let dispatch (#b:Type0) (impl:handler) (k:code b) (z:E.result (H.handle & Sim.state)) :
  output (E.result (b & Sim.state)) =
  match z with | E.Win -> O.Ret E.Win | E.Normal (_,s) -> X.reduce k impl s

let one (#b:Type0) (impl:handler) (k:code b) (n:T.traffic_output) (parent:H.handle) (args:bytes)
  (src:H.output_handle) (dst:H.handle{H.name_of dst == H.name_of src}) (m:M.table) (s:B.state)
  (last:option B.state) (req:F.request) :
  Lemma (requires impl (Core.Expand n parent false args) (m,s) == T.external_issue src dst m last req)
    (ensures X.reduce (turn n parent args k) impl (m,s) ==
      (match last with | None -> O.Fail | Some st -> issue req (X.reduce k impl (M.put m src dst,st)))) =
  assert (X.reduce (turn n parent args k) impl (m,s) ==
    O.bind (impl (Core.Expand n parent false args) (m,s)) (dispatch impl k)) by (FStar.Tactics.trefl ());
  match last with | None -> () | Some st ->
    assert (O.bind (T.external_issue src dst m (Some st) req) (dispatch impl k) ==
      issue req (X.reduce k impl (M.put m src dst,st))) by (FStar.Tactics.trefl ())

let traffic_pair (#b:Type0) (pr:C.primitives) (dh:Core.dh) (parse:Check.transcript) (l limit:nat)
  (cn:T.traffic_output) (sn:T.traffic_output{T.traffic_parent sn == T.traffic_parent cn})
  (a:hash_algorithm) (args:bytes) (p canon:H.handle{H.name_of canon == T.traffic_parent cn})
  (c:addresses cn a args p canon) (h:addresses sn a args p canon)
  (m:M.table) (s:B.state) (key:TLS.Secrets.secret) (honest:bool) (k:code b) :
  Lemma (requires H.name_of p == T.traffic_parent cn /\ m p == Some canon /\
      (s.stores (T.traffic_parent cn)).keys canon == Some {K.value=key;honest=honest} /\
      H.level c.src <= l /\ H.level h.src <= l /\ H.level c.dst <= limit /\ H.level h.dst <= limit /\
      Check.check parse cn p false args == O.Ret () /\ Check.check parse sn p false args == O.Ret ())
    (ensures (let impl = F.implementation (Sim.simulate pr dh l limit parse) in
      X.reduce (turn cn p args (turn sn p args k)) impl (m,s) ==
      (match T.evaluated pr limit a args c.label key s with | None -> O.Fail | Some sc ->
        issue (T.write_request pr a args c.label key c.src honest)
          (match T.evaluated pr limit a args h.label key sc with | None -> O.Fail | Some sh ->
          issue (T.write_request pr a args h.label key h.src honest)
            (X.reduce k impl (M.put (M.put m c.src c.dst) h.src h.dst,sh)))))) =
  let impl = F.implementation (Sim.simulate pr dh l limit parse) in
  T.checked_origin pr dh parse l limit cn a args c.label p canon c.src c.dst m s key honest;
  one impl (turn sn p args k) cn p args c.src c.dst m s (T.evaluated pr limit a args c.label key s)
    (T.write_request pr a args c.label key c.src honest);
  match T.evaluated pr limit a args c.label key s with | None -> () | Some sc ->
    T.evaluated_frame pr limit a args c.label key s sc;
    M.lookup_frame m c.src c.dst p;
    let mc = M.put m c.src c.dst in
    T.checked_origin pr dh parse l limit sn a args h.label p canon h.src h.dst mc sc key honest;
    one impl k sn p args h.src h.dst mc sc (T.evaluated pr limit a args h.label key sc)
      (T.write_request pr a args h.label key h.src honest)

let pair #b pr dh parse l limit = traffic_pair #b pr dh parse l limit CHT SHT

module Plan = Atlas.KeySchedule.Plan
module N = Atlas.KeySchedule.NoPSKExecution
module Const = Atlas.KeySchedule.Constants
module Enc = Atlas.KeySchedule.Encoding
module Prefix = Atlas.KeySchedule.ActivePairSimulatorPrefix

let address (n:T.traffic_output) (args:bytes)
  (p canon:H.handle{H.name_of canon == T.traffic_parent n /\ H.algorithm canon == Some SHA256})
  : Pure (addresses n SHA256 args p canon)
    (requires H.name_of p == T.traffic_parent n /\ H.algorithm p == Some SHA256)
    (ensures fun v -> v.label == Enc.from_bytes (Const.label n) /\
      H.level v.src == H.level p /\ H.level v.dst == H.level canon) =
  Const.labels n;
  let label = Enc.from_bytes (Const.label n) in
  (match n with | CHT | SHT | CAT | SAT -> ());
  {label;src=H.Expand n label p args;dst=H.Expand n label canon args}

private let front (parse:Check.transcript) (x y:nat) (args finished:bytes) (r:N.nodes{N.layout x y args finished r}) :
  Lemma (requires N.compatible parse x y args args)
    (ensures (let p = Plan.address r.handshake in Check.check parse CHT p false args == O.Ret () /\
      Check.check parse SHT p false args == O.Ret ())) =
  let root = Check.no_psk_root SHA256 in
  assert (Plan.address r.early == root);
  assert (Check.early_secret (Plan.address r.early) == Some root);
  assert (Check.early_secret (Plan.address r.early_salt) == Some root);
  assert (Check.early_secret (Plan.address r.handshake) == Some root);
  assert (Check.dh_handle (Plan.address r.handshake) == Some (H.dh_handle x y))

let plan (#b:Type0) (pr:C.primitives) (dh:Core.dh) (parse:Check.transcript) (limit:nat)
  (x y:nat) (args finished:bytes) (r:N.nodes{N.layout x y args finished r})
  (canon:H.handle{H.name_of canon == HS /\ H.algorithm canon == Some SHA256 /\ H.level canon <= limit})
  (m:M.table) (s:B.state) (key:TLS.Secrets.secret) (k:unit -> code b) :
  Lemma (requires N.compatible parse x y args args /\ m (Plan.address r.handshake) == Some canon /\
      (s.stores HS).keys canon == Some {K.value=key;honest=true})
    (ensures (let p = Plan.address r.handshake in let c = address CHT args p canon in let h = address SHT args p canon in
      let impl = F.implementation (Sim.simulate pr dh 0 limit parse) in
      X.reduce (O.bind (Plan.program (Prefix.last r)) k) impl (m,s) ==
      (match T.evaluated pr limit SHA256 args c.label key s with | None -> O.Fail | Some sc ->
        fresh (Plan.address r.client_handshake)
          (match T.evaluated pr limit SHA256 args h.label key sc with | None -> O.Fail | Some sh ->
            fresh (Plan.address r.server_handshake) (X.reduce (k ()) impl (M.put (M.put m c.src c.dst) h.src h.dst,sh)))))) =
  let p = Plan.address r.handshake in
  let c = address CHT args p canon in let h = address SHT args p canon in
  front parse x y args finished r;
  pair pr dh parse 0 limit SHA256 args p canon c h m s key true (k ());
  assert (c.src == Plan.address r.client_handshake /\ h.src == Plan.address r.server_handshake);
  let ops:list Plan.legal_operation = [Plan.ExpandNode CHT p args;Plan.ExpandNode SHT p args] in
  assert (Prefix.last r == ops);
  assert (O.bind (Plan.program ([Plan.ExpandNode CHT p args;Plan.ExpandNode SHT p args] <: list Plan.legal_operation)) k ==
    turn CHT p args (turn SHT p args (k ()))) by (FStar.Tactics.trefl ())

let application_origin (#b:Type0) (pr:C.primitives) (dh:Core.dh) (parse:Check.transcript) (limit:nat)
  (x y:nat) (hello fin:bytes) (r:N.nodes{N.layout x y hello fin r})
  (canon:H.handle{H.name_of canon == AS /\ H.algorithm canon == Some SHA256 /\ H.level canon <= limit})
  (m:M.table) (s:B.state) (key:TLS.Secrets.secret) (honest:bool) (k:unit -> code b) :
  Lemma (requires N.compatible parse x y hello fin /\ m (Plan.address r.master) == Some canon /\
      (s.stores AS).keys canon == Some {K.value=key;honest=honest})
    (ensures (let p = Plan.address r.master in let c = address CAT fin p canon in let h = address SAT fin p canon in
      let impl = F.implementation (Sim.simulate pr dh 0 limit parse) in
      X.reduce (O.bind (Plan.program [r.client_application;r.server_application]) k) impl (m,s) ==
      (match T.evaluated pr limit SHA256 fin c.label key s with | None -> O.Fail | Some sc ->
        issue (T.write_request pr SHA256 fin c.label key c.src honest)
          (match T.evaluated pr limit SHA256 fin h.label key sc with | None -> O.Fail | Some sh ->
            issue (T.write_request pr SHA256 fin h.label key h.src honest)
              (X.reduce (k ()) impl (M.put (M.put m c.src c.dst) h.src h.dst,sh)))))) =
  let p = Plan.address r.master in let c = address CAT fin p canon in let h = address SAT fin p canon in
  N.authorized parse x y hello fin r;
  assert (FStar.List.Tot.mem r.client_application (N.commands r) /\ FStar.List.Tot.mem r.server_application (N.commands r))
    by (FStar.Tactics.norm [delta_only [`%N.commands; `%FStar.List.Tot.Base.mem]; iota; zeta]; FStar.Tactics.smt ());
  traffic_pair pr dh parse 0 limit CAT SAT SHA256 fin p canon c h m s key honest (k ());
  assert (c.src == Plan.address r.client_application /\ h.src == Plan.address r.server_application);
  assert (O.bind (Plan.program ([Plan.ExpandNode CAT p fin;Plan.ExpandNode SAT p fin] <: list Plan.legal_operation)) k ==
    turn CAT p fin (turn SAT p fin (k ()))) by (FStar.Tactics.trefl ())

let application (#b:Type0) (pr:C.primitives) (dh:Core.dh) (parse:Check.transcript) (limit:nat)
  (x y:nat) (hello fin:bytes) (r:N.nodes{N.layout x y hello fin r})
  (canon:H.handle{H.name_of canon == AS /\ H.algorithm canon == Some SHA256 /\ H.level canon <= limit})
  (m:M.table) (s:B.state) (key:TLS.Secrets.secret) (k:unit -> code b) :
  Lemma (requires N.compatible parse x y hello fin /\ m (Plan.address r.master) == Some canon /\
      (s.stores AS).keys canon == Some {K.value=key;honest=true})
    (ensures (let p = Plan.address r.master in let c = address CAT fin p canon in let h = address SAT fin p canon in
      let impl = F.implementation (Sim.simulate pr dh 0 limit parse) in
      X.reduce (O.bind (Plan.program [r.client_application;r.server_application]) k) impl (m,s) ==
      (match T.evaluated pr limit SHA256 fin c.label key s with | None -> O.Fail | Some sc ->
        fresh (Plan.address r.client_application)
          (match T.evaluated pr limit SHA256 fin h.label key sc with | None -> O.Fail | Some sh ->
            fresh (Plan.address r.server_application) (X.reduce (k ()) impl (M.put (M.put m c.src c.dst) h.src h.dst,sh)))))) =
  application_origin pr dh parse limit x y hello fin r canon m s key true k
