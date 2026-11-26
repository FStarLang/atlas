module Atlas.KeySchedule.ActiveAppIssueContinuation

open FStar.Real
module A = Atlas.KeySchedule.ActiveAppFreshPair
module P = Atlas.KeySchedule.ActiveAppHiddenPair
module S = Atlas.KeySchedule.ActiveOutputSlots
module Loss = Atlas.KeySchedule.ActiveInstallLoss
module App = Atlas.KeySchedule.ActiveAppInstall
module F = TLS.OutputFunctionality
module Log = TLS.Log
module H = TLS.Handles
module K = TLS.Store
module Sec = TLS.Secrets
module D = SSProve.Distribution
module W = SSProve.Word
module E = SSProve.Stopped
module X = Atlas.KeySchedule.Encoding
module N = Atlas.KeySchedule.ActiveHandshake
module U = Atlas.KeySchedule.Entropy

let placeholder (c:A.client) (s:A.server) (db:F.state) =
  S.put (S.put (S.contents db) c true []) s true []

let suffix (#a:Type0) (code:P.program a) (test:a -> A.test) (c:A.client) (s:A.server) (db:F.state) =
  D.expect (E.run code S.step (S.contents db)) (P.actual test c s)

private let bounded (#a:Type0) (code:P.program a) (test:a -> A.test) (c:A.client) (s:A.server) (db:F.state) :
  Lemma (0.0R <=. suffix code test c s db /\ suffix code test c s db <=. 1.0R) =
  let one (v:E.result (a & S.slots)) : Lemma (0.0R <=. P.actual test c s v /\ P.actual test c s v <=. 1.0R) =
    match v with | E.Win -> () | E.Normal (x,t) ->
    match t c,t s with | Some client,Some server ->
      if client.K.honest && server.K.honest && FStar.List.Tot.length client.K.value = 256 && FStar.List.Tot.length server.K.value = 256
      then assert (let ks = {N.client_app=X.decode client.K.value;server_app=X.decode server.K.value} in
        0.0R <=. test x ks /\ test x ks <=. 1.0R)
    | _ -> () in
  FStar.Classical.forall_intro one; D.expect_bounds (E.run code S.step (S.contents db)) (P.actual test c s)

private let material (c:A.client) (s:A.server) (db:F.state) (ck sk:W.word 256) :
  Lemma (let p = P.keys c s (X.decode ck) (X.decode sk) in
    P.related p (placeholder c s db) (S.contents (App.install s (App.install c db ck) sk))) =
  X.encode_decode ck; X.encode_decode sk;
  let once = App.install c db ck in let twice = App.install s once sk in
  App.installed c db ck; App.installed s once sk;
  let each (h:H.output_handle) : Lemma (S.contents twice h ==
      P.fill (P.keys c s (X.decode ck) (X.decode sk)) (placeholder c s db) h) =
    if h = c then () else if h = s then () else if H.name_of h = TLS.Types.CAT then ()
    else if H.name_of h = TLS.Types.SAT then () in
  FStar.Classical.forall_intro each

private let issued (#a:Type0) (c:A.client) (s:A.server) (db:F.state) (code:P.program a{forall ck sk. P.unread (P.keys c s ck sk) code})
  (test:a -> A.test) (ck sk:W.word 256) :
  Lemma (suffix code test c s (App.install s (App.install c db ck) sk) ==
    P.earlier code (placeholder c s db) c s test (X.decode ck) (X.decode sk)) =
  let cb = X.decode ck in let sb = X.decode sk in
  let base = placeholder c s db in let t = S.contents (App.install s (App.install c db ck) sk) in
  material c s db ck sk; P.fixed_related c s cb sb code base t test; P.fixed c s cb sb code base test

let challenge (#a:Type0) (c:A.client) (s:A.server)
  (db:F.state{Log.query c (db TLS.Types.CAT).log == None /\ Log.query s (db TLS.Types.SAT).log == None})
  (code:P.program a{forall ck sk. P.unread (P.keys c s ck sk) code}) (test:a -> A.test) :
  Lemma (let real = Loss.real_install c (Loss.real_install s (suffix code test c s)) db in
    let ideal = D.expect (E.run code S.step (placeholder c s db)) (P.later test) in
    real <=. ideal /\ ideal <=. real +. Loss.cost c db +. Loss.cost s db) =
  let after = suffix code test c s in let base = placeholder c s db in
  FStar.Classical.forall_intro (bounded code test c s); Loss.joint c s db after;
  let one (ck:W.word 256) :
    Lemma (Loss.installed c db (Loss.independent s after) ck == P.issued code base c s test (X.decode ck)) =
    let once = App.install c db ck in
    FStar.Classical.forall_intro (issued c s db code test ck);
    A.decoded (Loss.installed s once after) (P.earlier code base c s test (X.decode ck)) in
  FStar.Classical.forall_intro one;
  A.decoded (Loss.installed c db (Loss.independent s after)) (P.issued code base c s test);
  assert (Loss.independent c (Loss.independent s after) db ==
    D.expect (Sec.uniform 256) (Loss.installed c db (Loss.independent s after))) by (FStar.Tactics.trefl ());
  P.deferred c s code base test
