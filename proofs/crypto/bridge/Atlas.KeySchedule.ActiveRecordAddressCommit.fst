module Atlas.KeySchedule.ActiveRecordAddressCommit

module A = Atlas.KeySchedule.ActiveRecordInstallation
module Dir = Atlas.KeySchedule.ActiveRecordDirections
module F = Atlas.KeySchedule.ActiveRecordParallel
module X = Atlas.KeySchedule.ActiveRecordDuplex
module S = Atlas.KeySchedule.ActiveRecordCommit
module J = Atlas.KeySchedule.ActiveRecordSendLog
module P = Atlas.KeySchedule.ActiveRecordOpening
module I = Atlas.KeySchedule.ActiveRecordIntegrityGame
module O = Atlas.KeySchedule.ActiveRecordIntegrityOracle
module K = Atlas.KeySchedule.ActiveRecordIntegrityCommit
module C = TLS13.Crypto.Spec
module CS = TLS13.Spec.StateMachine

let send (#a:eqtype) (#n:nat) (addr:a) (dir:bool) (i:A.index n)
  (table:A.table a n{table.lookup addr == Some i}) (live:Dir.enabled a{live addr dir /\ Dir.tracks live table})
  (st:CS.connection_state) (op:S.attempt{S.allowed st op /\ not (S.Refused? op)})
  (key:C.aead_key (S.writer st).alg{(S.writer st).key == Some key})
  (iv:C.aead_nonce{(S.writer st).static_iv == Some iv})
  (machine:F.service (F.port n){machine (A.port n i dir) == X.endpoint (S.writer st).alg (key,iv) false})
  (logs:F.logs (F.port n)) :
  Lemma (let e = J.record st op key iv in let req = K.request e in let ch = A.port n i dir in
    let response,added = machine ch (I.Seal req.nonce req.aad req.msg) (logs ch) in
    let after = F.update logs ch added in let w = S.writer st in
    (I.used (C.tls13_record_nonce iv w.seq) (logs ch) <==> None? response) /\
    (if I.used req.nonce (logs ch) then after ch == logs ch
     else response == Some e.packet.ciphertext /\ after ch == e::logs ch) /\
    (forall other j side. table.lookup other == Some j /\ (other <> addr \/ side <> dir) ==>
      after (A.port n j side) == logs (A.port n j side))) =
  let e = J.record st op key iv in let req = K.request e in let ch = A.port n i dir in
  let seal = O.concrete (S.writer st).alg key in
  assert (O.entry req (seal req) == e);
  let _,added = machine ch (I.Seal req.nonce req.aad req.msg) (logs ch) in
  let after = F.update logs ch added in
  introduce forall other j side. table.lookup other == Some j /\ (other <> addr \/ side <> dir) ==>
    after (A.port n j side) == logs (A.port n j side) with
    (A.distinct n i j dir side;
     if i = j then eliminate forall left right (slot:A.index n).
       table.lookup left == Some slot /\ table.lookup right == Some slot ==> left == right with addr other i)

module Wire = Atlas.KeySchedule.ActiveRecordWireRead
module Read = Atlas.KeySchedule.ActiveReadSchedule
module B = TLS13.Bytes
module DW = TLS13.Impl.Parser.DecoderWF

let rec at_address (#a:eqtype) (addr:a) (p:X.script bool) : Tot (Dir.script a) (decreases p) =
  match p with | X.Done v -> Dir.Done v
  | X.Ask side q k -> Dir.Record addr side q (fun r -> at_address addr (k r))

private let rec same_logs (#a:eqtype) (#n:nat) (m:F.service (F.port n)) (pub:F.handles (F.port n))
  (p:Dir.script a) (live:Dir.enabled a) (t:A.table a n{Dir.tracks live t})
  (l r:F.logs (F.port n)) (steps:nat{t.next+steps <= n+1}) budget :
  Lemma (requires forall ch. l ch == r ch)
    (ensures Dir.run m pub p live t l steps budget == Dir.run m pub p live t r steps budget) (decreases steps) =
  if steps > 0 then match p with | Dir.Done _ -> ()
  | Dir.Install addr dir k ->
    let i,u = Dir.next t addr in let marked = Dir.mark live addr dir in
    introduce forall other side. marked other side ==> Some? (u.lookup other) with
      (if other <> addr then eliminate forall key side. live key side ==> Some? (t.lookup key) with other side);
    same_logs m pub (k (pub (A.port n i dir))) marked u l r (steps-1) budget
  | Dir.Record addr dir q k -> if not (live addr dir) then same_logs m pub (k None) live t l r (steps-1) budget
    else if budget > 0 then (
      let Some i = t.lookup addr in let ch = A.port n i dir in
      let reply,next = m ch q (l ch) in
      same_logs m pub (k reply) live t (F.update l ch next) (F.update r ch next) (steps-1) (budget-1))

let receive (#a:eqtype) (#n:nat) (addr:a) (dir:bool) (i:A.index n)
  (table:A.table a n{table.lookup addr == Some i}) (live:Dir.enabled a{live addr dir /\ Dir.tracks live table})
  (#o #h #buf:B.bytes) (#cap #fuel:nat) (r:Read.reception o h buf cap fuel{Read.consistent r})
  (rd:TLS13.Record.Spec.direction_state) (key:C.aead_key rd.alg{rd.key == Some key})
  (iv:C.aead_nonce{rd.static_iv == Some iv}) (k:option Wire.decoded -> X.script bool)
  (machine:F.service (F.port n){machine (A.port n i dir) == X.endpoint rd.alg (key,iv) false})
  (public:F.handles (F.port n)) (logs:F.logs (F.port n){Wire.shaped (logs (A.port n i dir))})
  (steps:pos{table.next+steps <= n+1}) (budget:pos) :
  Lemma (let script = at_address addr (Wire.buffered r dir iv rd.seq k) in
    let input = B.append buf (B.take r.used o) in
    let result = if r.left = 0 then None else Some (DW.buffered_message rd input,DW.buffered_plaintext rd input) in
    let next = at_address addr (k result) in
    if r.left > 0 && Wire.Protected? (Wire.read_plan iv rd.seq input) then
      Dir.run machine public script live table logs steps budget ==
      Dir.run machine public next live table logs (steps-1) (budget-1)
    else script == next) =
  let ch = A.port n i dir in let p = Wire.buffered r dir iv rd.seq k in
  Wire.buffered_exact r dir rd key iv k (logs ch);
  if r.left > 0 then (
    let input = B.append buf (B.take r.used o) in
    match Wire.read_plan iv rd.seq input with | Wire.Clear _ _ _ | Wire.Reject -> ()
    | Wire.Protected _ pkt ->
      let X.Ask side q more = p in let reply,added = machine ch q (logs ch) in
      assert (added == logs ch);
      let unchanged = F.update logs ch added in
      introduce forall (port:F.port n). unchanged port == logs port with ();
      same_logs machine public (at_address addr (more reply)) live table unchanged logs (steps-1) (budget-1))
