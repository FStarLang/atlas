module Atlas.KeySchedule.ActiveFinishedInstall

open FStar.Real
module A = Atlas.KeySchedule.ActiveAppInstall
module Loss = Atlas.KeySchedule.ActiveInstallLoss
module T = Atlas.KeySchedule.ActiveTrafficFinished
module P = Atlas.KeySchedule.ActiveTrafficPRF
module F = Atlas.KeySchedule.ActiveFinished
module Online = Atlas.KeySchedule.ActiveFinishedOnline
module H = TLS.Handles
module Store = TLS.OutputFunctionality
module K = TLS.Store
module Log = TLS.Log
module S = TLS.Secrets
module X = Atlas.KeySchedule.Encoding
module D = SSProve.Distribution
module E = SSProve.Stopped
module W = SSProve.Word
module U = Atlas.KeySchedule.Entropy
module Q = SSProve.QueryBound
module C = TLS13.Crypto.Spec
module L = FStar.List.Tot

type handle = h:A.output0{H.name_of h == TLS.Types.SHT}

let address (x y:nat) (hello:TLS.Types.bytes) : handle =
  let r = Atlas.KeySchedule.NoPSKExecution.make_nodes x y hello [] in
  Atlas.KeySchedule.Plan.address r.server_handshake

module Agr = Atlas.KeySchedule.ActiveAgreement
module Pair = Atlas.KeySchedule.ActiveSelectedPair
module DH = Atlas.KeySchedule.DH
let local_address (l:Agr.local) = address (DH.encode l.messages.client_public) (DH.encode l.messages.server_public)
  (X.from_bytes (Agr.hellos l.messages))

let matched (c s:Agr.local) : Lemma (requires Pair.selected c s)
  (ensures local_address c == local_address s /\ Agr.sht c == Agr.sht s /\ Agr.mac_key c == Agr.mac_key s) =
  Agr.key_agreement c s

type score = F.word -> real
let read_score (f:score) (v:E.result ((K.tagged & bool) & Store.state)) =
  match v with
  | E.Normal ((k,true),_) -> if k.algorithm = Some TLS.Types.SHA256 && L.length k.value = 256 then f (X.decode k.value) else 0.0R
  | _ -> 0.0R

let read (h:handle) (f:score) (st:Store.state) = D.expect (Store.step (Store.Read h) st) (read_score f)
let generate (h:handle) (f:score) (st:Store.state) =
  D.expect (Store.step (Store.Fresh h) st) (Loss.observe (read h f))

let repeated (h:handle) (value:W.word 256) (st:Store.state{A.stored h value st}) (f:score)
  : Lemma (generate h f st == f (X.decode value)) =
  let tag = {K.algorithm=Some TLS.Types.SHA256;value=S.zeros 256} in
  K.repeat_set true Log.F Log.NoMap (Some 0) h true tag (st TLS.Types.SHT) h;
  let next = Store.put st TLS.Types.SHT (st TLS.Types.SHT) in
  assert (A.stored h value next);
  A.read h value next

private let decoding (obs:S.secret -> real) (f:score) : Lemma
  (requires forall (k:W.word 256). obs k == f (X.decode k))
  (ensures D.expect (S.uniform 256) obs == D.expect (U.sample 32) f) =
  let bits (w:W.word 256) = f (X.decode w) in
  calc (==) {
    D.expect (S.uniform 256) obs;
    == { assert (S.uniform 256 == D.map #(W.word 256) #S.secret (fun (k:W.word 256) -> k) (W.uniform 256))
           by (FStar.Tactics.trefl ()) }
    D.expect (D.map #(W.word 256) #S.secret (fun (k:W.word 256) -> k) (W.uniform 256)) obs;
    == { D.expect_map_as #(W.word 256) #S.secret (W.uniform 256) (fun k -> k) obs bits }
    D.expect (W.uniform 256) bits;
    == { D.expect_map_as #(W.word 256) #(TLS13.Bytes.bytes_of_len 32) (W.uniform 256) (fun (k:W.word 256) -> X.decode k) f bits }
    D.expect (D.map #(W.word 256) #(TLS13.Bytes.bytes_of_len 32) (fun (k:W.word 256) -> X.decode k) (W.uniform 256)) f;
    == { assert (U.sample 32 == D.map #(W.word 256) #(TLS13.Bytes.bytes_of_len 32)
          (fun (k:W.word 256) -> X.decode k) (W.uniform 256)) by (FStar.Tactics.trefl ()) }
    D.expect (U.sample 32) f;
  }

let install (h:handle) (f:score{forall k. 0.0R <=. f k /\ f k <=. 1.0R})
  (st:Store.state{Log.query h (st TLS.Types.SHT).log == None}) : Lemma
  (generate h f st <=. D.expect (U.sample 32) f /\
    D.expect (U.sample 32) f <=. generate h f st +. Loss.cost h st) =
  let test = read h f in
  let range (s:Store.state) : Lemma (0.0R <=. test s /\ test s <=. 1.0R) =
    let law (v:E.result ((K.tagged & bool) & Store.state)) : Lemma
      (0.0R <=. read_score f v /\ read_score f v <=. 1.0R) =
      match v with | E.Normal ((_,_),_) | E.Win -> () in
    FStar.Classical.forall_intro law;
    D.expect_bounds (Store.step (Store.Read h) s) (read_score f) in
  FStar.Classical.forall_intro range;
  Loss.fresh h st test;
  let bits (w:W.word 256) = f (X.decode w) in
  let one (k:W.word 256) : Lemma (Loss.installed h st test k == bits k) =
    A.installed h st k; A.read h k (A.install h st k) in
  FStar.Classical.forall_intro one;
  decoding (Loss.installed h st test) f

let success (#a:C.aead_alg) (x:T.expand a) (mac:F.mac) (ctx:T.context a) (s:F.word) =
  Online.bit (T.trial mac ctx (x s T.RecordKey) (x s T.RecordIV) (x s T.Finished))

let security (a:C.aead_alg) (h:handle) (st:Store.state{Log.query h (st TLS.Types.SHT).log == None})
  (x:T.expand a{forall s l. x s l == T.native a s l})
  (prf:P.hash{P.realizes prf}) (mac:F.mac{F.realizes mac}) (q:nat)
  (ctx:T.context a{forall k iv. Q.bounded (ctx k iv) q}) (eps_label eps_mac:real)
  : Lemma (requires P.prf prf 3 eps_label /\ F.prf mac (q+1) eps_mac)
    (ensures generate h (success x mac ctx) st <=.
      eps_label +. of_int q *. (eps_mac +. F.point)) =
  let trial (s:F.word) = T.trial mac ctx (x s T.RecordKey) (x s T.RecordIV) (x s T.Finished) in
  let f = success x mac ctx in
  let range s : Lemma (0.0R <=. f s /\ f s <=. 1.0R) =
    D.expect_bounds (trial s) (D.indicator (fun (b:bool) -> b)) in
  FStar.Classical.forall_intro range;
  install h f st;
  P.security a x prf mac q ctx eps_label eps_mac;
  D.expect_ext (U.sample 32) f
    (fun s -> Online.bit (T.trial mac ctx (x s T.RecordKey) (x s T.RecordIV) (x s T.Finished)));
  assert (generate h f st <=. eps_label +. of_int q *. (eps_mac +. F.point))
