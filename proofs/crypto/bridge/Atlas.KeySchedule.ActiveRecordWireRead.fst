module Atlas.KeySchedule.ActiveRecordWireRead

module X = Atlas.KeySchedule.ActiveRecordDuplex
module P = Atlas.KeySchedule.ActiveRecordOpening
module C = TLS13.Crypto.Spec
module B = TLS13.Bytes
module M = TLS13.Messages
module T = TLS13.Types
module W = TLS13.Wire.Spec
module R = TLS13.Record.Spec
module DW = TLS13.Impl.Parser.DecoderWF
module CT = TLS13.Impl.Client.Types
module I = Atlas.KeySchedule.ActiveRecordIntegrityGame
module Seq = FStar.Seq
module F = Atlas.KeySchedule.Finite
module E = Atlas.KeySchedule.Encoding
module L = FStar.List.Tot

// Split public parsing from the one key-dependent operation. A truncated
// or otherwise unparseable prefix does not consume an opening query.
type plan =
  | Reject
  | Clear : nat -> T.content_type -> B.bytes -> plan
  | Protected : nat -> P.packet -> plan

let read_plan (iv:C.aead_nonce) (seq:nat) (input:B.bytes) : GTot plan =
  if not (DW.supported_header input) then Reject else
  match W.parse_record_wire input with
  | Some (outer,frag,n) ->
    if n > B.length input || B.length input < 5 then Reject
    else if outer <> T.Application_data then Clear n outer frag
    else let wire = Seq.slice input 0 n in
      (match W.parse_record wire with
       | Some (T.Application_data,ct,m) ->
         if m = B.length wire && B.length ct >= 16 then
           Protected n {P.nonce=C.tls13_record_nonce iv seq;aad=CT.record_header_aad wire;ciphertext=ct}
         else Reject
       | _ -> Reject)
  | None -> Reject

let plaintext (p:plan) (reply:X.reply) : GTot (option (nat & bool & T.content_type & M.plaintext)) =
  match p with
  | Reject -> None
  | Clear n outer frag -> Some (n,false,outer,{M.content_type=outer;fragment=frag})
  | Protected n _ -> (match reply with
    | None -> None
    | Some inner -> (match DW.inner_plaintext inner with
      | None -> None | Some pt -> Some (n,true,T.Application_data,pt)))

let response (m:X.machine) (p:plan) (log:list P.entry) : X.reply =
  match p with | Protected _ pkt -> fst (m (I.Open pkt) log) | _ -> None

let message (input:B.bytes) (p:plan) (reply:X.reply) : GTot (option (nat & M.tls_message)) =
  if B.length input < 5 then None else
  match plaintext p reply with
  | None -> None | Some (n,prot,outer,pt) ->
    (match DW.plaintext_message prot (Seq.index input 2 = 0x03uy) outer pt with
     | None -> None | Some msg -> Some (n,msg))

let fragment (input:B.bytes) (p:plan) (reply:X.reply) : GTot (option (nat & bool & M.plaintext)) =
  if B.length input < 5 then None else
  match plaintext p reply with
  | None -> None | Some (n,prot,outer,pt) ->
    if DW.plaintext_allowed prot (Seq.index input 2 = 0x03uy) outer pt then Some (n,prot,pt) else None

let exact (rd:R.direction_state) (key:C.aead_key rd.alg{rd.key == Some key})
  (iv:C.aead_nonce{rd.static_iv == Some iv}) (input:B.bytes) (log:list P.entry) :
  Lemma (let p = read_plan iv rd.seq input in let reply = response (X.endpoint rd.alg (key,iv) false) p log in
    message input p reply == DW.buffered_message rd input /\ fragment input p reply == DW.buffered_plaintext rd input) =
  if DW.supported_header input then match W.parse_record_wire input with
  | Some (outer,_,n) -> if n <= B.length input && B.length input >= 5 && outer = T.Application_data then (
    let wire = Seq.slice input 0 n in
    match W.parse_record wire with
    | Some (T.Application_data,ct,m) -> if m = B.length wire && B.length ct >= 16 then (
      let pkt:P.packet = {nonce=C.tls13_record_nonce iv rd.seq;aad=CT.record_header_aad wire;ciphertext=ct} in
      let p = read_plan iv rd.seq input in assert (p == Protected n pkt);
      assert (response (X.endpoint rd.alg (key,iv) false) p log == I.decrypt rd.alg key pkt);
      match C.aead_open rd.alg key pkt.nonce pkt.aad ct with | None | Some _ -> ())
    | _ -> ())
  | None -> ()

let shaped (log:list P.entry) = forall (e:P.entry). L.mem e log ==>
  B.length e.inner + 16 == B.length e.packet.ciphertext

let shape_step (a:C.aead_alg) (key:C.aead_key a) (iv:C.aead_nonce) (dummy:bool)
  (log:list P.entry{shaped log}) (q:X.request) :
  Lemma (shaped (snd (X.endpoint a (key,iv) dummy q log))) =
  match q with | I.Open _ -> ()
  | I.Seal n ad msg -> if not (I.used n log) then (
    let req:Atlas.KeySchedule.ActiveRecordIntegrityOracle.req = {nonce=n;aad=ad;msg} in
    let ct = Atlas.KeySchedule.ActiveRecordPrivacy.encrypt (Atlas.KeySchedule.ActiveRecordIntegrityOracle.concrete a key) dummy req in
    assert (B.length ct == B.length msg + 16);
    let head = Atlas.KeySchedule.ActiveRecordIntegrityOracle.entry req ct in
    introduce forall (e:P.entry). L.mem e (head::log) ==> B.length e.inner + 16 == B.length e.packet.ciphertext
      with (if e = head then () else ()))

let bounded (a:C.aead_alg) (key:C.aead_key a) (iv:C.aead_nonce) (dummy:bool)
  (pkt:P.packet) (log:list P.entry{shaped log}) :
  Lemma (match response (X.endpoint a (key,iv) dummy) (Protected 0 pkt) log with
    | None -> True | Some inner -> B.length inner + 16 == B.length pkt.ciphertext) =
  if dummy then (P.found pkt log; match P.lookup pkt log with | None | Some _ -> ())
  else (match C.aead_open a key pkt.nonce pkt.aad pkt.ciphertext with | None | Some _ -> ())

type decoded = option (nat & M.tls_message) & option (nat & bool & M.plaintext)
let result (input:B.bytes) (p:plan) (r:X.reply) : GTot decoded = message input p r,fragment input p r

// Construct the whole reply continuation before the query. Oversized replies
// are unreachable for both machines, by bounded and shape_step.
let compile (dir:bool) (input:B.bytes) (p:plan) (k:decoded -> X.script bool) : GTot (X.script bool) =
  match p with
  | Clear _ _ _ | Reject -> k (result input p None)
  | Protected _ pkt ->
    let no = k (result input p None) in
    let tab = F.tabulate (B.length pkt.ciphertext)
      (fun xs -> k (result input p (Some (E.to_bytes xs)))) no in
    X.Ask dir (I.Open pkt) (fun r -> match r with | None -> no | Some m -> tab (E.from_bytes m))

let resumes (a:C.aead_alg) (key:C.aead_key a) (iv:C.aead_nonce) (dummy dir:bool)
  (input:B.bytes) (p:plan) (k:decoded -> X.script bool) (log:list P.entry{shaped log}) :
  Lemma (let m = X.endpoint a (key,iv) dummy in let r = response m p log in
    match p,compile dir input p k with
    | Protected _ pkt,X.Ask side q more -> side == dir /\ q == I.Open pkt /\
      snd (m q log) == log /\ more r == k (result input p r)
    | Protected _ _,_ -> False
    | _,s -> s == k (result input p None)) =
  match p with | Reject | Clear _ _ _ -> ()
  | Protected _ pkt ->
    bounded a key iv dummy pkt log;
    match response (X.endpoint a (key,iv) dummy) p log with | None -> () | Some inner -> E.bytes_inverse inner

module Read = Atlas.KeySchedule.ActiveReadSchedule

// None is read-fuel exhaustion, not a decoder rejection (Some (None,None)).
let buffered (#o #h #b:B.bytes) (#c #f:nat) (r:Read.reception o h b c f{Read.consistent r})
  (dir:bool) (iv:C.aead_nonce) (seq:nat) (k:option decoded -> X.script bool) : GTot (X.script bool) =
  if r.left = 0 then k None else
    compile dir r.buffered (read_plan iv seq r.buffered) (fun d -> k (Some d))

let buffered_exact (#o #h #b:B.bytes) (#c #f:nat) (r:Read.reception o h b c f{Read.consistent r})
  (dir:bool) (rd:R.direction_state) (key:C.aead_key rd.alg{rd.key == Some key})
  (iv:C.aead_nonce{rd.static_iv == Some iv}) (k:option decoded -> X.script bool)
  (log:list P.entry{shaped log}) :
  Lemma (let script = buffered r dir iv rd.seq k in
    if r.left = 0 then script == k None else
    let input = B.append b (B.take r.used o) in
    let next = k (Some (DW.buffered_message rd input,DW.buffered_plaintext rd input)) in
    let m = X.endpoint rd.alg (key,iv) false in
    match read_plan iv rd.seq input,script with
    | Protected _ pkt,X.Ask side q more -> side == dir /\ q == I.Open pkt /\
      snd (m q log) == log /\ more (fst (m q log)) == next
    | Protected _ _,_ -> False
    | _,s -> s == next) =
  if r.left > 0 then (
    let p = read_plan iv rd.seq r.buffered in
    exact rd key iv r.buffered log;
    resumes rd.alg key iv false dir r.buffered p (fun d -> k (Some d)) log;
    match p with | Protected _ _ ->
      (match buffered r dir iv rd.seq k with | X.Done _ | X.Ask _ _ _ -> ())
    | Clear _ _ _ | Reject -> ())
