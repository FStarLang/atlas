module Atlas.KeySchedule.ActivePairOnlineWait

module Start = Atlas.KeySchedule.ActivePairStartupGame
module Prefix = Atlas.KeySchedule.ActivePairOfferWait
module Select = Atlas.KeySchedule.ActivePairRefreshSelect
module W = Atlas.KeySchedule.ActivePairRefreshWait
module N = Atlas.KeySchedule.ActiveHandshake
module E = Atlas.KeySchedule.ActiveBufferedEndpoint
module B = TLS13.Bytes
module D = SSProve.Distribution
module CS = TLS13.Spec.StateMachine
module RNG = Atlas.KeySchedule.RandomTrace
module P = Atlas.KeySchedule.ClientHelloSampling
module DH = Atlas.KeySchedule.DH
module Enc = Atlas.KeySchedule.Encoding
module Fin = Atlas.KeySchedule.Finite
module L = FStar.List.Tot
module Ser = Atlas.KeySchedule.HelloSerializer
module Rd = Atlas.KeySchedule.ActiveClientRecord
module In = Atlas.KeySchedule.ActiveClientIngress
module Rec = TLS13.Record.Spec

#set-options "--z3rlimit 10"

// Map proof-side parsers over the finite branches of the actual scheduler.
// The function at a leaf sees just the stopped choice, never later choices.
private let rec project (#a #b:Type0) (f:a -> GTot b) (d:D.dist a) : GTot (D.dist b) (decreases d) =
  match d with | D.Abort -> D.Abort | D.Return v -> D.Return (f v)
  | D.Choice l r -> D.Choice (project f l) (project f r)
  | D.Weighted w l r -> D.Weighted w (project f l) (project f r)

type issued (cfg:CS.connection_config) (p:P.p256_public_function)
  (r pk aux:B.bytes_of_len 32) = o:Start.receipt{o == Start.issued p cfg (Some r) (Some (DH.encode pk)) (Some aux)}

// Only three bounded, available startup values index the table. In particular
// its middle index is the public share, not the selected X25519 exponent.
let tabulate (#a:Type0) (cfg:CS.connection_config) (p:P.p256_public_function)
  (run:(o:Start.receipt{N.Output? o.reply} -> GTot (D.dist (option a)))) :
  GTot (w:(Start.receipt -> Tot (D.dist (option a))){(forall (r pk aux:B.bytes_of_len 32) (o:issued cfg p r pk aux).
    w o == run o) /\ (forall (o:Start.receipt). None? o.offer ==> w o == D.Return None)}) =
  let leaf (random key aux:TLS.Types.bytes) : GTot (D.dist (option a)) =
    if L.length random = 32 && L.length key = 32 && L.length aux = 32 then
      run (Start.issued p cfg (Some (Enc.to_bytes random)) (Some (DH.encode (Enc.to_bytes key))) (Some (Enc.to_bytes aux)))
    else D.Return None in
  let tab = Fin.tabulate3 32 32 32 leaf (D.Return None) in
  let w (o:Start.receipt) = match o.offer with | None -> D.Return None | Some s ->
    match s.start_client_p256_private with | None -> D.Return None | Some aux ->
    tab (Enc.from_bytes s.start_client_random) (Enc.from_bytes s.start_client_key_share_public) (Enc.from_bytes aux) in
  let law (r pk aux:B.bytes_of_len 32) (o:issued cfg p r pk aux) : Lemma (w o == run o) =
    DH.roundtrip pk; Enc.bytes_inverse r; Enc.bytes_inverse pk; Enc.bytes_inverse aux in
  FStar.Classical.forall_intro_3 (fun r pk aux -> FStar.Classical.forall_intro (law r pk aux)); w

let selected (#t:Type0) (client:N.sid) (blank:E.local) (policy:RNG.failure_policy) (key:B.bytes)
  (finish:Prefix.local -> Select.plan -> GTot (option t)) (z:Prefix.local & W.boundary E.local) =
  let x,boundary = z in match Select.select client blank (Some key) policy boundary with
  | None -> None | Some plan -> finish x plan

let leaf (#a:Type0) (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (strategy:N.strategy)
  (cfg:CS.connection_config) (p:P.p256_public_function) (network:nat) (ticks:pos)
  (policy:RNG.failure_policy) (width:nat -> nat) (w:N.world E.local)
  (c:N.cell E.local{w.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= w.output_left}) (skip remaining:nat)
  (finish:Prefix.local -> Select.plan -> GTot (option a)) (o:Start.receipt{N.Output? o.reply}) : GTot (D.dist (option a)) =
  let serialize = Ser.client_for cfg in let open_ = Rd.clear In.capacity in
  match o.offer with
    | None -> D.Return None | Some s ->
      let d = Prefix.wait client blank b k strategy cfg serialize network ticks width open_ B.empty B.empty
        w c offered cap skip remaining o in
      project (selected client blank policy s.start_client_key_share_public finish) d

let select (#a:Type0) (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (strategy:N.strategy)
  (cfg:CS.connection_config) (p:P.p256_public_function) (network:nat) (ticks:pos)
  (policy:RNG.failure_policy) (width:nat -> nat) (w:N.world E.local)
  (c:N.cell E.local{w.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= w.output_left}) (skip remaining:nat)
  (finish:Prefix.local -> Select.plan -> GTot (option a)) =
  tabulate cfg p (leaf client blank b k strategy cfg p network ticks policy width w c offered cap skip remaining finish)

let provision (#a:Type0) (cfg:CS.connection_config)
  (build:Ser.client_serializer -> Rd.opener -> Atlas.KeySchedule.Finished.builder ->
    Prefix.local -> Select.plan -> Atlas.KeySchedule.RecordRead.message_decoder -> GTot a)
  : GTot (Prefix.local -> Select.plan -> GTot a) =
  let ser = Ser.client_for cfg in let clear = Rd.clear In.capacity in
  let fin = Atlas.KeySchedule.ActivePairServerTail.finished_builder () in
  fun x plan -> build ser clear fin x plan (Atlas.KeySchedule.ActivePairServerTail.record_decoder
    (CS.aead_alg_of_cipher_suite plan.header.suite))

module G = Atlas.KeySchedule.ActiveGhostScore
open FStar.Real

private let rec project_score (#s #t:Type0) (build:s -> GTot t) (d:D.dist s) (test:t -> GTot real) :
  Lemma (G.expect (project build d) test == G.expect d (fun x -> test (build x))) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> project_score build l test; project_score build r test | _ -> ()

let observe (#t:Type0) (client:N.sid) (blank:E.local) (policy:RNG.failure_policy) (key:B.bytes)
  (finish:Prefix.local -> Select.plan -> GTot (option t)) (test:option t -> GTot real) (z:Prefix.local & W.boundary E.local) =
  test (selected client blank policy key finish z)

let select_score (#t:Type0) (client:N.sid) (blank:E.local) (b:N.limits) (k:N.kernel E.local) (strategy:N.strategy)
  (cfg:CS.connection_config) (p:P.p256_public_function) (network:nat) (ticks:pos)
  (policy:RNG.failure_policy) (width:nat -> nat) (w:N.world E.local)
  (c:N.cell E.local{w.at client == Some c /\ c.live /\ c.side == N.Client})
  (offered:nat) (cap:nat{cap <= w.output_left}) (skip remaining:nat)
  (finish:Prefix.local -> Select.plan -> GTot (option t)) (test:option t -> GTot real)
  (r pk aux:B.bytes_of_len 32) :
  Lemma (let o = Start.issued p cfg (Some r) (Some (DH.encode pk)) (Some aux) in
    G.expect (select client blank b k strategy cfg p network ticks policy width w c offered cap skip remaining finish o) test ==
    G.expect (Prefix.wait client blank b k strategy cfg (Ser.client_for cfg) network ticks width (Rd.clear In.capacity)
      B.empty B.empty w c offered cap skip remaining o) (observe client blank policy pk finish test)) =
  DH.roundtrip pk;
  let o = Start.issued p cfg (Some r) (Some (DH.encode pk)) (Some aux) in
  let d = Prefix.wait client blank b k strategy cfg (Ser.client_for cfg) network ticks width (Rd.clear In.capacity)
    B.empty B.empty w c offered cap skip remaining o in
  let run = leaf client blank b k strategy cfg p network ticks policy width w c offered cap skip remaining finish in
  let tab = tabulate cfg p run in
  eliminate forall (r pk aux:B.bytes_of_len 32) (o:issued cfg p r pk aux). tab o == run o with r pk aux o;
  assert (run o == project (selected client blank policy pk finish) d);
  project_score (selected client blank policy pk finish) d test;
  let rec same (ds:D.dist (Prefix.local & W.boundary E.local)) :
    Lemma (G.expect ds (fun z -> test (selected client blank policy pk finish z)) ==
      G.expect ds (observe client blank policy pk finish test)) (decreases ds) =
    match ds with | D.Choice l r | D.Weighted _ l r -> same l; same r | _ -> () in
  same d
