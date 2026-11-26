module Atlas.KeySchedule.ActivePairIdealReads

open FStar.Real
module A = Atlas.KeySchedule.ActiveAppInstall
module F = TLS.OutputFunctionality
module H = TLS.Handles
module K = TLS.Store
module C = TLS13.Crypto.Spec
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Hoare = SSProve.Hoare

type client = h:A.output0{H.name_of h == TLS.Types.CHT}
type server = h:A.output0{H.name_of h == TLS.Types.SHT}
type program = O.code F.request F.response bool
type answer = K.tagged & bool
let honest (v:TLS.Secrets.secret) : answer = {K.algorithm=Some TLS.Types.SHA256;value=v},true

let second (h:server) (go:answer -> answer -> program) (kc:answer) : program =
  O.Call (F.Read h) (go kc)
let both (c:client) (h:server) (go:answer -> answer -> program) (_:unit) : program =
  O.Call (F.Read c) (second h go)
let fixed_read (h:server) (go:answer -> answer -> program) (kc:answer) (_:unit) = second h go kc

let fresh (h:server) (k:unit -> program) : program = O.Call (F.Fresh h) k
let trial (c:client) (h:server) (go:answer -> answer -> program) : program =
  fresh h (both c h go)
let frozen (h:server) (go:answer -> answer -> program) (kc:answer) : program =
  fresh h (fixed_read h go kc)

let cont (k:unit -> program) (us:unit & F.state) = E.run (k (fst us)) F.step (snd us)
let unroll (h:server) (k:unit -> program) (s:F.state) :
  Lemma (E.run (fresh h k) F.step s == E.bind (F.step (F.Fresh h) s) (cont k)) =
  assert (E.run (fresh h k) F.step s == E.bind (F.step (F.Fresh h) s) (cont k)) by (FStar.Tactics.trefl ())

// The actual handshake schedule reads CHT before SHT. Freeze the already
// installed CHT, without resampling it or conditioning the SHT issuance.
let freeze (c:client) (h:server) (go:answer -> answer -> program)
  (s:F.state) (v:TLS.Secrets.secret{A.stored c v s}) :
  Lemma (E.run (trial c h go) F.step s ==
    E.run (frozen h go (honest v)) F.step s) =
  let left = both c h go in
  let right = fixed_read h go (honest v) in
  let l = cont left in let r = cont right in
  let rec same (d:D.dist (E.result (unit & F.state)){D.supported d (Hoare.outcome #unit (fun _ s -> A.stored c v s))}) :
    Lemma (E.bind d l == E.bind d r) (decreases d) =
    match d with
    | D.Return (E.Normal ((),st)) ->
      A.read c v st; E.call_normal #F.request #bool #F.state #F.response (F.Read c) (second h go) F.step st st (honest v)
    | D.Return E.Win | D.Abort -> ()
    | D.Choice a b | D.Weighted _ a b -> same a; same b in
  A.step c v s (F.Fresh h);
  same (F.step (F.Fresh h) s);
  unroll h left s;
  unroll h right s
