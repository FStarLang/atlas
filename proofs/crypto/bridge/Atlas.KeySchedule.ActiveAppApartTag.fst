module Atlas.KeySchedule.ActiveAppApartTag

// A public-log marker of the server sessions the apart walk may intercept:
// a session is tagged from the first running drive at which its ingress
// replay shows an apart (P-256/hybrid) endpoint, until it is restarted.

module N = Atlas.KeySchedule.ActiveHandshake
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module AS = Atlas.KeySchedule.ActiveServerApartStable
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module SZ = FStar.SizeT

let marked (x:option I.image) : bool =
  match x with | Some img -> AS.apart img.I.ep.Atlas.KeySchedule.ActiveBufferedEndpoint.conn | None -> false

let rec tag (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (h:N.history) (id:N.sid) : Tot bool (decreases h) =
  match h with
  | [] -> false
  | (a,r)::prior ->
    match a,r with
    | N.Start _ _,N.Started i -> if i = id then false else tag pub clock rd prior id
    | N.Drive i _ _,N.Output _ N.Running ->
      if i = id then tag pub clock rd prior id || marked (I.replay pub clock rd id prior) else tag pub clock rd prior id
    | _,_ -> tag pub clock rd prior id

let tag_step (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (log:N.history) (j:N.sid) (a:N.action) (r:N.reply) :
  Lemma (requires tag pub clock rd log j /\ (match a,r with | N.Start _ _,N.Started i -> i <> j | _ -> True))
    (ensures tag pub clock rd ((a,r)::log) j) = ()

let tag_grab (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (log:N.history) (i offered cap:nat) (out:TLS13.Bytes.bytes) :
  Lemma (requires marked (I.replay pub clock rd i log) \/ tag pub clock rd log i)
    (ensures tag pub clock rd ((N.Drive i offered cap,N.Output out N.Running)::log) i) = ()
