module Atlas.KeySchedule.ActiveAppReplayDomain

module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module N = Atlas.KeySchedule.ActiveHandshake
module Client = Atlas.KeySchedule.ActiveAppClientReplay
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module T = Atlas.KeySchedule.ActiveChronology
module D = SSProve.Distribution
module SZ = FStar.SizeT
module Reader = Atlas.KeySchedule.ActiveServerHelloIngress

private let same (a b:Ep.local) : r:bool{r <==> a == b} =
  a.conn = b.conn && a.pc = b.pc && a.ahead = b.ahead && a.physical = b.physical

let upper (event:N.action & N.reply) (prior:nat) =
  match event with | N.Start _ _,N.Started id -> if id >= prior then id+1 else prior | _ -> prior

let rec limit (h:N.history) : Tot nat (decreases h) =
  match h with | [] -> 0 | e::rest -> upper e (limit rest)

let rec outside (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (h:N.history) (id:nat{id >= limit h}) :
  Lemma (ensures Client.fresh id h == None /\ I.replay pub clock rd id h == None) (decreases h) =
  match h with | [] -> () | (a,r)::prior ->
    (match a,r with | N.Start _ _,N.Started _ | _,_ -> assert (id >= limit prior));
    outside pub clock rd prior id;
    match a,r with
    | N.Start _ _,N.Started i -> assert (i <> id)
    | N.Drive _ _ _,N.Output _ _ | N.Disconnect _,N.Ok | N.Feed _ _,N.Ok | _,_ -> ()

private let agrees (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (k:N.kernel Ep.local)
  (w:N.world Ep.local) (id:nat) : b:bool{b <==>
    (Client.agrees k (Client.fresh id w.public_log) (w.at id) /\
     I.agrees (I.replay pub clock rd id w.public_log) (w.at id))} =
  let c = Client.fresh id w.public_log in let s = I.replay pub clock rd id w.public_log in let slot = w.at id in
  let client:bool = match c,slot with | None,_ -> true | Some _,None -> false | Some name,Some v ->
    v.N.live && v.N.side = N.Client && same v.N.local (k.init_client name) in
  let server:bool = match s,slot with | None,_ -> true | Some _,None -> false | Some img,Some v ->
    v.N.live && v.N.side = N.Server && same v.N.local img.I.ep && v.N.pending = img.I.pending in
  client && server

let rec all (n:nat) (p:nat -> Tot bool) :
  Tot (b:bool{b <==> (forall (i:nat). i < n ==> p i)}) (decreases n) =
  if n = 0 then true else all (n-1) p && p (n-1)

let domain (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (k:N.kernel Ep.local)
  (w:N.world Ep.local) : b:bool{b <==> Client.both pub clock rd k w} =
  let n = limit w.public_log in let b = all n (agrees pub clock rd k w) in
  let one (id:nat) : Lemma (b ==> agrees pub clock rd k w id) =
    if id >= n then outside pub clock rd w.public_log id in
  FStar.Classical.forall_intro one; b

let round (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (b:N.limits)
  (k:N.kernel Ep.local{pub.certificates == N.public_directory k.credentials /\ I.handles rd k /\
    (forall name (cred:N.credential). k.init_server name cred == Atlas.KeySchedule.ActiveEndpointInitialization.server clock cred.identity)})
  (st:T.state Ep.local{domain pub clock rd k st.world}) (a:N.action) :
  Lemma (D.supported (T.step b k st a) (fun u -> domain pub clock rd k u.world)) =
  let w = st.world in let d = N.step b k w a in
  Client.round b k w a; I.round pub clock rd b k w a;
  D.supported_conj d (Client.tracks k) (I.tracks pub clock rd);
  D.supported_mono d (fun u -> Client.tracks k u /\ I.tracks pub clock rd u) (fun u -> domain pub clock rd k u);
  Atlas.KeySchedule.ActivePairStartupResidual.pull (T.step b k st a) (fun u -> u.world) (fun u -> domain pub clock rd k u)

let transfer (pub:N.public_setup) (clock:SZ.t) (rd:Reader.reader) (k:N.kernel Ep.local)
  (x:N.world Ep.local{domain pub clock rd k x}) (y:N.world Ep.local{y.public_log == x.public_log})
  (at:(id:nat{id < limit x.public_log} -> Lemma (x.at id == y.at id))) :
  Lemma (domain pub clock rd k y) =
  let each (id:nat) : Lemma (agrees pub clock rd k y id) =
    if id >= limit x.public_log then outside pub clock rd x.public_log id else at id in
  FStar.Classical.forall_intro each
