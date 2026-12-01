module Atlas.KeySchedule.ActiveAppServerFull

// The completeness invariant of ActiveAppServerComplete, lifted to the
// chronology steps of the apart walk: a plain (non-intercepted) step and an
// intercepted apart drive both keep every live server session tracked by a
// public-log replay or by the apart store.

module SC = Atlas.KeySchedule.ActiveAppServerComplete
module AW = Atlas.KeySchedule.ActiveAppApartWalk
module I = Atlas.KeySchedule.ActiveAppIngressReplay
module First = Atlas.KeySchedule.ActiveAppFirstInstallReplay
module St = Atlas.KeySchedule.ActiveAppApartStore
module AS = Atlas.KeySchedule.ActiveServerApartStable
module Reg = Atlas.KeySchedule.ActiveRefreshInterpreter
module End = Atlas.KeySchedule.ActiveClassicalEndpoints
module Prov = Atlas.KeySchedule.ActiveCredentialUnion
module Alias = Atlas.KeySchedule.ActiveAliases
module Read = Atlas.KeySchedule.ActiveServerHelloIngress
module TB = Atlas.KeySchedule.ActiveTranscriptBounds
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Res = Atlas.KeySchedule.ActivePairStartupResidual
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module D = SSProve.Distribution
module B = TLS13.Bytes
module SZ = FStar.SizeT

#set-options "--fuel 1 --ifuel 1"

let fills (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (st:St.store) (a:N.action)
  (u:N.world Ep.local) : prop =
  b2t (SC.full pub clock rd xs u (St.after st a u.N.public_log))

let unseen (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (b:N.limits) (w:N.world Ep.local) (st:St.store)
  (a:N.action) : prop =
  match a with
  | N.Drive i _ _ -> T.enabled b w a ==> (None? (St.lookup i st) ==>
    (match I.replay pub clock rd i w.N.public_log with | Some v -> not (AS.apart v.I.ep.Ep.conn) | None -> True))
  | _ -> True

// A plain step keeps the invariant.
#push-options "--z3rlimit 40"
let stepped (#pub:N.public_setup) (#time:SZ.t) (#count:pos) (keys:Prov.provisioning count)
  (bs:list (Alias.binding keys)) (f:End.parameters pub time TB.limit) (clock:SZ.t) (tail:N.kernel Ep.local)
  (u:unit{SC.classical f}) (b:N.limits) (x:T.state Ep.local) (st:St.store) (a:N.action) :
  Lemma (requires (let w = x.T.world in let xs = Reg.leaves (Alias.directory bs) in
      SC.full pub clock f.End.reader xs w st /\
      (SZ.v clock > 0 ==> (SC.kernel_ok pub (End.kernel keys bs f clock tail ()) /\
        pub.N.certificates == N.public_directory (Alias.directory bs) /\
        I.tracks pub clock f.End.reader w /\ First.tracks pub clock f.End.reader xs TB.limit w /\
        unseen pub clock f.End.reader b w st a))))
    (ensures D.supported (T.step b (End.kernel keys bs f clock tail ()) x a)
      (fun u -> fills pub clock f.End.reader (Reg.leaves (Alias.directory bs)) st a u.T.world)) =
  let k = End.kernel keys bs f clock tail () in let w = x.T.world in
  let xs = Reg.leaves (Alias.directory bs) in let rd = f.End.reader in
  let post = fills pub clock rd xs st a in
  let d = N.step b k w a in
  (if SZ.v clock = 0 then D.supported_all d post
   else (
     (match a with
      | N.Drive i offered cap ->
        if T.enabled b w a then (assert (Chain.slot w x.T.past i); SC.driven keys bs f clock tail u b w st i offered cap)
        else SC.plain pub clock rd xs b k w st a
      | _ -> SC.plain pub clock rd xs b k w st a);
     D.supported_mono d (SC.completed pub clock rd xs st a) post));
  Res.pull (T.step b k x a) (fun u -> u.T.world) post;
  D.supported_mono (T.step b k x a) (fun u -> post u.T.world)
    (fun u -> fills pub clock f.End.reader (Reg.leaves (Alias.directory bs)) st a u.T.world)
#pop-options

// An intercepted apart drive keeps the invariant: the driven session, if
// still running, is apart and re-entered into the store.
#push-options "--z3rlimit 40"
let grabbed (pub:N.public_setup) (clock:SZ.t) (rd:Read.reader) (xs:list Reg.leaf) (k:N.kernel Ep.local)
  (x:T.state Ep.local) (st:St.store) (i:N.sid) (offered cap fuel:nat)
  (c:N.cell Ep.local{x.T.world.N.at i == Some c /\ c.N.live /\ c.N.side == N.Server /\
    cap <= x.T.world.N.output_left /\ fuel <= x.T.world.N.work_left})
  (q:N.quantum Ep.local c.N.side (min offered (B.length c.N.pending)) cap) :
  Lemma (requires SC.full pub clock rd xs x.T.world st /\ (q.N.outcome = N.Running ==> AS.apart q.N.local'.Ep.conn))
    (ensures SC.full pub clock rd xs
      (T.driven k x i c (min offered (B.length c.N.pending)) cap fuel (N.Drive i offered cap) q).T.world
      (AW.regrab st i c q)) =
  if SZ.v clock > 0 then (
    let w = x.T.world in let n = min offered (B.length c.N.pending) in let a = N.Drive i offered cap in
    let reply = N.Output q.N.emitted q.N.outcome in
    let y = T.driven k x i c n cap fuel a q in
    let uw = N.finish_drive w i c n cap fuel q in
    Chain.drive_table w i c n cap fuel q;
    let sigs = match c.N.side,c.N.intended with | N.Server,Some p -> FStar.List.Tot.append w.N.signatures (N.tag_attempts i p q.N.attempts)
      | _ -> w.N.signatures in
    Atlas.KeySchedule.ActiveAppQuiet.unchanged {w with N.signatures=sigs;work_left=w.N.work_left-fuel;output_left=w.N.output_left-cap;
      rng=FStar.List.Tot.append w.N.rng q.N.draws} i c.N.intended q.N.milestones;
    assert (uw.N.public_log == w.N.public_log);
    let u' = y.T.world in
    assert (u'.N.public_log == (a,reply)::w.N.public_log);
    let st' = AW.regrab st i c q in
    let slot (id:N.sid) : Lemma (id < u'.N.next ==> SC.present pub clock rd xs u' st' id) =
      if id < u'.N.next then (
        if id = i then (
          if q.N.outcome = N.Running then assert (Some? (St.lookup i st'))
          else ())
        else (
          assert (SC.present pub clock rd xs w st id);
          SC.lookup_remove i id st;
          assert (St.lookup id st' == St.lookup id st);
          SC.others pub clock rd xs w u' st st' a reply id)) in
    FStar.Classical.forall_intro slot)
#pop-options
