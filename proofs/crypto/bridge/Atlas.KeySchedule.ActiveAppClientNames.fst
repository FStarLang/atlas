module Atlas.KeySchedule.ActiveAppClientNames

// Every allocated session's intended peer is the directory point of the name
// it was started with. The public log records that name, so a controller
// holding the public directory computes the intended peer of any session
// (needed to replay the authentication monitor at a client acceptance).

module N = Atlas.KeySchedule.ActiveHandshake
module Chain = Atlas.KeySchedule.ActiveSessionChain
module Q = Atlas.KeySchedule.ActiveAppQuiet
module D = SSProve.Distribution
module B = TLS13.Bytes
module RD = Atlas.KeySchedule.ActiveAppReplayDomain
module Ep = Atlas.KeySchedule.ActiveBufferedEndpoint
module T = Atlas.KeySchedule.ActiveChronology
module Cells = Atlas.KeySchedule.ActiveAppReachableCells

let rec named (id:N.sid) (h:N.history) : Tot (option TLS13.Types.hostname) (decreases h) =
  match h with | [] -> None | (a,r)::prior ->
    match a,r with
    | N.Start _ name,N.Started i -> if i = id then Some name else named id prior
    | _ -> named id prior

let point_of (d:N.directory) (name:TLS13.Types.hostname) : option N.point =
  match N.lookup name d with | Some c -> Some c.N.verification_point | None -> None

let intended (d:N.directory) (id:N.sid) (h:N.history) : option N.point =
  match named id h with | Some name -> point_of d name | None -> None

let agrees (#s:Type0) (d:N.directory) (name:option TLS13.Types.hostname) (slot:option (N.cell s)) =
  match name,slot with | Some name,Some c -> c.N.intended == point_of d name | _ -> True

let tracks (#s:Type0) (k:N.kernel s) (w:N.world s) =
  forall id. agrees k.N.credentials (named id w.N.public_log) (w.N.at id)

let initial (#s:Type0) (k:N.kernel s) (b:N.limits) : Lemma (tracks k (N.initial #s b)) = ()

let round (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s{tracks k w}) (a:N.action) :
  Lemma (D.supported (N.step b k w a) (tracks k)) =
  match a with
  | N.Start role name -> (match role,N.lookup name k.credentials with
    | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.CorruptSigningKey name -> (match N.lookup name k.credentials with | None | Some _ -> ())
  | N.Feed i _ | N.Disconnect i -> (match w.at i with | None | Some _ -> ())
  | N.Drive i offered cap -> match w.at i with | None -> () | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      let av = min offered (B.length c.pending) in let work = min b.per_drive w.work_left in
      let law = k.drive c.side c.local w.rng (B.take av c.pending) cap work in let answer = N.drive_answer w i c av cap work a in
      let each (q:N.quantum s c.side av cap) : Lemma (D.supported (answer q) (tracks k)) =
        Chain.drive_table w i c av cap work q;
        let u = N.finish_drive w i c av cap work q in
        let sigs = match c.side,c.intended with | N.Server,Some p -> FStar.List.Tot.append w.signatures (N.tag_attempts i p q.attempts)
          | _ -> w.signatures in
        Q.unchanged {w with signatures=sigs;work_left=w.work_left-work;output_left=w.output_left-cap;
          rng=FStar.List.Tot.append w.rng q.draws} i c.intended q.milestones;
        assert (u.public_log == w.public_log);
        let slot (id:N.sid) : Lemma (agrees k.credentials (named id ((a,N.Output q.emitted q.outcome)::w.public_log)) (u.at id)) =
          assert (agrees k.credentials (named id w.public_log) (w.at id)) in
        FStar.Classical.forall_intro slot in
      FStar.Classical.forall_intro each;
      D.supported_all law (fun q -> D.supported (answer q) (tracks k));
      D.supported_bind law answer (tracks k);
      N.scheduled_drive b k w i c offered cap)

private let rec bound (id:N.sid) (h:N.history) :
  Lemma (ensures Some? (named id h) ==> id < RD.limit h) (decreases h) =
  match h with | [] -> () | (a,r)::prior -> bound id prior;
    match a,r with | N.Start _ _,N.Started _ | _,_ -> ()

let transfer (k:N.kernel Ep.local) (x:T.state Ep.local{tracks k x.T.world})
  (y:T.state Ep.local{Cells.matches x y}) : Lemma (tracks k y.T.world) =
  let one (id:N.sid) : Lemma (agrees k.credentials (named id y.world.public_log) (y.world.at id)) =
    bound id x.world.public_log;
    assert (agrees k.credentials (named id x.world.public_log) (x.world.at id));
    if Some? (named id x.world.public_log) then Cells.at x y id in
  FStar.Classical.forall_intro one

// A drive does not change the cell's intended peer or the session's name.
let driven (#s:Type0) (b:N.limits) (k:N.kernel s) (w:N.world s{tracks k w}) (id:N.sid) (c:N.cell s{w.at id == Some c}) :
  Lemma (Some? (named id w.public_log) ==> c.intended == intended k.credentials id w.public_log) =
  assert (agrees k.credentials (named id w.public_log) (w.at id))
