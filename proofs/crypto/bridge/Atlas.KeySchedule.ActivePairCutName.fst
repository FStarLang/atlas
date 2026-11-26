module Atlas.KeySchedule.ActivePairCutName

module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module Names = Atlas.KeySchedule.ActiveSessionNames
module B = TLS13.Bytes
module D = SSProve.Distribution

let named (#s:Type0) (client:N.sid) (name:B.bytes) (w:N.world s) =
  client < w.next /\ Names.name N.Client client w.public_log == Some name

private let rec events (#s:Type0) (w:N.world s) (i:N.sid) (p:option N.point) (#r:N.role) (ms:list (N.milestone r)) :
  Lemma (let u = N.record_many w i p ms in u.public_log == w.public_log /\ u.next == w.next) (decreases ms) =
  match ms with | [] -> () | m::tl ->
    (match m with | N.VerifiedClientFinished | N.ProducedServerFinished _ | N.VerifiedServerFinished _
     | N.VerifiedOutsideProfile _ -> events (N.record w i p (Some m)) i p tl)

let driven (#s:Type0) (w:N.world s) (sid:N.sid) (c:N.cell s) (n cap work:nat)
  (q:N.quantum s c.side n cap) :
  Lemma (requires n <= B.length c.pending /\ work <= w.work_left /\ cap <= w.output_left)
    (ensures (let u = N.finish_drive w sid c n cap work q in u.public_log == w.public_log /\ u.next == w.next)) =
  let signatures = match c.side,c.intended with | N.Server,Some p ->
    FStar.List.Tot.append w.signatures (N.tag_attempts sid p q.attempts) | _ -> w.signatures in
  events {w with signatures;work_left=w.work_left-work;output_left=w.output_left-cap;rng=FStar.List.Tot.append w.rng q.draws}
    sid c.intended q.milestones

let recorded_drive (#s:Type0) (client:N.sid) (name:B.bytes) (k:N.kernel s)
  (st:T.state s{named client name st.world}) (sid:N.sid)
  (c:N.cell s{st.world.at sid == Some c /\ c.live}) (n:nat{n <= B.length c.pending})
  (offered:nat) (cap:nat{cap <= st.world.output_left}) (work:nat{work <= st.world.work_left})
  (q:N.quantum s c.side n cap) :
  Lemma (named client name (T.driven k st sid c n cap work (N.Drive sid offered cap) q).world) =
  assert (B.length (B.take n c.pending) == n);
  driven st.world sid c n cap work q;
  let u = T.driven k st sid c n cap work (N.Drive sid offered cap) q in
  assert (u.world.public_log == (N.Drive sid offered cap,N.Output q.emitted q.outcome)::st.world.public_log)

let step (#s:Type0) (client:N.sid) (name:B.bytes) (b:N.limits) (k:N.kernel s)
  (w:N.world s{named client name w}) (act:N.action) : Lemma (D.supported (N.step b k w act) (named client name)) =
  match act with
  | N.Start r nm -> (match r,N.lookup nm k.credentials with | N.Client,None | N.Client,Some _ | N.Server,None | N.Server,Some _ -> ())
  | N.Feed i _ | N.Disconnect i -> (match w.at i with | Some _ | None -> ())
  | N.CorruptSigningKey nm -> (match N.lookup nm k.credentials with | Some _ | None -> ())
  | N.Drive i offered cap -> match w.at i with | None -> () | Some c ->
    if c.live && cap <= w.output_left && w.work_left > 0 then (
      let n = min offered (B.length c.pending) in let work = min b.per_drive w.work_left in
      let d = k.drive c.side c.local w.rng (B.take n c.pending) cap work in let next = N.drive_answer w i c n cap work act in
      let one (q:N.quantum s c.side n cap) : Lemma (D.supported (next q) (named client name)) = driven w i c n cap work q in
      FStar.Classical.forall_intro one; D.supported_all d (fun q -> D.supported (next q) (named client name));
      D.supported_bind d next (named client name); N.scheduled_drive b k w i c offered cap)

private let rec pull (#s:Type0) (d:D.dist (T.state s)) (p:N.world s -> prop) :
  Lemma (requires D.supported (D.map (fun (u:T.state s) -> u.world) d) p)
    (ensures D.supported d (fun u -> p u.world)) (decreases d) =
  match d with | D.Choice l r | D.Weighted _ l r -> pull l p; pull r p | _ -> ()

let preserve (#s:Type0) (client:N.sid) (name:B.bytes) (b:N.limits) (k:N.kernel s)
  (st:T.state s{named client name st.world}) (act:N.action) :
  Lemma (D.supported (T.step b k st act) (fun u -> named client name u.world)) =
  step client name b k st.world act; pull (T.step b k st act) (named client name)
