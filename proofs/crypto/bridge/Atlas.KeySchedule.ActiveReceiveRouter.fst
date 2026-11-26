module Atlas.KeySchedule.ActiveReceiveRouter

open FStar.Real
open Atlas.KeySchedule.ActiveReceiveCheck
module R = Atlas.KeySchedule.ActiveFinishedRouter
module Mixed = Atlas.KeySchedule.ActiveMixedFinishedStep
module I = Atlas.KeySchedule.ActiveFinishedInstall
module Online = Atlas.KeySchedule.ActiveFinishedOnline
module F = TLS.OutputFunctionality
module Hash = Atlas.KeySchedule.ActiveCollisionReport
module MAC = Atlas.KeySchedule.ActiveFinished
module L = FStar.List.Tot
module O = SSProve.Oracle
module CI = Atlas.KeySchedule.ClientInput
module G = Atlas.KeySchedule.ActiveFragment
module Rd = Atlas.KeySchedule.ActiveClientRecord
module M = TLS13.Messages
module CT = TLS13.Impl.Client.Types
module B = TLS13.Bytes

let issue (#h:I.handle) (#a:Type0) (hash:Hash.hash)
  (t:Hash.input) (d:decision a) (next:a -> R.program h) : R.program h =
  match d with | Done v -> next v | Check tag k -> Mixed.check hash t tag (fun ok -> next (k ok))

let cost (#h:I.handle) (#a:Type0) (hash:Hash.hash)
  (t:Hash.input) (d:decision a) (q:nat) (next:a -> R.program h)
  : Lemma (requires forall v. R.cost (next v) q)
    (ensures R.cost (issue hash t d next) (match d with | Done _ -> q | Check _ _ -> q+1)) =
  match d with | Done _ -> () | Check tag k -> Mixed.check_cost hash t tag q (fun ok -> next (k ok))

let score (#h:I.handle) (#a #s:Type0) (hash:Hash.hash)
  (t:Hash.input) (d:decision a) (next:a -> R.program h) (handler:R.handler h s) (store:s)
  (mac:MAC.mac) (key:MAC.word) (seen:list MAC.word)
  : Lemma (let test = verified mac key (hash t) in
    R.run (issue hash t d next) handler store (mac key) seen ==
      (if (match d with | Check v _ -> test v && not (L.mem (hash t) seen) | _ -> false) then 1.0R
       else R.run (next (eval d test)) handler store (mac key) seen)) =
  match d with | Done _ | Check _ _ -> ()

let rec weaken (#h:I.handle) (p:R.program h) (n m:nat{n <= m})
  : Lemma (requires R.cost p n) (ensures R.cost p m) (decreases p) =
  match p with
  | O.Ret _ | O.Fail -> ()
  | O.Flip l r | O.Choose _ l r -> weaken l n m; weaken r n m
  | O.Call (R.Output _) k -> FStar.Classical.forall_intro (fun v -> weaken (k v) n m)
  | O.Call (R.Finished _) k -> FStar.Classical.forall_intro (fun v -> weaken (k v) (n-1) (m-1))

let issue_bound (#h:I.handle) (#a:Type0) (hash:Hash.hash) (t:Hash.input)
  (d:decision a) (q:nat) (next:a -> R.program h)
  : Lemma (requires forall v. R.cost (next v) q)
    (ensures R.cost (issue hash t d next) (q+1)) =
  cost hash t d q next; match d with | Done v -> weaken (next v) q (q+1) | Check _ _ -> ()

// The drain decision and its transcript may depend on the direct reply,
// including a reply the real MAC would never give.
let buffered (#h:I.handle) (#a #b:Type0) (hash:Hash.hash) (t:Hash.input)
  (d:decision a) (pending:a -> Hash.input & decision b) (next:a -> b -> R.program h) =
  issue hash t d (fun v -> let t',d' = pending v in issue hash t' d' (next v))

let buffered_bound (#h:I.handle) (#a #b:Type0) (hash:Hash.hash) (t:Hash.input)
  (d:decision a) (pending:a -> Hash.input & decision b) (next:a -> b -> R.program h) (q:nat)
  : Lemma (requires forall v w. R.cost (next v w) q)
    (ensures R.cost (buffered hash t d pending next) (q+2)) =
  let k v = let t',d' = pending v in issue hash t' d' (next v) in
  let one v : Lemma (R.cost (k v) (q+1)) =
    let t',d' = pending v in issue_bound hash t' d' q (next v) in
  FStar.Classical.forall_intro one;
  issue_bound hash t d (q+1) k

private let fresh (#h:I.handle) (#a #s:Type0) (hash:Hash.hash) (t:Hash.input)
  (d:decision a) (v:MAC.word) (next:a -> R.program h) (handler:R.handler h s) (store:s)
  (mac:MAC.mac) (key:MAC.word) (seen:list MAC.word)
  : Lemma (requires asked d == Some v /\ verified mac key (hash t) v /\ not (L.mem (hash t) seen))
    (ensures R.run (issue hash t d next) handler store (mac key) seen == 1.0R) =
  score hash t d next handler store mac key seen;
  match d with | Check _ _ -> () | Done _ -> false_elim ()

let direct_win (#h:I.handle) (#s:Type0) (hash:Hash.hash) (t:Hash.input)
  (meta:CI.metadata) (seq:nat) (sh:nat -> bool) (n:nat) (pt:M.plaintext) (tag:MAC.word)
  (next:(CT.client_status & nat) -> R.program h) (handler:R.handler h s) (store:s)
  (mac:MAC.mac) (key:MAC.word) (seen:list MAC.word)
  : Lemma (requires (let d = receive meta seq (B.length t) sh (Rd.Direct n pt (Some (M.TlsHandshake (M.Finished tag)))) in
      fst (eval d (verified mac key (hash t))) == CT.StepOk /\ not (L.mem (hash t) seen)))
    (ensures (let d = receive meta seq (B.length t) sh (Rd.Direct n pt (Some (M.TlsHandshake (M.Finished tag)))) in
      R.run (issue hash t d next) handler store (mac key) seen == 1.0R)) =
  direct_finished meta seq (B.length t) sh n pt tag (verified mac key (hash t));
  fresh hash t (receive meta seq (B.length t) sh (Rd.Direct n pt (Some (M.TlsHandshake (M.Finished tag)))))
    tag next handler store mac key seen

let drain_win (#h:I.handle) (#s:Type0) (hash:Hash.hash) (t:Hash.input)
  (p:G.parser) (meta:CI.metadata) (seq:nat) (b:G.buffer) (tag:MAC.word) (n:nat)
  (next:G.attempt -> R.program h) (handler:R.handler h s) (store:s)
  (mac:MAC.mac) (key:MAC.word) (seen:list MAC.word)
  : Lemma (requires (let d = drain p meta seq (B.length t) b in
      eval d (verified mac key (hash t)) == G.Deliver (M.Finished tag) n /\ not (L.mem (hash t) seen)))
    (ensures R.run (issue hash t (drain p meta seq (B.length t) b) next) handler store (mac key) seen == 1.0R) =
  drained_finished p meta seq (B.length t) b tag n (verified mac key (hash t));
  fresh hash t (drain p meta seq (B.length t) b) tag next handler store mac key seen
