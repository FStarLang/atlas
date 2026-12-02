module Atlas.KeySchedule.ActiveAppAddressTest

open FStar.Real
module N = Atlas.KeySchedule.ActiveHandshake
module T = Atlas.KeySchedule.ActiveChronology
module A = Atlas.KeySchedule.ActiveAppFreshPair
module Nom = Atlas.KeySchedule.ActiveAppNomination
module Pick = Atlas.KeySchedule.ActiveAppOutputChallenge
module P = Atlas.KeySchedule.ActiveAppHiddenPair
module Issue = Atlas.KeySchedule.ActiveAppIssueContinuation
module Loss = Atlas.KeySchedule.ActiveInstallLoss
module S = Atlas.KeySchedule.ActiveOutputSlots
module F = TLS.OutputFunctionality
module Log = TLS.Log
module D = SSProve.Distribution
module E = SSProve.Stopped
module Filter = Atlas.KeySchedule.TerminalFilter

type choice (t:Type0) = T.state t & N.sid
let matches (#t:Type0) (c:A.client) (s:A.server) (x:choice t) =
  let st,i = x in match Pick.nominated st i with | None -> false | Some v -> Pick.addresses v = (c,s)

let test (#t:Type0) (a:N.adversary) (c:A.client) (s:A.server) (x:choice t) : A.test =
  let st,i = x in if matches c s x then A.observe a st.world.public_log i (N.revealed st.world i) else fun _ -> 0.0R

let selected (#t:Type0) (a:N.adversary) (c:A.client) (s:A.server) (out:E.result (choice t & S.slots)) =
  match out with | E.Win -> 0.0R | E.Normal (x,_) ->
    let st,i = x in if matches c s x then Filter.win (Nom.selected a true st.world i) else 0.0R

let zero () : Lemma (A.uniform (fun _ -> 0.0R) == 0.0R) =
  let d = Atlas.KeySchedule.Entropy.sample 32 in Atlas.KeySchedule.EntropyFactor.constant d 0.0R;
  let one ck : Lemma (A.outer (fun _ -> 0.0R) ck == 0.0R) =
    D.expect_ext d (A.right (fun _ -> 0.0R) ck) (fun _ -> 0.0R) in
  FStar.Classical.forall_intro one;
  D.expect_ext d (A.outer (fun _ -> 0.0R)) (fun _ -> 0.0R)

let leaf (#t:Type0) (a:N.adversary) (c:A.client) (s:A.server) (out:E.result (choice t & S.slots)) :
  Lemma (P.later (test a c s) out == selected a c s out) =
  match out with | E.Win -> () | E.Normal (x,_) ->
    let st,i = x in
    if matches c s x then (
      Pick.eligible st i;
      let Some v = Pick.nominated st i in
      assert (N.nominated_keys st.world i == Some v.app);
      A.random_answer a st.world i)
    else zero ()

let challenge (#t:Type0) (a:N.adversary) (c:A.client) (s:A.server)
  (db:F.state{Log.query c (db TLS.Types.CAT).log == None /\ Log.query s (db TLS.Types.SAT).log == None})
  (code:P.program (choice t){forall ck sk. P.unread (P.keys c s ck sk) code}) :
  Lemma (let resumed = Issue.suffix code (test a c s) c s in
    let real = Loss.real_install c (Loss.real_install s resumed) db in
    let ideal = D.expect (E.run code S.step (Issue.placeholder c s db)) (selected a c s) in
    real <=. ideal /\ ideal <=. real +. Loss.cost c db +. Loss.cost s db) =
  Issue.challenge c s db code (test a c s);
  FStar.Classical.forall_intro (leaf #t a c s);
  D.expect_ext (E.run code S.step (Issue.placeholder c s db)) (P.later (test a c s)) (selected a c s)
