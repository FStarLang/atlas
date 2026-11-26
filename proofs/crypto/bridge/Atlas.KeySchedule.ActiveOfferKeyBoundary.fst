module Atlas.KeySchedule.ActiveOfferKeyBoundary

module A = Atlas.KeySchedule.ActiveSharedOffer
module R = Atlas.KeySchedule.ActiveOfferRefresh
module St = Atlas.KeySchedule.ActiveOfferRefreshStamp
module Commit = Atlas.KeySchedule.ActiveOfferRefreshCommit
module Route = Atlas.KeySchedule.ActiveOfferBoundaryRoute
module H = Atlas.KeySchedule.ActivePairHelloGame
module Init = Atlas.KeySchedule.ActiveClientStart
module X = Atlas.KeySchedule.X25519
module DH = Atlas.KeySchedule.DH
module Keys = Atlas.KeySchedule.ActivePairHandshakeKeys
module Sch = Atlas.KeySchedule.NoPSKExecution
module Enc = Atlas.KeySchedule.Encoding
module Mat = Atlas.KeySchedule.Derivations
module Plan = Atlas.KeySchedule.Plan
module Ex = Atlas.KeySchedule.DHExecution
module Step = Atlas.KeySchedule.ActiveFocusedDH
module B = TLS13.Bytes
module DB = TLS.Components
module E = SSProve.Stopped
module D = SSProve.Distribution
open FStar.Real

let keys client blank b k a d f (pr:TLS.Crypto.primitives) (x:X.functions{X.realizes x}) parse
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (prior:A.path) (plan:R.plan) (v:B.bytes_of_len 128)
  (next:Route.after) miss (test:E.result (bool & DB.state) -> Tot real) :
  Lemma (let path:R.path = prior,R.Attempt plan (Some v) in let _,seed,_ = Init.unpack (fst prior) in
    match seed,St.projection client blank x DB.initial () path with | Some sk,E.Normal (out,store) ->
      R.select client d f (snd (fst (fst out))) == Some plan /\ plan.peer == x.public sk ==>
      (match snd (fst out) with | Some {H.issued=Some (y,raw)} ->
        let tr = Enc.from_bytes raw in let u = DH.encode plan.peer in let nodes = Sch.make_nodes u y tr tr in
        let m = Mat.no_psk pr (DH.shared x (DH.encode sk) y) tr tr in let ck,sk' = Keys.answers nodes m in
        let post = Plan.finish pr (Ex.combined x sk (H.exponent v)) (Sch.handshake_witnesses nodes m) in
        Sch.compatible parse u y tr tr ==>
        D.expect (E.run (Route.route client blank b k a d f next miss out) (Step.step pr x parse) store) test ==
        D.expect (E.run (Route.resume client blank b k a next miss out (Some (ck,sk'))) (Step.step pr x parse) post) test
      | _ -> True)
    | _ -> True) =
  let _,seed,_ = Init.unpack (fst prior) in match seed with | None -> () | Some sk ->
  let seed' = H.exponent v in let y = DH.encode (x.public seed') in
  let receipt = H.finish plan.build (H.probe x plan.peer) plan.room plan.cap plan.ticks (FStar.Seq.slice v 0 32) y in
  let public = A.report client blank (snd prior) in let out:St.output = ((public,Some receipt),Some true) in
  let store = Ex.written x seed' (Ex.written x sk DB.initial) in
  assert (St.projection client blank x DB.initial () (prior,R.Attempt plan (Some v)) == E.Normal (out,store));
  match receipt.issued with | None -> () | Some (pk,raw) ->
    assert (pk == y);
    let u = DH.encode (x.public sk) in let tr = Enc.from_bytes raw in
    if R.select client d f (snd public) == Some plan /\ plan.peer == x.public sk /\ Sch.compatible parse u y tr tr then (
      let go = Route.resume client blank b k a next miss out in
      assert (Route.route client blank b k a d f next miss out == Keys.route u receipt (Route.ready go) (go None));
      Keys.route_real pr x parse sk seed' receipt (Route.ready go) (go None) test)

module Max = TLS13.Impl.ConnectionState.Bounds
module Prim = Atlas.KeySchedule.Primitives
module Tr = Atlas.KeySchedule.Transcript
module J = Atlas.KeySchedule.ActivePairOfferJournal
module N = Atlas.KeySchedule.ActiveHandshake
module Reach = TLS13.Spec.StateMachine.Reachability
module Schedule = Atlas.KeySchedule.ActiveOfferSchedule
module Bind = Atlas.KeySchedule.ActiveAppPlanBind

let native_keys client blank b k a d f (pr:TLS.Crypto.primitives{Prim.agrees Max.max_transcript_len pr})
  (x:X.functions{X.realizes x}) (parse:TLS.Check.transcript{Tr.agrees Max.max_transcript_len parse})
  (_:unit{not TLS13.KEX.client_offers_hybrid}) (prior:A.path)
  (sk:TLS13.Crypto.Spec.x25519_private{let _,key,_ = Init.unpack (fst prior) in key == Some sk})
  (p:R.plan{R.select client d f (snd (A.report client blank (snd prior))) == Some p /\ p.peer == x.public sk})
  (v:B.bytes_of_len 128) (next:Route.after) miss (test:E.result (bool & DB.state) -> Tot real) :
  Lemma (requires (match snd (snd prior) with | J.Guess st (Some (N.Drive sid _ _)) _ ->
    (match st.world.at sid with | Some cell -> Reach.connection_state_consistent cell.local.conn | _ -> False) | _ -> False))
    (ensures (let path:R.path = prior,R.Attempt p (Some v) in let ending = St.projection client blank x DB.initial () path in
      let y = DH.encode (x.public (H.exponent v)) in let receipt = H.finish p.build (H.probe x p.peer) p.room p.cap p.ticks
        (FStar.Seq.slice v 0 32) y in
      match receipt.issued with | None -> True | Some (_,raw) ->
        let stamp:St.output = ((A.report client blank (snd prior),Some receipt),Some true) in
        let shared = x.shared sk (x.public (H.exponent v)) in Some? shared /\
        (let tr = Enc.from_bytes raw in let nodes = Sch.make_nodes (DH.encode p.peer) y tr tr in
         let m = Mat.atlas (Some?.v shared) raw raw in let ck,ks = Keys.answers nodes m in
         let db = Plan.finish pr (Ex.combined x sk (H.exponent v)) (Sch.handshake_witnesses nodes m) in
         let step = Step.step pr x parse in
         Bind.scored (Route.route client blank b k a d f next miss) step test ending ==
         D.expect (E.run (Route.resume client blank b k a next miss stamp (Some (ck,ks))) step db) test))) =
  let path:R.path = prior,R.Attempt p (Some v) in let seed = H.exponent v in let y = DH.encode (x.public seed) in
  let receipt = H.finish p.build (H.probe x p.peer) p.room p.cap p.ticks (FStar.Seq.slice v 0 32) y in
  let stamp:St.output = ((A.report client blank (snd prior),Some receipt),Some true) in
  assert (St.projection client blank x DB.initial () path == E.Normal (stamp,Ex.written x seed (Ex.written x sk DB.initial)));
  Schedule.authorized client blank d f x parse () prior p v sk;
  keys client blank b k a d f pr x parse () prior p v next miss test;
  match receipt.issued with | None -> () | Some (pk,raw) ->
    assert (pk == y);
    DH.honest_shared x sk seed;
    Mat.correspondence Max.max_transcript_len pr (Some?.v (x.shared sk (x.public seed))) raw raw
