module TLS.HybridSODHG2Store

(* Store-level facts for the G2 hop: what a [K.set] (non-ideal) does to the
   keys and the log of a store, and Hoare-style support lemmas for runs of
   oracle code. *)

open FStar.Real
open TLS.Types
open TLS.Secrets
module L = FStar.List.Tot
module D = SSProve.Distribution
module O = SSProve.Oracle
module E = SSProve.Stopped
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module Rep = TLS.HybridSODHRep

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

(* ---------------------------------------------------------------------- *)
(* Hoare-style support lemmas.                                             *)

let rec sup_bind_inv (#a #b:Type0) (d:D.dist a) (k:a -> D.dist b) (p:b -> prop)
  : Lemma (requires D.supported (D.bind d k) p) (ensures D.supported d (fun x -> D.supported (k x) p))
  = match d with
    | D.Return _ | D.Abort -> ()
    | D.Choice l r | D.Weighted _ l r -> sup_bind_inv l k p; sup_bind_inv r k p

let rec hoare_bind (#q #a #b #s:Type0) (#r:q -> Type0)
  (c:O.code q r a) (k:a -> O.code q r b) (step:E.handler q r s) (st:s)
  (pre:E.result (a & s) -> prop) (post:E.result (b & s) -> prop)
  : Lemma (requires D.supported (E.run c step st) pre /\ (pre E.Win ==> post E.Win) /\
        (forall (v:a) (st':s). pre (E.Normal (v,st')) ==> D.supported (E.run (k v) step st') post))
      (ensures D.supported (E.run (O.bind c k) step st) post)
      (decreases c)
  = match c with
    | O.Ret _ | O.Fail -> ()
    | O.Flip cl cr | O.Choose _ cl cr ->
      hoare_bind cl k step st pre post; hoare_bind cr k step st pre post
    | O.Call x cont ->
      assert (E.run (O.bind (O.Call x cont) k) step st ==
        E.bind (step x st) (fun ys -> E.run (O.bind (cont (fst ys)) k) step (snd ys)))
        by (FStar.Tactics.trefl ());
      assert (E.run (O.Call x cont) step st ==
        E.bind (step x st) (fun ys -> E.run (cont (fst ys)) step (snd ys)))
        by (FStar.Tactics.trefl ());
      let f1 = E.finish (fun (ys:r x & s) -> E.run (cont (fst ys)) step (snd ys)) in
      let f2 = E.finish (fun (ys:r x & s) -> E.run (O.bind (cont (fst ys)) k) step (snd ys)) in
      sup_bind_inv (step x st) f1 pre;
      let per (z:E.result (r x & s))
        : Lemma (requires D.supported (f1 z) pre) (ensures D.supported (f2 z) post)
        = match z with
          | E.Win -> ()
          | E.Normal (v,st') -> hoare_bind (cont v) k step st' pre post in
      FStar.Classical.forall_intro (FStar.Classical.move_requires per);
      D.supported_mono (step x st) (fun z -> D.supported (f1 z) pre) (fun z -> D.supported (f2 z) post);
      D.supported_bind (step x st) f2 post

let rec hoare_sample (#q #a #b #s:Type0) (#r:q -> Type0)
  (d:D.dist a) (k:a -> O.code q r b) (step:E.handler q r s) (st:s) (post:E.result (b & s) -> prop)
  : Lemma (requires D.supported d (fun v -> D.supported (E.run (k v) step st) post))
      (ensures D.supported (E.run (O.bind (O.sample #q #r d) k) step st) post)
      (decreases d)
  = match d with
    | D.Return _ | D.Abort -> ()
    | D.Choice dl dr | D.Weighted _ dl dr ->
      hoare_sample dl k step st post; hoare_sample dr k step st post

let hoare_call (#q #a #s:Type0) (#r:q -> Type0)
  (x:q) (k:r x -> O.code q r a) (step:E.handler q r s) (st:s) (post:E.result (a & s) -> prop)
  : Lemma (requires D.supported (step x st) (fun z -> match z with
        | E.Win -> post E.Win
        | E.Normal (v,st') -> D.supported (E.run (k v) step st') post))
      (ensures D.supported (E.run (O.Call x k) step st) post)
  = assert (E.run (O.Call x k) step st ==
      E.bind (step x st) (fun ys -> E.run (k (fst ys)) step (snd ys)))
      by (FStar.Tactics.trefl ());
    let f = E.finish (fun (ys:r x & s) -> E.run (k (fst ys)) step (snd ys)) in
    D.supported_mono (step x st) (fun z -> match z with
        | E.Win -> post E.Win
        | E.Normal (v,st') -> D.supported (E.run (k v) step st') post)
      (fun z -> D.supported (f z) post);
    D.supported_bind (step x st) f post

let rec hoare_osample (#q #a #s:Type0) (#r:q -> Type0)
  (d:D.dist a) (step:E.handler q r s) (st:s) (post:E.result (a & s) -> prop)
  : Lemma (requires D.supported d (fun v -> post (E.Normal (v,st))))
      (ensures D.supported (E.run (O.sample #q #r d) step st) post)
      (decreases d)
  = match d with
    | D.Return _ | D.Abort -> ()
    | D.Choice dl dr | D.Weighted _ dl dr ->
      hoare_osample dl step st post; hoare_osample dr step st post

(* ---------------------------------------------------------------------- *)
(* Stores.                                                                  *)

let keys_logged (#n:name) (st:K.state n) : prop =
  forall (hd:H.raw). {:pattern (st.K.keys hd)}
    (match st.K.keys hd with
     | None -> True
     | Some s ->
       (match Log.lookup hd st.K.log.Log.entries with
        | Some e -> e.Log.target == hd /\ e.Log.value == s.K.value /\ e.Log.honest == s.K.honest
        | None -> False))

let honest_keyed (#n:name) (st:K.state n) : prop =
  forall (e:Log.entry n). {:pattern (L.mem e st.K.log.Log.entries)}
    L.mem e st.K.log.Log.entries /\ e.Log.honest ==>
    st.K.keys e.Log.source == Some ({K.value=e.Log.value; K.honest=true})

let persists (#n:name) (st st':K.state n) : prop =
  (forall (hd:H.raw). {:pattern (st'.K.keys hd)} Some? (st.K.keys hd) ==> st'.K.keys hd == st.K.keys hd) /\
  (forall (hd:H.raw). {:pattern (Log.query hd st'.K.log)}
    Some? (Log.query hd st.K.log) ==> Some? (Log.query hd st'.K.log))

let fresh_only (#n:name) (st st':K.state n) (hd:H.raw) (hon:bool) (v:secret) : prop =
  forall (o:H.raw). {:pattern (st'.K.keys o)}
    Some? (st'.K.keys o) /\ None? (st.K.keys o) ==>
    o == hd /\ st'.K.keys o == Some ({K.value=v; K.honest=hon}) /\ Log.query hd st.K.log == None

let value_fresh (#n:name) (st:K.state n) (v:secret) : prop =
  forall (e:Log.entry n). L.mem e st.K.log.Log.entries ==> e.Log.value <> v

let set_post (#n:name) (p:Log.pattern) (hd:H.raw) (hon:bool) (v:secret) (st:K.state n)
  (z:E.result (H.handle & K.state n)) : prop =
  match z with
  | E.Win -> True
  | E.Normal (_,st') ->
    persists st st' /\ fresh_only st st' hd hon v /\ Some? (Log.query hd st'.K.log) /\
    keys_logged st' /\ (honest_keyed st ==> honest_keyed st') /\
    (p == Log.R ==> (forall (o:H.raw). Some? (st'.K.keys o) /\ None? (st.K.keys o) ==> value_fresh st v))

let rec lookup_none_mem (#n:name) (hd:H.raw) (es:list (Log.entry n)) (e:Log.entry n)
  : Lemma (requires Log.lookup hd es == None /\ L.mem e es) (ensures e.Log.source <> hd)
  = match es with
    | e'::rest -> if e = e' then () else lookup_none_mem hd rest e

let rec remove_none (#n:name) (hd:H.raw) (es:list (Log.entry n))
  : Lemma (requires Log.lookup hd es == None) (ensures Log.remove hd es == es)
  = match es with [] -> () | _::rest -> remove_none hd rest

let keys_logged_none (#n:name) (st:K.state n) (hd:H.raw)
  : Lemma (requires keys_logged st /\ Log.query hd st.K.log == None) (ensures st.K.keys hd == None)
  = Log.query_none hd st.K.log;
    match st.K.keys hd with None -> () | Some _ -> ()

let commit_post (#n:name) (p:Log.pattern) (m:Log.mapping) (hd:Log.named_handle n) (hon:bool)
  (v:secret) (st:K.state n)
  : Lemma (requires keys_logged st /\ Log.query hd st.K.log == None)
      (ensures D.supported (K.commit p m hd hon v st) (set_post p hd hon v st))
  = let es = st.K.log.Log.entries in
    Log.query_none hd st.K.log;
    keys_logged_none st hd;
    remove_none hd es;
    Log.unq_records_result p m hd hon v st.K.log;
    Log.unq_entry_update p m hd hon v st.K.log;
    let used = L.mem v st.K.log.Log.mapped in
    Log.mapping_witness m (H.level hd) hon v used es;
    match Log.unq p m hd hon v st.K.log with
    | Log.Rejected | Log.Won -> ()
    | Log.Logged target log ->
      let e' : Log.entry n = {Log.source=hd; Log.target=target; Log.honest=hon; Log.value=v} in
      assert (log.Log.entries == e'::es);
      let st' = K.install st hd target hon v log in
      let lk (o:H.raw) : Lemma (requires o <> hd)
          (ensures Log.lookup o st'.K.log.Log.entries == Log.lookup o es) = () in
      let qk (o:H.raw) : Lemma (Some? (Log.query o st.K.log) ==> Some? (Log.query o st'.K.log)) =
        if o = hd then () else lk o in
      FStar.Classical.forall_intro qk;
      (match Log.find_mapping m (H.level hd) hon v used es with
       | Some old ->
         lookup_none_mem hd es old;
         assert (target == old.Log.target);
         assert (target <> hd);
         assert (st'.K.keys == st.K.keys);
         let kl (o:H.raw) : Lemma (match st'.K.keys o with
             | None -> True
             | Some s -> (match Log.lookup o st'.K.log.Log.entries with
               | Some e -> e.Log.target == o /\ e.Log.value == s.K.value /\ e.Log.honest == s.K.honest
               | None -> False))
           = match st.K.keys o with None -> () | Some _ -> lk o in
         FStar.Classical.forall_intro kl;
         let hk (e:Log.entry n) : Lemma (requires honest_keyed st /\ L.mem e st'.K.log.Log.entries /\ e.Log.honest)
             (ensures st'.K.keys e.Log.source == Some ({K.value=e.Log.value; K.honest=true}))
           = if e = e' then () else () in
         FStar.Classical.forall_intro (FStar.Classical.move_requires hk)
       | None ->
         (match Log.collision_action p (H.level hd) hon v es with
          | Log.Abort | Log.Win -> ()
          | Log.Allow ->
            assert (target == hd);
            Rep.install_ifn st hd hon v log;
            let kv (o:H.raw) : Lemma (st'.K.keys o == Rep.ifv st.K.keys hd hon v o) = () in
            FStar.Classical.forall_intro kv;
            let kl (o:H.raw) : Lemma (match st'.K.keys o with
                | None -> True
                | Some s -> (match Log.lookup o st'.K.log.Log.entries with
                  | Some e -> e.Log.target == o /\ e.Log.value == s.K.value /\ e.Log.honest == s.K.honest
                  | None -> False))
              = if o = hd then () else (match st.K.keys o with None -> () | Some _ -> lk o) in
            FStar.Classical.forall_intro kl;
            let hk (e:Log.entry n) : Lemma (requires honest_keyed st /\ L.mem e st'.K.log.Log.entries /\ e.Log.honest)
                (ensures st'.K.keys e.Log.source == Some ({K.value=e.Log.value; K.honest=true}))
              = if e = e' then () else lookup_none_mem hd es e in
            FStar.Classical.forall_intro (FStar.Classical.move_requires hk);
            let rf (e:Log.entry n) : Lemma (requires p == Log.R /\ L.mem e es /\ e.Log.value == v) (ensures False)
              = Log.collision_action_complete p (H.level hd) hon v es e in
            FStar.Classical.forall_intro (FStar.Classical.move_requires rf)))

let set_support (#n:name) (p:Log.pattern) (m:Log.mapping) (level:option nat) (hd:H.handle)
  (hon:bool) (k:K.tagged) (st:K.state n)
  : Lemma (requires keys_logged st)
      (ensures D.supported (K.set false p m level hd hon k st) (set_post p hd hon k.K.value st))
  = if H.name_of hd <> n || not (K.acceptable hd k) ||
       (match level with | None -> false | Some l -> H.level hd <> l)
    then ()
    else match Log.query hd st.K.log with
      | Some _ -> ()
      | None -> commit_post p m hd hon k.K.value st

