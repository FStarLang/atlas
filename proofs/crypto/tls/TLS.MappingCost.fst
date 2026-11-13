module TLS.MappingCost

open TLS.Types
module H = TLS.Handles
module Core = TLS.Core
module Check = TLS.Check
module Mapping = TLS.Mapping
module O = SSProve.Oracle
module E = SSProve.Stopped
module Q = SSProve.QueryBound
module Context = SSProve.Context

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let binder (parse:Check.transcript) (parent:H.handle) (args:bytes)
  : Lemma (Q.bounded (Check.check_binder parse parent args) 1)
  = match Check.early_secret parent,parse.binder args with
    | Some root,Some (prefix,binder) ->
      Q.call #Core.request #unit #Core.response (Core.GetOutput (Check.binder_handle root prefix))
        (fun (stored,_) -> if stored.value = binder then O.Ret () else O.Fail) 0
    | _ -> ()

let authenticate (parse:Check.transcript) (parent:H.handle) (args:bytes)
  : Lemma (Q.bounded (Check.authenticate parse parent args) 1)
  = match parse.mode args with
    | Some Check.WithPSK -> if Check.uses_psk parent then binder parse parent args
    | Some (Check.WithoutPSK _) | None -> ()

let check (parse:Check.transcript) (n:name) (parent:H.handle) (resuming:bool) (args:bytes)
  : Lemma (Q.bounded (Check.check parse n parent resuming args) 1)
  = if n = BIND then ()
    else if not (Check.separation n) then ()
    else if Check.early n then authenticate parse parent args
    else match Check.dh_handle parent,parse.shares args with
      | Some expected,Some actual -> if actual = expected then authenticate parse parent args
      | _ -> ()

let front (parse:Check.transcript) (request:Core.request)
  : Lemma (Q.bounded (Check.front parse request) 2)
  = match request with
    | Core.Expand n parent resuming args ->
      check parse n parent resuming args;
      Q.invoke #Core.request #Core.response (Core.Expand n parent resuming args);
      Q.bind #Core.request #unit #H.handle #Core.response (Check.check parse n parent resuming args)
        (fun _ -> O.invoke (Core.Expand n parent resuming args)) 1 1
    | _ ->
      Q.invoke #Core.request #Core.response request;
      Q.monotone (O.invoke #Core.request #Core.response request) 1 2

let remember (m:Mapping.table) (original canonical:H.handle)
  : Lemma (Q.bounded (Mapping.remember m original canonical) 0)
  = if H.name_of original = H.name_of canonical then () else ()

let implementation (max_level:nat) (request:Core.request) (m:Mapping.table)
  : Lemma (Q.bounded (Mapping.implementation max_level request m) 1)
  = match request with
    | Core.Register id a honest key ->
      FStar.Classical.forall_intro (fun canonical -> remember m (H.ApplicationPSK id a) canonical);
      Q.call #Core.request #(E.result (H.handle & Mapping.table)) #Core.response
        (Core.Register id a honest key) (fun canonical -> Mapping.remember m (H.ApplicationPSK id a) canonical) 0
    | Core.Generate group ->
      Q.call #Core.request #(E.result (nat & Mapping.table)) #Core.response
        (Core.Generate group) (fun share -> O.Ret (E.Normal (share,m))) 0
    | Core.Combine x y ->
      let original = H.dh_handle x y in
      FStar.Classical.forall_intro (fun canonical -> remember m original canonical);
      Q.call #Core.request #(E.result (H.handle & Mapping.table)) #Core.response
        (Core.Combine x y)
        (fun canonical -> match m original with
          | None -> Mapping.remember m original canonical
          | Some _ -> O.Ret (E.Normal (original,m))) 0
    | Core.Extract n left right ->
      let original = H.Extract n left right in
      if not (H.valid original) || H.level original > max_level then ()
      else (match m left,m right with
        | Some left',Some right' ->
          FStar.Classical.forall_intro (fun canonical -> remember m original canonical);
          Q.call #Core.request #(E.result (H.handle & Mapping.table)) #Core.response
            (Core.Extract n left' right') (fun canonical -> Mapping.remember m original canonical) 0
        | _ -> ())
    | Core.Expand n parent resuming args ->
      (match Core.label n resuming with
       | None -> ()
       | Some label ->
         let original = H.Expand n label parent args in
         if not (H.valid original) || H.level original > max_level then ()
         else match m parent with
           | None -> ()
           | Some parent' ->
             FStar.Classical.forall_intro (fun canonical -> remember m original canonical);
             Q.call #Core.request #(E.result (H.handle & Mapping.table)) #Core.response
               (Core.Expand n parent' resuming args) (fun canonical -> Mapping.remember m original canonical) 0)
    | Core.GetOutput h ->
      match m h with
      | None -> ()
      | Some canonical ->
        Q.call #Core.request #(E.result ((TLS.Store.tagged & bool) & Mapping.table)) #Core.response
          (Core.GetOutput canonical) (fun value -> O.Ret (E.Normal (value,m))) 0

let checked (#a:Type0) (parse:Check.transcript) (program:O.code Core.request Core.response a) (budget:nat)
  : Lemma
      (requires Q.bounded program budget)
      (ensures Q.bounded (O.link program (Check.front parse)) (2*budget))
  = FStar.Classical.forall_intro (front parse);
    Q.link program (Check.front parse) budget 2

let mapped (parse:Check.transcript) (max_level:nat)
  (program:O.code Core.request Core.response bool) (budget:nat) (on_win:bool)
  : Lemma
      (requires Q.bounded program budget)
      (ensures Q.bounded (Mapping.adversary parse max_level program on_win) (2*budget))
  = checked parse program budget;
    FStar.Classical.forall_intro (fun request ->
      FStar.Classical.forall_intro (implementation max_level request));
    Q.reduce (O.link program (Check.front parse)) (Mapping.implementation max_level) (2*budget) 1 Mapping.initial;
    FStar.Classical.forall_intro (fun (outcome:E.result (bool & Mapping.table)) ->
      Q.ret #Core.request #bool #Core.response (E.resolve on_win outcome) 0);
    Q.bind #Core.request #(E.result (bool & Mapping.table)) #bool #Core.response
      (Context.reduce (O.link program (Check.front parse)) (Mapping.implementation max_level) Mapping.initial)
      (fun outcome -> O.Ret (E.resolve on_win outcome)) (2*budget) 0
