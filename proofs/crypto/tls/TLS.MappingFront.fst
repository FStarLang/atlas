module TLS.MappingFront

open TLS.Types
module H = TLS.Handles
module K = TLS.Store
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module Check = TLS.Check
module Map = TLS.Mapping
module History = TLS.MappingEndpointHistory
module Read = TLS.MappingRead
module Evidence = TLS.MappingEvidence
module Checked = TLS.MappingCheckedSeparation
module O = SSProve.Oracle
module E = SSProve.Stopped
module D = SSProve.Distribution
module Context = SSProve.Context
module Hoare = SSProve.Hoare
module Prefix = SSProve.HoarePrefix

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

unfold let handler (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) =
  Context.interpret (Map.implementation original_limit) (History.core_step p dh limit)

let binder_value (parse:Check.transcript) (m:Map.table) (s:B.state) (parent:H.handle) (args:bytes)
  (root:TLS.Log.named_handle ES) (prefix:bytes) (expected:TLS.Secrets.secret) (answer:K.tagged & bool)
  : Lemma
      (requires Check.early_secret parent == Some root /\ parse.binder args == Some (prefix,expected) /\
        Read.value (Check.binder_handle root prefix) m s answer /\ (fst answer).K.value == expected)
      (ensures Checked.binder_check parse m s parent args)
  = match m (Check.binder_handle root prefix) with
    | None -> ()
    | Some target ->
      (match (s.stores BINDER).keys target with | None | Some _ -> ())

let binder_program (root:option (h:H.handle{H.name_of h == ES}))
  (parsed:option (bytes & TLS.Secrets.secret)) : O.code Core.request Core.response unit =
  match root,parsed with
  | Some root,Some (prefix,expected) ->
    O.Call (Core.GetOutput (Check.binder_handle root prefix)) (fun (stored,_) ->
      if stored.K.value = expected then O.Ret () else O.Fail)
  | _ -> O.Fail

let binder (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (parent:H.handle) (args:bytes) (m:Map.table) (s:B.state)
  : Lemma
      (Hoare.wp (Check.check_binder parse parent args) (handler p dh original_limit limit)
        (fun _ next -> next == (m,s) /\ Checked.binder_check parse m s parent args) (m,s))
  = match Check.early_secret parent with
    | None -> ()
    | Some root -> (match parse.binder args with
    | None -> ()
    | Some (prefix,expected) ->
      Read.supported p dh original_limit limit (Check.binder_handle root prefix) m s;
      assert (Check.check_binder parse parent args ==
        binder_program (Check.early_secret parent) (parse.binder args)) by (FStar.Tactics.trefl ());
      assert (binder_program (Check.early_secret parent) (parse.binder args) ==
        binder_program (Some root) (Some (prefix,expected)));
      assert (binder_program (Some root) (Some (prefix,expected)) ==
        O.Call #Core.request #Core.response #unit (Core.GetOutput (Check.binder_handle root prefix))
          (fun (stored,_) -> if stored.K.value = expected then O.Ret () else O.Fail)) by (FStar.Tactics.trefl ());
      Hoare.call_rule #Core.request #unit #(Map.table & B.state) #Core.response
        (Core.GetOutput (Check.binder_handle root prefix))
        (fun (stored,_) -> if stored.K.value = expected then O.Ret () else O.Fail)
        (handler p dh original_limit limit)
        (fun answer next -> next == (m,s) /\ Read.value (Check.binder_handle root prefix) m s answer)
        (fun _ next -> next == (m,s) /\ Checked.binder_check parse m s parent args)
        (fun answer next ->
          let stored,_ = answer in
          if stored.K.value = expected then binder_value parse m s parent args root prefix expected answer) (m,s))

let authenticate (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (parent:H.handle) (args:bytes) (m:Map.table) (s:B.state)
  : Lemma
      (Hoare.wp (Check.authenticate parse parent args) (handler p dh original_limit limit)
        (fun _ next -> next == (m,s) /\ Checked.root_check parse m s parent args) (m,s))
  = match parse.mode args with
    | Some Check.WithPSK ->
      if Check.uses_psk parent then (
        binder p dh original_limit limit parse parent args m s;
        Hoare.consequence (Check.check_binder parse parent args) (handler p dh original_limit limit)
          (fun _ next -> next == (m,s) /\ Checked.binder_check parse m s parent args)
          (fun _ next -> next == (m,s) /\ Checked.root_check parse m s parent args) (m,s))
    | Some (Check.WithoutPSK _) | None -> ()

let check (p:C.primitives) (dh:Core.dh) (original_limit limit:nat) (parse:Check.transcript)
  (n:name) (parent:H.handle) (resuming:bool) (args:bytes) (m:Map.table) (s:B.state)
  : Lemma
      (Hoare.wp (Check.check parse n parent resuming args) (handler p dh original_limit limit)
        (fun _ next -> next == (m,s) /\ Evidence.approved parse m s (Core.Expand n parent resuming args)) (m,s))
  = if n = BIND then ()
    else if not (Check.separation n) then ()
    else if Check.early n then (
      authenticate p dh original_limit limit parse parent args m s;
      Hoare.consequence (Check.authenticate parse parent args) (handler p dh original_limit limit)
        (fun _ next -> next == (m,s) /\ Checked.root_check parse m s parent args)
        (fun _ next -> next == (m,s) /\ Evidence.approved parse m s (Core.Expand n parent resuming args)) (m,s)
    ) else
      match Check.dh_handle parent,parse.shares args with
      | Some expected,Some actual ->
        if actual = expected then (
          authenticate p dh original_limit limit parse parent args m s;
          Hoare.consequence (Check.authenticate parse parent args) (handler p dh original_limit limit)
            (fun _ next -> next == (m,s) /\ Checked.root_check parse m s parent args)
            (fun _ next -> next == (m,s) /\ Evidence.approved parse m s (Core.Expand n parent resuming args)) (m,s)
        )
      | _ -> ()
