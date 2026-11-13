module TLS.NoWins

open TLS.Types
open TLS.Secrets
module H = TLS.Handles
module K = TLS.Store
module Log = TLS.Log
module B = TLS.Components
module C = TLS.Crypto
module Core = TLS.Core
module D = SSProve.Distribution
module E = SSProve.Stopped
module O = SSProve.Oracle
module NoWin = SSProve.NoWin
module L = FStar.List.Tot

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let rec action (#n:name) (pattern:Log.pattern) (level:nat) (honest:bool) (value:secret) (entries:list (Log.entry n))
  : Lemma
      (requires pattern <> Log.R)
      (ensures Log.collision_action pattern level honest value entries <> Log.Win)
  = match entries with
    | [] -> ()
    | _::rest -> action pattern level honest value rest

let unq (#n:name) (pattern:Log.pattern) (mapping:Log.mapping) (h:Log.named_handle n)
  (honest:bool) (value:secret) (s:Log.log n)
  : Lemma
      (requires pattern <> Log.R)
      (ensures Log.unq pattern mapping h honest value s <> Log.Won)
  = action pattern (H.level h) honest value s.entries;
    match Log.find_mapping mapping (H.level h) honest value (L.mem value s.mapped) s.entries with
    | Some _ -> ()
    | None -> (match Log.collision_action pattern (H.level h) honest value s.entries with
      | Log.Allow | Log.Abort | Log.Win -> ())

let commit (#n:name) (pattern:Log.pattern) (mapping:Log.mapping) (h:Log.named_handle n)
  (honest:bool) (value:secret) (s:K.state n)
  : Lemma
      (requires pattern <> Log.R)
      (ensures D.supported (K.commit pattern mapping h honest value s) (fun x -> not (E.Win? x)))
  = unq pattern mapping h honest value s.log;
    match Log.unq pattern mapping h honest value s.log with
    | Log.Rejected | Log.Won | Log.Logged _ _ -> ()

let set (#n:name) (ideal:bool) (pattern:Log.pattern) (mapping:Log.mapping) (level:option nat)
  (h:H.handle) (honest:bool) (key:K.tagged) (s:K.state n)
  : Lemma
      (requires pattern <> Log.R)
      (ensures D.supported (K.set ideal pattern mapping level h honest key s) (fun x -> not (E.Win? x)))
  = if H.name_of h <> n || not (K.acceptable h key) ||
       (match level with | None -> false | Some l -> H.level h <> l) then ()
    else match Log.query h s.log with
    | Some _ -> ()
    | None ->
      if ideal && honest then (
        K.set_fresh ideal pattern mapping level h honest key s;
        FStar.Classical.forall_intro (fun fresh -> commit pattern mapping h honest fresh s);
        D.supported_all (uniform (L.length key.value)) (fun fresh ->
          D.supported (K.commit pattern mapping h honest fresh s) (fun x -> not (E.Win? x)));
        D.supported_bind (uniform (L.length key.value)) (fun fresh -> K.commit pattern mapping h honest fresh s)
          (fun x -> not (E.Win? x))
      ) else commit pattern mapping h honest key.value s

let step (p:C.primitives) (policy:B.policy) (q:B.request) (s:B.state)
  : Lemma
      (requires forall n. policy.pattern n <> Log.R)
      (ensures D.supported (B.step p policy q s) (fun x -> not (E.Win? x)))
  = match q with
    | B.Set n level h honest key ->
      set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n);
      let d = K.set (policy.ideal n (H.level h)) (policy.pattern n) (policy.mapping n) level h honest key (s.stores n) in
      D.supported_mono d (fun x -> not (E.Win? x)) (fun x -> not (E.Win? (B.lift_store s n x)));
      D.supported_map d (B.lift_store s n) (fun x -> not (E.Win? x));
      B.set_step p policy n level h honest key s;
      D.supported_mono (B.step p policy q s)
        (fun (x:E.result (H.handle & B.state)) -> not (E.Win? x))
        (fun (x:E.result (B.response q & B.state)) -> not (E.Win? x))
    | B.Unique n h honest value ->
      unq (policy.pattern n) (policy.mapping n) h honest value (s.stores n).log;
      (match Log.unq (policy.pattern n) (policy.mapping n) h honest value (s.stores n).log with
       | Log.Rejected | Log.Won | Log.Logged _ _ -> ())
    | B.Get n h ->
      D.supported_all (K.get h (s.stores n)) (fun value -> not (E.Win? (E.Normal (value,s))));
      D.supported_map (K.get h (s.stores n)) (fun value -> E.Normal (value,s)) (fun x -> not (E.Win? x))
    | B.Eval input ->
      if policy.reject_collision (C.kind_of input) && C.collision input (C.evaluate p input) s.crypto then () else ()
    | B.QueryLog _ _ | B.ReadExponent _ | B.WriteExponent _ _ -> ()

let core_probability (p:C.primitives) (policy:B.policy) (dh:Core.dh) (randomize:bool) (limit:nat)
  (adversary:O.code Core.request Core.response bool) (left right:bool)
  : Lemma
      (requires forall n. policy.pattern n <> Log.R)
      (ensures D.probability (Core.observe p dh policy randomize limit adversary left) (fun b -> b) ==
        D.probability (Core.observe p dh policy randomize limit adversary right) (fun b -> b))
  = NoWin.probability (O.link adversary (Core.implementation dh randomize limit)) (B.step p policy)
      (fun q state -> step p policy q state) B.initial left right
