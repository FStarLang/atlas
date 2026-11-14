module TLS13.Impl.Server.LocalTrace

module B = TLS13.Bytes
module CS = TLS13.Spec.StateMachine
module ST = TLS13.Impl.Server.Types
module L = FStar.List.Tot
module LP = FStar.List.Tot.Properties

#set-options "--z3rlimit 10 --fuel 2 --ifuel 1"

let single identity secret s =
  LP.append_l_nil s.entropy

let rec append identity secret before middle after left right =
  match left with
  | [] -> ()
  | s::rest ->
    append identity secret s.after middle after rest right;
    LP.append_assoc s.entropy (draws rest) (draws right);
    LP.append_length left right
