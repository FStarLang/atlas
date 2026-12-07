module Atlas.KeySchedule.HybridKEX

(* Total proof-side realizations of the X25519MLKEM768 key agreement of
   [TLS13.Crypto.Hybrid.Spec].  Core's [dh] interface is total, while the
   specification is ghost; as for X25519, a finite table bridges the two. *)

module B = TLS13.Bytes
module H = TLS13.Crypto.Hybrid.Spec

type client_private = B.bytes_of_len 96
type server_private = B.bytes_of_len 64
type client_share = B.bytes_of_len 1216
type server_share = B.bytes_of_len 1120
type shared_secret = B.bytes_of_len 64

noeq type functions = {
  client_public:client_private -> client_share;
  respond:server_private -> client_share -> option server_share;
  server_shared:server_private -> client_share -> option shared_secret;
  client_shared:client_private -> server_share -> option shared_secret
}

let realizes (f:functions) : prop =
  (forall sk. f.client_public sk == H.x25519mlkem768_client_public sk) /\
  (forall sk cs. f.respond sk cs == H.x25519mlkem768_server_share sk cs) /\
  (forall sk cs. f.server_shared sk cs == H.x25519mlkem768_server_shared sk cs) /\
  (forall sk ss. f.client_shared sk ss == H.x25519mlkem768_client_shared sk ss)

val concrete : unit -> GTot (f:functions{realizes f})

(* Honest agreement: when the ML-KEM noise is small, an honest client
   accepts the honest server's response and both compute the same secret. *)
val agrees (f:functions{realizes f}) (client:client_private) (server:server_private)
  : Lemma
      (requires H.mlkem768_correct_coins (H.client_d client) (H.client_z client) (H.server_m server))
      (ensures
        (match f.respond server (f.client_public client) with
         | None -> False
         | Some response -> f.client_shared client response == f.server_shared server (f.client_public client)))
