module Atlas.KeySchedule.HybridKEX

module B = TLS13.Bytes
module H = TLS13.Crypto.Hybrid.Spec
module E = Atlas.KeySchedule.Encoding
module F = Atlas.KeySchedule.Finite

#set-options "--fuel 2 --ifuel 1 --z3rlimit 10"

let concrete () =
  let client_public = F.tabulate 96
    (fun sk -> H.x25519mlkem768_client_public (E.to_bytes sk)) (B.zeros 1216) in
  let respond = F.tabulate2 64 1216
    (fun sk cs -> H.x25519mlkem768_server_share (E.to_bytes sk) (E.to_bytes cs)) None in
  let server_shared = F.tabulate2 64 1216
    (fun sk cs -> H.x25519mlkem768_server_shared (E.to_bytes sk) (E.to_bytes cs)) None in
  let client_shared = F.tabulate2 96 1120
    (fun sk ss -> H.x25519mlkem768_client_shared (E.to_bytes sk) (E.to_bytes ss)) None in
  let f = {
    client_public=(fun sk -> client_public (E.from_bytes sk));
    respond=(fun sk cs -> respond (E.from_bytes sk) (E.from_bytes cs));
    server_shared=(fun sk cs -> server_shared (E.from_bytes sk) (E.from_bytes cs));
    client_shared=(fun sk ss -> client_shared (E.from_bytes sk) (E.from_bytes ss))
  } in
  let public_law (sk:client_private) : Lemma
      (f.client_public sk == H.x25519mlkem768_client_public sk) =
    E.bytes_inverse sk in
  let share_law (sk:server_private) (cs:client_share) : Lemma
      (f.respond sk cs == H.x25519mlkem768_server_share sk cs /\
       f.server_shared sk cs == H.x25519mlkem768_server_shared sk cs) =
    E.bytes_inverse sk;
    E.bytes_inverse cs in
  let client_law (sk:client_private) (ss:server_share) : Lemma
      (f.client_shared sk ss == H.x25519mlkem768_client_shared sk ss) =
    E.bytes_inverse sk;
    E.bytes_inverse ss in
  FStar.Classical.forall_intro public_law;
  FStar.Classical.forall_intro (fun sk -> FStar.Classical.forall_intro (share_law sk));
  FStar.Classical.forall_intro (fun sk -> FStar.Classical.forall_intro (client_law sk));
  f

let agrees f client server =
  H.lemma_x25519mlkem768_agreement client server
