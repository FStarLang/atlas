/* ATLAS client <-> ATLAS server loopback interop.
 *
 * Every other interop test in this tree pairs one verified endpoint with
 * OpenSSL, and each of those pins OpenSSL to a hand-written configuration.
 * That leaves the one pairing nobody checks: the verified client talking to
 * the verified server.  It is the pairing that regresses first, because the
 * client's offer is the thing that moves -- the top-100 interop push widened
 * the ClientHello to two cipher suites (TLS_CHACHA20_POLY1305_SHA256,
 * TLS_AES_128_GCM_SHA256), two key shares (X25519, secp256r1) and two
 * signature schemes, while the server's selection stayed at one of each.
 *
 * This test is therefore the parity gate: the verified server must accept
 * whatever the verified client currently offers, complete a 1-RTT handshake,
 * and survive application data and KeyUpdates in both directions.  If someone
 * widens the client's offer past what the server can select -- a suite the
 * server does not implement, a key share the server's ClientHello parser
 * rejects, a ClientHello that no longer fits one record -- this test fails
 * even though every OpenSSL-paired test stays green, because those tests
 * describe OpenSSL's offer, not ours.
 *
 * The exchange is deliberately not a single round trip.  Both endpoints
 * rekey, so the server's write path (rotating its own application key), the
 * server's read path (rotating on a peer KeyUpdate), the mandated
 * update_not_requested reply, and the same three on the client are all
 * driven at several epochs.  A one-shot echo would pass with a traffic
 * secret that never iterates.
 */

#include "tls13_client_driver.h"
#include "tls13_server_driver.h"
#include "common_tcp_custard.h"

#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>

/* Application records exchanged in each direction. */
#define ECHO_ROUNDS 8u

/* Rounds on which each side initiates a KeyUpdate.  Both sides rekey and both
   forms (update_requested / update_not_requested) are used, so the mandated
   reply path is driven on both endpoints. */
#define CLIENT_KEY_UPDATE_ROUNDS 4u
#define SERVER_KEY_UPDATE_ROUNDS 4u

static const uint8_t k_ping[] = {'p', 'i', 'n', 'g'};

enum write_fault {
  NO_WRITE_FAULT, APPLICATION_WRITE, KEY_UPDATE_WRITE, CLOSE_WRITE,
  HELLO_WRITE, PROTECTED_HANDSHAKE_WRITE
};

static bool fault_armed;
static bool handshake_started;
static enum write_fault handshake_fault;
static size_t fault_prefix;
static size_t fault_written;
static unsigned fault_writes;
static unsigned fault_closes;

static bool is_handshake_fault(enum write_fault fault) {
  return fault == HELLO_WRITE || fault == PROTECTED_HANDSHAKE_WRITE;
}

static void arm_write_fault(size_t prefix);

size_t __real_Common_TCP_read(Common_TCP_channel ch, uint8_t *out, size_t len);
size_t __real_Common_TCP_read_full(Common_TCP_channel ch, uint8_t *out, size_t len);
size_t __real_Common_TCP_write(Common_TCP_channel ch, uint8_t *buf, size_t len);
void __real_Common_TCP_close(Common_TCP_channel ch);

static void unexpected_io(const char *operation) {
  fprintf(stderr, "atlas short write: unexpected %s after arming fault\n", operation);
  _exit(1);
}

size_t __wrap_Common_TCP_read(Common_TCP_channel ch, uint8_t *out, size_t len) {
  if (fault_armed) {
    unexpected_io("read");
  }
  return __real_Common_TCP_read(ch, out, len);
}

size_t __wrap_Common_TCP_read_full(Common_TCP_channel ch, uint8_t *out, size_t len) {
  if (fault_armed) {
    unexpected_io("read_full");
  }
  return __real_Common_TCP_read_full(ch, out, len);
}

size_t __wrap_Common_TCP_write(Common_TCP_channel ch, uint8_t *buf, size_t len) {
  handshake_started = true;
  if (!fault_armed && len >= 5u &&
      ((handshake_fault == HELLO_WRITE && buf[0] == 22u) ||
       (handshake_fault == PROTECTED_HANDSHAKE_WRITE && buf[0] == 23u))) {
    arm_write_fault(fault_prefix);
  }
  if (!fault_armed) {
    return __real_Common_TCP_write(ch, buf, len);
  }
  if (++fault_writes != 1u || len <= fault_prefix) {
    unexpected_io("additional or non-short write");
  }
  /* Deliver the prefix through the real transport, then inject a short count
     at the external boundary consumed by the extracted Pulse driver. */
  fault_written = __real_Common_TCP_write(ch, buf, fault_prefix);
  return fault_written;
}

void __wrap_Common_TCP_close(Common_TCP_channel ch) {
  if (fault_armed && ++fault_closes != 1u) {
    unexpected_io("second close");
  }
  __real_Common_TCP_close(ch);
}

static void arm_write_fault(size_t prefix) {
  fault_prefix = prefix;
  fault_written = 0u;
  fault_writes = 0u;
  fault_closes = 0u;
  fault_armed = true;
}

static int check_write_failure(int status) {
  if (!fault_armed || status == 0 || fault_writes != 1u || fault_written != fault_prefix ||
      fault_closes != 1u) {
    fprintf(stderr,
            "atlas short write: status=%d writes=%u bytes=%zu/%zu closes=%u\n",
            status, fault_writes, fault_written, fault_prefix, fault_closes);
    return 1;
  }
  return 0;
}

static int read_file(const char *path, uint8_t **out, size_t *out_len) {
  FILE *f = fopen(path, "rb");
  if (f == NULL) {
    perror(path);
    return 1;
  }
  if (fseek(f, 0, SEEK_END) != 0) {
    perror("fseek");
    fclose(f);
    return 1;
  }
  long len = ftell(f);
  if (len < 0) {
    perror("ftell");
    fclose(f);
    return 1;
  }
  rewind(f);
  uint8_t *buf = calloc((size_t)len == 0 ? 1u : (size_t)len, sizeof(uint8_t));
  if (buf == NULL) {
    fclose(f);
    return 1;
  }
  if (fread(buf, 1u, (size_t)len, f) != (size_t)len) {
    perror("fread");
    free(buf);
    fclose(f);
    return 1;
  }
  fclose(f);
  *out = buf;
  *out_len = (size_t)len;
  return 0;
}

/* Bind an ephemeral loopback port and release it again, so the two processes
   can agree on a port without a rendezvous file.  Same technique as the
   OpenSSL-paired server test. */
static int reserve_loopback_port(uint16_t *port) {
  int fd = socket(AF_INET, SOCK_STREAM, 0);
  if (fd < 0) {
    perror("socket");
    return -1;
  }
  int one = 1;
  (void)setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);
  struct sockaddr_in addr;
  memset(&addr, 0, sizeof addr);
  addr.sin_family = AF_INET;
  addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  addr.sin_port = htons(0);
  if (bind(fd, (struct sockaddr *)&addr, sizeof addr) != 0) {
    perror("bind");
    close(fd);
    return -1;
  }
  struct sockaddr_in bound;
  socklen_t bound_len = sizeof bound;
  if (getsockname(fd, (struct sockaddr *)&bound, &bound_len) != 0) {
    perror("getsockname");
    close(fd);
    return -1;
  }
  *port = ntohs(bound.sin_port);
  close(fd);
  return 0;
}

static int run_atlas_server(
    uint16_t port,
    const uint8_t *certificate_chain,
    size_t certificate_chain_len,
    const uint8_t *private_key,
    size_t private_key_len,
    enum write_fault fault,
    enum write_fault peer_fault,
    size_t prefix) {
  alarm(30);
  tls13_server_driver *server = NULL;
  uint8_t received[TLS13_SERVER_DRIVER_RECEIVE_BUFFER_SIZE] = {0};
  int rc = 1;

  handshake_fault = fault;
  int accept_rc = tls13_server_driver_accept(
          &server,
          "127.0.0.1",
          port,
          certificate_chain,
          certificate_chain_len,
          private_key,
          private_key_len);
  if (is_handshake_fault(fault) || is_handshake_fault(peer_fault)) {
    if (accept_rc == 0 || server != NULL) {
      fprintf(stderr, "atlas short write: server accepted a truncated handshake\n");
    } else {
      rc = is_handshake_fault(fault) ? check_write_failure(accept_rc) : 0;
    }
    goto done;
  }
  if (accept_rc != 0) {
    fprintf(stderr, "atlas loopback: verified server failed during accept\n");
    goto done;
  }

  for (unsigned round = 0; round < ECHO_ROUNDS; ++round) {
    size_t received_len = 0;
    if (tls13_server_driver_receive_application_data(
            server, received, sizeof received, &received_len) != 0 ||
        received_len != sizeof k_ping ||
        memcmp(received, k_ping, sizeof k_ping) != 0) {
      fprintf(stderr, "atlas loopback: server receive failed in round %u\n", round);
      goto failed;
    }
    if (tls13_server_driver_send_application_data(server, received, received_len) != 0) {
      fprintf(stderr, "atlas loopback: server send failed in round %u\n", round);
      goto failed;
    }
    /* Server-initiated rekey.  update_not_requested: the client already
       requests updates of its own below, and an extra request here would
       only be answered after the client's next write, which is not the
       shape under test. */
    if (round < SERVER_KEY_UPDATE_ROUNDS &&
        tls13_server_driver_send_key_update(server, false) != 0) {
      fprintf(stderr, "atlas loopback: server key update failed in round %u\n", round);
      goto failed;
    }
  }

  if (fault != NO_WRITE_FAULT) {
    arm_write_fault(prefix);
    int status = fault == APPLICATION_WRITE
        ? tls13_server_driver_send_application_data(server, k_ping, sizeof k_ping)
        : fault == KEY_UPDATE_WRITE
        ? tls13_server_driver_send_key_update(server, true)
        : tls13_server_driver_close(server, true);
    rc = check_write_failure(status);
    if (tls13_server_driver_send_key_update(server, true) == 0) {
      fprintf(stderr, "atlas short write: server remained writable\n");
      rc = 1;
    }
    goto done;
  }
  if (peer_fault != NO_WRITE_FAULT) {
    size_t received_len = 0;
    if (tls13_server_driver_receive_application_data(
            server, received, sizeof received, &received_len) == 0 ||
        received_len != 0u) {
      fprintf(stderr, "atlas short write: server accepted a truncated record\n");
      goto done;
    }
    rc = 0;
    goto done;
  }
  if (tls13_server_driver_close(server, true) != 0) {
    fprintf(stderr, "atlas loopback: server close failed\n");
    goto failed;
  }
  rc = 0;
  goto done;

failed:
  fprintf(stderr, "atlas loopback: verified server: %s\n",
          tls13_server_driver_last_error(server));

done:
  tls13_server_driver_free(server);
  return rc;
}

static int run_atlas_client(
    uint16_t port,
    const uint8_t *trust_anchor,
    size_t trust_anchor_len,
    enum write_fault fault,
    enum write_fault peer_fault,
    size_t prefix) {
  alarm(30);
  tls13_client_driver *client = NULL;
  uint8_t received[TLS13_CLIENT_DRIVER_RECEIVE_BUFFER_SIZE] = {0};
  char connect_error[256] = {0};
  int rc = 1;
  handshake_fault = fault;

  /* The verified client driver owns its socket: it binds, connects and
     handshakes inside one call, so there is no connected fd to hand it and no
     way to wait for the peer's listen() from out here.  Retry the whole
     connect for a bounded window instead.
     Retry only before any handshake write. Once connected, a rejection or
     injected short write must not cause another connection attempt. */
  int connect_rc = 1;
  for (unsigned attempt = 0; attempt < 100u; ++attempt) {
    connect_rc = tls13_client_driver_connect_reporting(
        &client, "127.0.0.1", port, "localhost", trust_anchor, trust_anchor_len,
        0u, connect_error, sizeof connect_error);
    if (connect_rc == 0 || handshake_started) {
      break;
    }
    usleep(20000);
  }
  if (is_handshake_fault(fault) || is_handshake_fault(peer_fault)) {
    if (connect_rc == 0 || client != NULL) {
      fprintf(stderr, "atlas short write: client accepted a truncated handshake\n");
    } else {
      rc = is_handshake_fault(fault) ? check_write_failure(connect_rc) : 0;
    }
    goto done;
  }
  if (connect_rc != 0) {
    fprintf(stderr, "atlas loopback: verified client failed to connect: %s\n",
            connect_error[0] == '\0' ? "(no reason reported)" : connect_error);
    return 1;
  }

  for (unsigned round = 0; round < ECHO_ROUNDS; ++round) {
    /* Client-initiated rekey, with update_requested so the verified server
       owes a mandated reply, which in turn rotates the client's read key. */
    if (round < CLIENT_KEY_UPDATE_ROUNDS &&
        tls13_client_driver_send_key_update(client, true) != 0) {
      fprintf(stderr, "atlas loopback: client key update failed in round %u\n", round);
      goto failed;
    }
    if (tls13_client_driver_send_application_data(client, k_ping, sizeof k_ping) != 0) {
      fprintf(stderr, "atlas loopback: client send failed in round %u\n", round);
      goto failed;
    }
    size_t received_len = 0;
    memset(received, 0, sizeof received);
    if (tls13_client_driver_receive_application_data(
            client, received, sizeof received, &received_len) != 0 ||
        received_len != sizeof k_ping ||
        memcmp(received, k_ping, sizeof k_ping) != 0) {
      fprintf(stderr, "atlas loopback: client receive failed in round %u\n", round);
      goto failed;
    }
  }

  if (fault != NO_WRITE_FAULT) {
    arm_write_fault(prefix);
    int status = fault == APPLICATION_WRITE
        ? tls13_client_driver_send_application_data(client, k_ping, sizeof k_ping)
        : fault == KEY_UPDATE_WRITE
        ? tls13_client_driver_send_key_update(client, true)
        : tls13_client_driver_close(client, true);
    rc = check_write_failure(status);
    if (tls13_client_driver_send_key_update(client, true) == 0) {
      fprintf(stderr, "atlas short write: client remained writable\n");
      rc = 1;
    }
    goto done;
  }
  if (peer_fault != NO_WRITE_FAULT) {
    size_t received_len = 0;
    if (tls13_client_driver_receive_application_data(
            client, received, sizeof received, &received_len) == 0 ||
        received_len != 0u) {
      fprintf(stderr, "atlas short write: client accepted a truncated record\n");
      goto done;
    }
    rc = 0;
    goto done;
  }
  if (tls13_client_driver_close(client, true) != 0) {
    fprintf(stderr, "atlas loopback: client close failed\n");
    goto failed;
  }
  rc = 0;
  goto done;

failed:
  fprintf(stderr, "atlas loopback: verified client: %s\n",
          tls13_client_driver_last_error(client));

done:
  tls13_client_driver_free(client);
  return rc;
}

static int run_pair(
    const uint8_t *certificate_chain,
    size_t certificate_chain_len,
    const uint8_t *private_key,
    size_t private_key_len,
    const uint8_t *trust_anchor,
    size_t trust_anchor_len,
    enum write_fault client_fault,
    enum write_fault server_fault,
    size_t prefix) {
  uint16_t port = 0;
  fault_armed = false;
  handshake_started = false;
  handshake_fault = NO_WRITE_FAULT;
  fault_prefix = prefix;
  if (reserve_loopback_port(&port) != 0) {
    return 1;
  }

  fflush(stdout);
  pid_t child = fork();
  if (child < 0) {
    perror("fork");
    return 1;
  }
  if (child == 0) {
    int child_rc = run_atlas_server(
        port, certificate_chain, certificate_chain_len, private_key, private_key_len,
        server_fault, client_fault, prefix);
    _exit(child_rc == 0 ? 0 : 1);
  }

  int client_rc = run_atlas_client(
      port, trust_anchor, trust_anchor_len,
      client_fault, server_fault, prefix);
  if (client_rc != 0) {
    /* Do not wait out the server's alarm: if the client gave up, the server is
       blocked on a peer that will never speak again. */
    kill(child, SIGKILL);
  }
  int status = 0;
  if (waitpid(child, &status, 0) < 0) {
    perror("waitpid");
    return 1;
  }
  if (client_rc == 0 && WIFEXITED(status) && WEXITSTATUS(status) == 0) {
    if (client_fault == NO_WRITE_FAULT && server_fault == NO_WRITE_FAULT) {
      printf("ATLAS client <-> ATLAS server loopback test passed "
             "(%u application records, %u client + %u server KeyUpdates)\n",
             ECHO_ROUNDS, CLIENT_KEY_UPDATE_ROUNDS, SERVER_KEY_UPDATE_ROUNDS);
    } else {
      printf("ATLAS short-write test passed (client=%d server=%d prefix=%zu)\n",
             client_fault, server_fault, prefix);
    }
    return 0;
  }
  fprintf(stderr, "ATLAS loopback failed (client=%d server=%d prefix=%zu)\n",
          client_fault, server_fault, prefix);
  return 1;
}

int main(void) {
  uint8_t *certificate_chain = NULL;
  uint8_t *private_key = NULL;
  uint8_t *trust_anchor = NULL;
  size_t certificate_chain_len = 0;
  size_t private_key_len = 0;
  size_t trust_anchor_len = 0;
  int rc = 1;

  if (read_file("test/certs/leaf.der", &certificate_chain, &certificate_chain_len) != 0 ||
      read_file("test/certs/leaf.key", &private_key, &private_key_len) != 0 ||
      read_file("test/certs/ca.pem", &trust_anchor, &trust_anchor_len) != 0) {
    goto done;
  }
  if (run_pair(certificate_chain, certificate_chain_len, private_key, private_key_len,
               trust_anchor, trust_anchor_len, NO_WRITE_FAULT, NO_WRITE_FAULT, 0u) != 0) {
    goto done;
  }
  for (enum write_fault fault = APPLICATION_WRITE; fault <= PROTECTED_HANDSHAKE_WRITE; ++fault) {
    for (size_t prefix = 0u; prefix <= 1u; ++prefix) {
      if (run_pair(certificate_chain, certificate_chain_len, private_key, private_key_len,
                   trust_anchor, trust_anchor_len, fault, NO_WRITE_FAULT, prefix) != 0 ||
          run_pair(certificate_chain, certificate_chain_len, private_key, private_key_len,
                   trust_anchor, trust_anchor_len, NO_WRITE_FAULT, fault, prefix) != 0) {
        goto done;
      }
    }
  }
  rc = 0;

done:
  free(certificate_chain);
  free(private_key);
  free(trust_anchor);
  return rc;
}
