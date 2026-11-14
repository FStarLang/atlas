#include "HTTP_Verified.h"
#include "common_tcp_custard.h"

#include <assert.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

static size_t write_calls, read_calls, last_written;

size_t __real_Common_TCP_write(Common_TCP_channel, uint8_t *, size_t);
size_t __real_Common_TCP_read(Common_TCP_channel, uint8_t *, size_t);
size_t __real_Common_TCP_read_full(Common_TCP_channel, uint8_t *, size_t);

size_t __wrap_Common_TCP_write(Common_TCP_channel ch, uint8_t *buf, size_t len) {
  ++write_calls;
  last_written = __real_Common_TCP_write(ch, buf, len);
  return last_written;
}

size_t __wrap_Common_TCP_read(Common_TCP_channel ch, uint8_t *buf, size_t len) {
  ++read_calls;
  return __real_Common_TCP_read(ch, buf, len);
}

size_t __wrap_Common_TCP_read_full(Common_TCP_channel ch, uint8_t *buf, size_t len) {
  ++read_calls;
  return __real_Common_TCP_read_full(ch, buf, len);
}

static Common_TCP_channel closed_peer(void) {
  int sockets[2];
  assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sockets) == 0);
  assert(close(sockets[1]) == 0);
  Common_TCP_channel ch = Common_TCP_channel_of_fd(sockets[0]);
  assert(ch != NULL);
  write_calls = read_calls = last_written = 0;
  return ch;
}

static void test_failed_sends(void) {
  uint8_t body[1] = {'A'}, scratch[1] = {0xaa}, head[43], var_head[36];
  uint8_t stream[8] = "0000\r\n\r\n";
  assert(!http_server_run_length_full(closed_peer(), 200, body, 1, head, scratch));
  assert(write_calls == 1 && last_written == 0 && scratch[0] == 0xaa);
  assert(!http_server_run_length_var(closed_peer(), 200, body, 1, var_head, scratch));
  assert(write_calls == 1 && last_written == 0 && scratch[0] == 0xaa);
  assert(!http_server_run_length(closed_peer(), body, 1, scratch));
  assert(write_calls == 1 && last_written == 0);
  assert(!http_server_send_stream(closed_peer(), stream, sizeof stream));
  assert(write_calls == 1 && last_written == 0);
}

static void test_partial_chunk(void) {
  int sockets[2], capacity = 1024;
  uint8_t body[65535], scratch[65543], term[8], received[65543];
  memset(body, 'A', sizeof body);
  memset(term, 0xaa, sizeof term);
  assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sockets) == 0);
  assert(setsockopt(sockets[0], SOL_SOCKET, SO_SNDBUF, &capacity, sizeof capacity) == 0);
  int flags = fcntl(sockets[0], F_GETFL);
  assert(flags != -1);
  assert(fcntl(sockets[0], F_SETFL, flags | O_NONBLOCK) == 0);
  Common_TCP_channel ch = Common_TCP_channel_of_fd(sockets[0]);
  assert(ch != NULL);
  write_calls = 0;
  assert(!http_server_run(ch, body, sizeof body, scratch, term));
  assert(write_calls == 1 && last_written > 0 && last_written < sizeof scratch);
  for (size_t i = 0; i < sizeof term; ++i)
    assert(term[i] == 0xaa);
  size_t offset = 0;
  while (offset < last_written) {
    ssize_t n = read(sockets[1], received + offset, last_written - offset);
    assert(n > 0);
    offset += (size_t)n;
  }
  assert(memcmp(received, scratch, last_written) == 0);
  assert(read(sockets[1], received, 1) == 0);
  assert(close(sockets[1]) == 0);
}

static void test_failed_requests(void) {
  uint8_t target[1] = {'/'}, host[1] = {'x'}, req[46], buf[64], tmp[64];
  size_t received = SIZE_MAX, head_len = 0;
  uint16_t code = 0;
  uint32_t content_len = UINT32_MAX;
  bool chunked = false, has_length = false;
  Common_TCP_channel ch = closed_peer();
  assert(!http_get(ch, target, 1, host, 1, req, buf, sizeof buf, tmp, sizeof tmp,
                   &received, &code, &chunked, &has_length, &content_len, &head_len));
  assert(write_calls == 1 && read_calls == 0);
  assert(received == 0 && content_len == 0);
  Common_TCP_close(ch);

  uint8_t short_req[18], response_head[43], body[1], out[1];
  ch = closed_peer();
  assert(!http_client_exchange_length(ch, target, 1, short_req, response_head,
                                      &code, &content_len, body, out, 1));
  assert(write_calls == 1 && read_calls == 0);
  Common_TCP_close(ch);
}

static void test_exchange_send_failure(void) {
  int sockets[2];
  uint8_t request[] = "GET / HTTP/1.1\r\n\r\n";
  uint8_t reqbuf[sizeof request - 1], body[1] = {'A'}, scratch[1], head[43];
  size_t target_len = 0;
  assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sockets) == 0);
  assert(write(sockets[1], request, sizeof request - 1) == sizeof request - 1);
  assert(shutdown(sockets[1], SHUT_RD) == 0);
  Common_TCP_channel ch = Common_TCP_channel_of_fd(sockets[0]);
  assert(ch != NULL);
  write_calls = read_calls = 0;
  assert(!http_server_exchange_length(ch, reqbuf, sizeof reqbuf, &target_len,
                                      200, body, 1, head, scratch));
  assert(target_len == 1 && write_calls == 1 && read_calls == 1);
  assert(close(sockets[1]) == 0);
}

static void test_empty_send(void) {
  int sockets[2];
  uint8_t byte = 0;
  assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sockets) == 0);
  Common_TCP_channel ch = Common_TCP_channel_of_fd(sockets[0]);
  assert(ch != NULL);
  assert(http_server_send_stream(ch, &byte, 0));
  assert(read(sockets[1], &byte, 1) == 0);
  assert(close(sockets[1]) == 0);
}

int main(void) {
  assert(signal(SIGPIPE, SIG_IGN) != SIG_ERR);
  test_failed_sends();
  test_partial_chunk();
  test_failed_requests();
  test_exchange_send_failure();
  test_empty_send();
  puts("HTTP short writes stop further I/O and propagate failure");
  return 0;
}
