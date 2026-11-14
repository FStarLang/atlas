#include "common_tcp_custard.h"

#include <assert.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/socket.h>
#include <unistd.h>

static void test_read_prefix(size_t available) {
  int sockets[2];
  const uint8_t bytes[4] = {1, 2, 3, 4};
  uint8_t received[4] = {0xaa, 0xaa, 0xaa, 0xaa};
  assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sockets) == 0);
  Common_TCP_channel channel = Common_TCP_channel_of_fd(sockets[0]);
  assert(channel != NULL);
  assert(write(sockets[1], bytes, available) == (ssize_t)available);
  assert(close(sockets[1]) == 0);
  size_t count = Common_TCP_read_full(channel, received, sizeof received);
  assert(count == available);
  assert(memcmp(received, bytes, count) == 0);
  for (size_t i = count; i < sizeof received; ++i)
    assert(received[i] == 0xaa);
  assert(Common_TCP_read_full(channel, received, sizeof received) == 0);
  assert(Common_TCP_write(channel, received, sizeof received) == 0);
  Common_TCP_close(channel);
}

static void test_live_channel(void) {
  int sockets[2];
  uint8_t bytes[4] = {1, 2, 3, 4};
  uint8_t received[4] = {0};
  assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sockets) == 0);
  Common_TCP_channel channel = Common_TCP_channel_of_fd(sockets[0]);
  assert(channel != NULL);
  assert(Common_TCP_read_full(channel, received, 0) == 0);
  assert(Common_TCP_write(channel, bytes, 0) == 0);
  assert(Common_TCP_write(channel, bytes, sizeof bytes) == sizeof bytes);
  assert(read(sockets[1], received, sizeof received) == sizeof received);
  assert(memcmp(received, bytes, sizeof bytes) == 0);
  Common_TCP_close(channel);
  assert(close(sockets[1]) == 0);
}

static void test_partial_write(void) {
  int sockets[2];
  int capacity = 1024;
  uint8_t bytes[65536];
  uint8_t received[65536];
  for (size_t i = 0; i < sizeof bytes; ++i)
    bytes[i] = (uint8_t)i;
  assert(socketpair(AF_UNIX, SOCK_STREAM, 0, sockets) == 0);
  assert(setsockopt(sockets[0], SOL_SOCKET, SO_SNDBUF, &capacity, sizeof capacity) == 0);
  int flags = fcntl(sockets[0], F_GETFL);
  assert(flags != -1);
  assert(fcntl(sockets[0], F_SETFL, flags | O_NONBLOCK) == 0);
  Common_TCP_channel channel = Common_TCP_channel_of_fd(sockets[0]);
  assert(channel != NULL);
  size_t count = Common_TCP_write(channel, bytes, sizeof bytes);
  assert(count > 0 && count < sizeof bytes);
  size_t offset = 0;
  while (offset < count) {
    ssize_t n = read(sockets[1], received + offset, count - offset);
    assert(n > 0);
    offset += (size_t)n;
  }
  assert(memcmp(bytes, received, count) == 0);
  Common_TCP_close(channel);
  assert(close(sockets[1]) == 0);
}

int main(void) {
  assert(signal(SIGPIPE, SIG_IGN) != SIG_ERR);
  for (size_t available = 0; available <= 4; ++available)
    test_read_prefix(available);
  test_live_channel();
  test_partial_write();
  puts("TCP full, partial, EOF, zero-length, and failed-write cases passed");
  return 0;
}
