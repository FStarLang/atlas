#include "Calc_Server.h"

#include <arpa/inet.h>
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <netinet/in.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#define CALC_FRAME_LEN 5
#define CALC_TEST_STEPS 9

struct server_args {
  uint16_t port;
  size_t steps;
  bool ok;
};

static void make_push_request(uint8_t *buf, int32_t value) {
  buf[0] = 0x00;
  buf[1] = (uint8_t)((uint32_t)value >> 24);
  buf[2] = (uint8_t)((uint32_t)value >> 16);
  buf[3] = (uint8_t)((uint32_t)value >> 8);
  buf[4] = (uint8_t)value;
}

static void make_op_request(uint8_t *buf, uint8_t opcode) {
  buf[0] = opcode;
  buf[1] = 0;
  buf[2] = 0;
  buf[3] = 0;
  buf[4] = 0;
}

static int32_t get_int32_be(const uint8_t *buf) {
  return (int32_t)(((uint32_t)buf[1] << 24) |
                   ((uint32_t)buf[2] << 16) |
                   ((uint32_t)buf[3] << 8) |
                   (uint32_t)buf[4]);
}

static bool write_full(int fd, const uint8_t *buf, size_t len) {
  size_t off = 0;
  while (off < len) {
    ssize_t n = write(fd, buf + off, len - off);
    if (n < 0 && errno == EINTR) {
      continue;
    }
    if (n <= 0) {
      return false;
    }
    off += (size_t)n;
  }
  return true;
}

static bool read_full(int fd, uint8_t *buf, size_t len) {
  size_t off = 0;
  while (off < len) {
    ssize_t n = read(fd, buf + off, len - off);
    if (n < 0 && errno == EINTR) {
      continue;
    }
    if (n <= 0) {
      return false;
    }
    off += (size_t)n;
  }
  return true;
}

static int connect_with_retry(uint16_t port) {
  for (int attempt = 0; attempt < 100; attempt++) {
    int fd = socket(AF_INET, SOCK_STREAM, 0);
    if (fd < 0) {
      return -1;
    }

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof addr);
    addr.sin_family = AF_INET;
    addr.sin_port = htons(port);
    if (inet_pton(AF_INET, "127.0.0.1", &addr.sin_addr) != 1) {
      close(fd);
      return -1;
    }

    if (connect(fd, (struct sockaddr *)&addr, sizeof addr) == 0) {
      return fd;
    }
    close(fd);
    struct timespec ts = {.tv_sec = 0, .tv_nsec = 10000000};
    nanosleep(&ts, NULL);
  }
  return -1;
}

static void *server_thread(void *arg) {
  struct server_args *args = (struct server_args *)arg;
  int listener = socket(AF_INET, SOCK_STREAM, 0);
  if (listener < 0) {
    return NULL;
  }

  int one = 1;
  (void)setsockopt(listener, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one);

  struct sockaddr_in addr;
  memset(&addr, 0, sizeof addr);
  addr.sin_family = AF_INET;
  addr.sin_port = htons(args->port);
  if (inet_pton(AF_INET, "127.0.0.1", &addr.sin_addr) != 1 ||
      bind(listener, (struct sockaddr *)&addr, sizeof addr) != 0 ||
      listen(listener, 1) != 0) {
    close(listener);
    return NULL;
  }

  int client = accept(listener, NULL, NULL);
  close(listener);
  if (client < 0) {
    return NULL;
  }

  Common_TCP_channel ch = Common_TCP_channel_of_fd(client);
  if (ch == NULL) {
    close(client);
    return NULL;
  }

  Common_ProtocolDriver_driver_run_result result = run_channel_endpoint(ch, args->steps);
  args->ok = result.driver_run_status == COMMON_PROTOCOLDRIVER_DRIVERRUNFUELEXHAUSTED;
  return NULL;
}

static bool send_expect_tag(int fd, const uint8_t *request, uint8_t expected_tag) {
  uint8_t response[CALC_FRAME_LEN];
  if (!write_full(fd, request, CALC_FRAME_LEN) ||
      !read_full(fd, response, CALC_FRAME_LEN)) {
    return false;
  }
  return response[0] == expected_tag;
}

static bool send_expect_result(int fd, const uint8_t *request, int32_t expected) {
  uint8_t response[CALC_FRAME_LEN];
  if (!write_full(fd, request, CALC_FRAME_LEN) ||
      !read_full(fd, response, CALC_FRAME_LEN)) {
    return false;
  }
  return response[0] == 0x01 && get_int32_be(response) == expected;
}

static bool test_peer_stop(size_t available, bool close_peer) {
  int sockets[2];
  uint8_t request[CALC_FRAME_LEN];
  make_push_request(request, 42);
  if (socketpair(AF_UNIX, SOCK_STREAM, 0, sockets) != 0)
    return false;
  if (!write_full(sockets[1], request, available) ||
      shutdown(sockets[1], SHUT_WR) != 0) {
    close(sockets[0]);
    close(sockets[1]);
    return false;
  }
  if (close_peer)
    close(sockets[1]);
  Common_TCP_channel channel = Common_TCP_channel_of_fd(sockets[0]);
  if (channel == NULL) {
    close(sockets[0]);
    if (!close_peer)
      close(sockets[1]);
    return false;
  }
  Common_ProtocolDriver_driver_run_result result = run_channel_endpoint(channel, 2);
  bool ok = result.driver_run_status ==
    (close_peer ? COMMON_PROTOCOLDRIVER_DRIVERRUNTRANSPORTFAILED
                : COMMON_PROTOCOLDRIVER_DRIVERRUNFAILED);
  ok = ok && result.driver_run_last_step.tag == FSTAR_PERVASIVES_NATIVE_SOME__PROCESS_RESULT;
  if (ok)
    ok = result.driver_run_last_step.val.Some.process_status ==
      (close_peer ? COMMON_PROTOCOLIMPLEMENTATION_STEPOK
                  : COMMON_PROTOCOLIMPLEMENTATION_CONNECTIONFAILED);
  if (!close_peer) {
    uint8_t response;
    ok = ok && read(sockets[1], &response, 1) == 0;
    close(sockets[1]);
  }
  return ok;
}

int main(void) {
  if (signal(SIGPIPE, SIG_IGN) == SIG_ERR) {
    perror("ignoring SIGPIPE");
    return 1;
  }
  for (size_t available = 0; available < CALC_FRAME_LEN; ++available) {
    if (!test_peer_stop(available, false)) {
      fprintf(stderr, "calc accepted an incomplete frame of %zu bytes\n", available);
      return 1;
    }
  }
  if (!test_peer_stop(CALC_FRAME_LEN, true)) {
    fprintf(stderr, "calc failed to report a transport write failure\n");
    return 1;
  }
  uint16_t port = (uint16_t)(45678 + (getpid() % 1000));
  struct server_args args = {.port = port, .steps = CALC_TEST_STEPS, .ok = false};

  pthread_t thread;
  if (pthread_create(&thread, NULL, server_thread, &args) != 0) {
    fprintf(stderr, "failed to start server thread\n");
    return 1;
  }

  int fd = connect_with_retry(port);
  if (fd < 0) {
    fprintf(stderr, "failed to connect to extracted calc server\n");
    pthread_join(thread, NULL);
    return 1;
  }

  uint8_t req[CALC_FRAME_LEN];
  bool ok = true;

  make_push_request(req, 42);
  ok = ok && send_expect_tag(fd, req, 0x00);
  make_push_request(req, 10);
  ok = ok && send_expect_tag(fd, req, 0x00);
  make_op_request(req, 0x02);
  ok = ok && send_expect_tag(fd, req, 0x00);
  make_op_request(req, 0x01);
  ok = ok && send_expect_result(fd, req, 52);
  make_push_request(req, 5);
  ok = ok && send_expect_tag(fd, req, 0x00);
  make_op_request(req, 0x04);
  ok = ok && send_expect_tag(fd, req, 0x00);
  make_push_request(req, 20);
  ok = ok && send_expect_tag(fd, req, 0x00);
  make_op_request(req, 0x05);
  ok = ok && send_expect_tag(fd, req, 0x00);
  make_op_request(req, 0x02);
  ok = ok && send_expect_tag(fd, req, 0x02);

  close(fd);
  pthread_join(thread, NULL);

  if (!ok || !args.ok) {
    fprintf(stderr, "calc socket test failed\n");
    return 1;
  }

  printf("calc socket test passed\n");
  return 0;
}
