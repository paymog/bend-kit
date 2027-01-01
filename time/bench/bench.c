// Time benchmark: C with POSIX gmtime_r, strftime, strptime, and timegm (see README.md).
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#define N 4096
#define T0 (-2208988800LL)
#define STEP 3155761LL

static double now_ms(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec * 1e3 + ts.tv_nsec / 1e6;
}

static size_t stamp(int i, char *s) {
  time_t tt = T0 + i * STEP;
  struct tm tm;
  gmtime_r(&tt, &tm);
  return strftime(s, 64, "%Y-%m-%dT%H:%M:%SZ", &tm);
}

int main(int argc, char **argv) {
  double start;
  uint32_t chk = 0;
  if (argc == 2 && strcmp(argv[1], "parse") == 0) {
    char inputs[N][64];
    for (int i = 0; i < N; i++) stamp(i, inputs[i]);
    start = now_ms();
    for (int i = 0; i < N; i++) {
      struct tm back = {0};
      strptime(inputs[i], "%Y-%m-%dT%H:%M:%SZ", &back);
      chk += (uint32_t)timegm(&back);
    }
  } else {
    start = now_ms();
    for (int i = 0; i < N; i++) {
      char s[64];
      size_t n = stamp(i, s);
      for (size_t j = 0; j < n; j++) chk += (unsigned char)s[j];
    }
  }
  printf("%.3f\t%u\n", now_ms() - start, chk);
  return 0;
}
