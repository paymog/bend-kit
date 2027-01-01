#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifdef CLOCK_MONOTONIC_RAW
#define BENCH_CLOCK CLOCK_MONOTONIC_RAW
#else
#define BENCH_CLOCK CLOCK_MONOTONIC
#endif

#define N 1000

static const uint32_t HI[] = {1072693248u, 1073217536u, 1074266112u, 1017118720u, 0u, 3220176896u};
static const uint32_t LO[] = {0u, 0u, 0u, 0u, 1u, 0u};

static double make(uint32_t hi, uint32_t lo) {
  uint32_t w[2] = {lo, hi};
  double x;
  memcpy(&x, w, 8);
  return x;
}

static uint32_t hi(double x) {
  uint32_t w[2];
  memcpy(w, &x, 8);
  return w[1];
}

static uint32_t mix(double x) {
  uint32_t w[2];
  memcpy(w, &x, 8);
  return w[0] ^ w[1];
}

static uint32_t xs(uint32_t x) {
  x ^= x << 13;
  x ^= x >> 17;
  x ^= x << 5;
  return x;
}

static double ms(struct timespec a, struct timespec b) {
  return (b.tv_sec - a.tv_sec) * 1e3 + (b.tv_nsec - a.tv_nsec) / 1e6;
}

int main(int argc, char **argv) {
  if (argc != 2) return 1;
  const char *op = argv[1];
  double v[6], nums[N];
  static char text[N][32];
  struct timespec t0, t1;
  uint32_t h = 0, x = 611;
  int i, j, n = 0;
  if (!strcmp(op, "fold")) {
    for (i = 0; i < 6; i++) v[i] = make(HI[i], LO[i]);
    clock_gettime(BENCH_CLOCK, &t0);
    for (i = 0; i < 6; i++) {
      for (j = 0; j < 6; j++) {
        h ^= hi(v[i] + v[j]) ^ hi(v[i] * v[j]) ^ hi(v[i] / v[j]);
      }
    }
    clock_gettime(BENCH_CLOCK, &t1);
    printf("fold\t%.6f\t%u\n", ms(t0, t1), h);
    return 0;
  }

  for (i = 0; i < N; i++) {
    uint32_t a = xs(x), b = xs(a);
    x = b;
    if (((a >> 20) & 2047) != 2047) nums[n++] = make(a, b);
  }
  if (!strcmp(op, "show") || !strcmp(op, "read")) {
    clock_gettime(BENCH_CLOCK, &t0);
    for (i = 0; i < n; i++) snprintf(text[i], sizeof text[i], "%.17g", nums[i]);
    clock_gettime(BENCH_CLOCK, &t1);
    if (!strcmp(op, "read")) clock_gettime(BENCH_CLOCK, &t0);
    for (i = 0; i < n; i++) h ^= mix(strtod(text[i], NULL));
    if (!strcmp(op, "read")) clock_gettime(BENCH_CLOCK, &t1);
  } else {
    clock_gettime(BENCH_CLOCK, &t0);
    if (!strcmp(op, "sqrt")) {
      for (i = 0; i < n; i++) h ^= mix(sqrt(fabs(nums[i])));
    } else if (!strcmp(op, "add")) {
      for (i = 1; i < n; i += 2) h ^= mix(nums[i-1] + nums[i]);
    } else if (!strcmp(op, "mul")) {
      for (i = 1; i < n; i += 2) h ^= mix(nums[i-1] * nums[i]);
    } else if (!strcmp(op, "div")) {
      for (i = 1; i < n; i += 2) h ^= mix(nums[i-1] / nums[i]);
    } else return 1;
    clock_gettime(BENCH_CLOCK, &t1);
  }
  printf("%s\t%.6f\t%u\n", op, ms(t0, t1), h);
  return 0;
}
