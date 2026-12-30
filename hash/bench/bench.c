// Hash benchmark in C (see README.md). The C library has no hashes; zlib is the popular one for CRC-32 and Adler-32.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <zlib.h>
#include <sodium.h>

static double now_ms(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

int main(int argc, char **argv) {
  if (argc != 2) return 1;
  const size_t n = 16777213;
  unsigned char *buf = malloc(n);
  for (size_t i = 0; i < n; i++) buf[i] = i % 251;

  if (!strcmp(argv[1], "siphash24")) {
    unsigned char key[crypto_shorthash_siphash24_KEYBYTES] = {0};
    unsigned char digest[crypto_shorthash_siphash24_BYTES];
    double t0 = now_ms();
    if (crypto_shorthash_siphash24(digest, buf, n, key) != 0) return 1;
    double t1 = now_ms();
    printf("siphash24\t%.3f\t", t1 - t0);
    for (size_t i = sizeof(digest); i > 0; i--) printf("%02x", digest[i - 1]);
    printf("\n");
  } else {
    unsigned long h = 0;
    double t0 = now_ms();
    if (!strcmp(argv[1], "crc32"))
      h = crc32(0L, buf, n);
    else if (!strcmp(argv[1], "adler32"))
      h = adler32(1L, buf, n);
    else if (!strcmp(argv[1], "crc32_short"))
      for (int i = 0; i < 100000; i++) h = crc32(0L, buf, 16);
    else
      return 1;
    double t1 = now_ms();
    printf("%s\t%.3f\t%08lx\n", argv[1], t1 - t0, h);
  }
  free(buf);
  return 0;
}
