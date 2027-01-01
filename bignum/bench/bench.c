#include <openssl/bn.h>
#include <openssl/crypto.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static double now_ms(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

int main(int argc, char **argv) {
  if (argc != 5) return 1;
  const char *op = argv[1];
  int n = atoi(argv[2]);
  BN_CTX *ctx = BN_CTX_new();
  BIGNUM *x = NULL, *y = NULL, *q = BN_new(), *r = BN_new();
  if (!BN_dec2bn(&x, argv[3]) || !BN_dec2bn(&y, argv[4])) return 1;
  unsigned chk = 0;
  double t0 = now_ms();
  if (!strcmp(op, "mul")) {
    for (int i = 0; i < n; i++) {
      if (!BN_mul(q, x, y, ctx)) return 1;
      chk += BN_mod_word(q, 10000);
    }
  } else if (!strcmp(op, "div")) {
    for (int i = 0; i < n; i++) {
      if (!BN_div(q, r, x, y, ctx)) return 1;
      chk += BN_mod_word(q, 10000) + BN_mod_word(r, 10000);
    }
  } else if (!strcmp(op, "read")) {
    for (int i = 0; i < n; i++) {
      if (!BN_dec2bn(&q, argv[3])) return 1;
      chk += BN_mod_word(q, 10000);
    }
  } else {
    for (int i = 0; i < n; i++) {
      char *text = BN_bn2dec(x);
      if (!text) return 1;
      chk += text[0];
      OPENSSL_free(text);
    }
  }
  printf("%s\t%.3f\t%u\n", op, now_ms() - t0, chk);
  BN_free(x), BN_free(y), BN_free(q), BN_free(r);
  BN_CTX_free(ctx);
  return 0;
}
