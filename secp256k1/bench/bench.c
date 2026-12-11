// secp256k1 benchmark in C: N chained ECDSA and BIP340 sign-and-verify rounds through libsecp256k1 (see README.md).
#include <secp256k1.h>
#include <secp256k1_extrakeys.h>
#include <secp256k1_schnorrsig.h>
#include <stdio.h>
#include <string.h>
#include <time.h>

#define N 1000

static double ms(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

static void hex(const char* op, double t, const unsigned char* s) {
  printf("%s\t%.3f\t", op, t);
  for (int i = 0; i < 64; i += 1) {
    printf("%02x", s[i]);
  }
  printf("\n");
}

int main(void) {
  secp256k1_context* c = secp256k1_context_create(SECP256K1_CONTEXT_NONE);
  unsigned char      key[32], h[32] = { 0 }, aux[32] = { 0 }, sig[64];
  memset(key, 1, 32);
  secp256k1_pubkey          pub;
  secp256k1_ecdsa_signature s;
  secp256k1_ec_pubkey_create(c, &pub, key);
  double t0 = ms();
  for (int i = 0; i < N; i += 1) {
    if (!secp256k1_ecdsa_sign(c, &s, h, key, NULL, NULL) || !secp256k1_ecdsa_verify(c, &s, h, &pub)) {
      return 1;
    }
    secp256k1_ecdsa_signature_serialize_compact(c, sig, &s);
    memcpy(h, sig, 32);
  }
  hex("ecdsa", ms() - t0, sig);
  secp256k1_keypair      kp;
  secp256k1_xonly_pubkey x;
  secp256k1_keypair_create(c, &kp, key);
  secp256k1_keypair_xonly_pub(c, &x, NULL, &kp);
  memset(h, 0, 32);
  t0 = ms();
  for (int i = 0; i < N; i += 1) {
    if (!secp256k1_schnorrsig_sign32(c, sig, h, &kp, aux) || !secp256k1_schnorrsig_verify(c, sig, h, 32, &x)) {
      return 1;
    }
    memcpy(h, sig, 32);
  }
  hex("schnorr", ms() - t0, sig);
  return 0;
}
