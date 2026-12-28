// Secp256k1
// =========
// ECDSA, BIP340 Schnorr signatures, and key tweaks on secp256k1 through libsecp256k1, loaded with dlopen.

#if defined(CID(seckey.verify.words)) || defined(CID(pubkey.create.words)) || defined(CID(xonly.create.words)) \
  || defined(CID(ecdsa.sign.words)) || defined(CID(ecdsa.verify.words)) || defined(CID(ecdsa.der.words)) \
  || defined(CID(ecdsa.from_der.words)) || defined(CID(schnorr.sign.words)) || defined(CID(schnorr.verify.words)) \
  || defined(CID(seckey.tweak_add.words)) || defined(CID(pubkey.tweak_add.words)) \
  || defined(CID(seckey.xonly_tweak_add.words)) || defined(CID(xonly.tweak_add.words))
#ifndef SECP_EFFS
#define SECP_EFFS
#include <dlfcn.h>
#include <string.h>
#include <unistd.h>
#ifdef __APPLE__
#include <sys/random.h>
#endif

#define SECP_MISSING "secp256k1 needs libsecp256k1 0.2 or later; set BEND_LIBSECP256K1 to its path"

// Copies of wire_words and wire_words_octets in wire/effs/wire.c; keep them in step.
static Term secp_words(Env e, const unsigned char* p, u64 n) {
  u64  w    = (n + 3) / 4;
  u64  d    = 0;
  Term zero = 0;
  while ((1ull << d) < w) {
    d += 1;
  }
  Term a = blk_new(e, false, d, 0, 1, &zero);
  u64  l = blk_loc(e.mem, a);
  for (u64 k = 0; k < n / 4; k += 1, p += 4) {
    blk_write(e.mem, false, l, (u32)k, (u32)p[0] | (u32)p[1] << 8 | (u32)p[2] << 16 | (u32)p[3] << 24);
  }
  if (n % 4) {
    u32 x = 0;
    for (u64 j = 0; j < n % 4; j += 1) {
      x |= (u32)p[j] << (8 * j);
    }
    blk_write(e.mem, false, l, (u32)(n / 4), x);
  }
  return io_tup(e, (Term)n, a);
}

static unsigned char* secp_words_octets(Env e, Term a, u64 n, u64* len, bool* bad) {
  u64* H = e.mem;
  bool b = term_tag(a) != TAG_BUF || n > (4ull << blk_cls(a));
  *bad   = *bad || b;
  *len   = b ? 0 : n;
  unsigned char* buf = io_mem(malloc(*len + 1));
  u64            l   = b ? 0 : blk_loc(H, a);
  unsigned char* p   = buf;
  for (u64 i = 0; i < *len / 4; i += 1, p += 4) {
    u32 x = (u32)blk_read(H, false, l, (u32)i);
    p[0]  = (unsigned char)x;
    p[1]  = (unsigned char)(x >> 8);
    p[2]  = (unsigned char)(x >> 16);
    p[3]  = (unsigned char)(x >> 24);
  }
  u32 last = *len % 4 ? (u32)blk_read(H, false, l, (u32)(*len / 4)) : 0;
  for (u64 j = 0; j < *len % 4; j += 1) {
    p[j] = (unsigned char)(last >> (8 * j));
  }
  term_drop(e, a);
  return buf;
}

// Volatile stores, so the compiler can not drop the wipe of a secret about to be freed.
static void secp_wipe(unsigned char* p, u64 n) {
  volatile unsigned char* v = p;
  for (u64 i = 0; i < n; i += 1) {
    v[i] = 0;
  }
}

typedef struct {
  unsigned char magic[4];
  void*         noncefp;
  void*         ndata;
} secp_extraparams;

static struct {
  int   state;
  void* ctx;
  int (*seckey_verify)(const void*, const unsigned char*);
  int (*pubkey_create)(const void*, void*, const unsigned char*);
  int (*pubkey_parse)(const void*, void*, const unsigned char*, size_t);
  int (*pubkey_serialize)(const void*, unsigned char*, size_t*, const void*, unsigned int);
  int (*ecdsa_sign)(const void*, void*, const unsigned char*, const unsigned char*, const void*, const void*);
  int (*ecdsa_verify)(const void*, const void*, const unsigned char*, const void*);
  int (*sig_parse_compact)(const void*, void*, const unsigned char*);
  int (*sig_serialize_compact)(const void*, unsigned char*, const void*);
  int (*sig_parse_der)(const void*, void*, const unsigned char*, size_t);
  int (*sig_serialize_der)(const void*, unsigned char*, size_t*, const void*);
  int (*seckey_tweak_add)(const void*, unsigned char*, const unsigned char*);
  int (*pubkey_tweak_add)(const void*, void*, const unsigned char*);
  int (*keypair_create)(const void*, void*, const unsigned char*);
  int (*keypair_sec)(const void*, unsigned char*, const void*);
  int (*keypair_xonly_pub)(const void*, void*, int*, const void*);
  int (*keypair_xonly_tweak_add)(const void*, void*, const unsigned char*);
  int (*xonly_parse)(const void*, void*, const unsigned char*);
  int (*xonly_serialize)(const void*, unsigned char*, const void*);
  int (*xonly_tweak_add)(const void*, void*, const void*, const unsigned char*);
  int (*schnorr_sign)(const void*, unsigned char*, const unsigned char*, size_t, const void*, secp_extraparams*);
  int (*schnorr_verify)(const void*, const unsigned char*, const unsigned char*, size_t, const void*);
} secp_lib;

static bool secp_load(void) {
  if (secp_lib.state != 0) {
    return secp_lib.state > 0;
  }
  secp_lib.state = -1;
  const char* paths[] = { getenv("BEND_LIBSECP256K1"),
    "/opt/homebrew/opt/secp256k1/lib/libsecp256k1.dylib", "/usr/local/opt/secp256k1/lib/libsecp256k1.dylib",
    "libsecp256k1.dylib", "libsecp256k1.so", "/usr/local/lib/libsecp256k1.so" };
  void* h = NULL;
  for (u64 i = 0; h == NULL && i < sizeof(paths) / sizeof(paths[0]); i += 1) {
    h = paths[i] != NULL ? dlopen(paths[i], RTLD_NOW | RTLD_LOCAL) : NULL;
  }
  if (h == NULL) {
    return false;
  }
  void* (*create)(unsigned int)                   = dlsym(h, "secp256k1_context_create");
  int (*randomize)(void*, const unsigned char*)  = dlsym(h, "secp256k1_context_randomize");
  secp_lib.seckey_verify           = dlsym(h, "secp256k1_ec_seckey_verify");
  secp_lib.pubkey_create           = dlsym(h, "secp256k1_ec_pubkey_create");
  secp_lib.pubkey_parse            = dlsym(h, "secp256k1_ec_pubkey_parse");
  secp_lib.pubkey_serialize        = dlsym(h, "secp256k1_ec_pubkey_serialize");
  secp_lib.ecdsa_sign              = dlsym(h, "secp256k1_ecdsa_sign");
  secp_lib.ecdsa_verify            = dlsym(h, "secp256k1_ecdsa_verify");
  secp_lib.sig_parse_compact       = dlsym(h, "secp256k1_ecdsa_signature_parse_compact");
  secp_lib.sig_serialize_compact   = dlsym(h, "secp256k1_ecdsa_signature_serialize_compact");
  secp_lib.sig_parse_der           = dlsym(h, "secp256k1_ecdsa_signature_parse_der");
  secp_lib.sig_serialize_der       = dlsym(h, "secp256k1_ecdsa_signature_serialize_der");
  secp_lib.seckey_tweak_add        = dlsym(h, "secp256k1_ec_seckey_tweak_add");
  secp_lib.pubkey_tweak_add        = dlsym(h, "secp256k1_ec_pubkey_tweak_add");
  secp_lib.keypair_create          = dlsym(h, "secp256k1_keypair_create");
  secp_lib.keypair_sec             = dlsym(h, "secp256k1_keypair_sec");
  secp_lib.keypair_xonly_pub       = dlsym(h, "secp256k1_keypair_xonly_pub");
  secp_lib.keypair_xonly_tweak_add = dlsym(h, "secp256k1_keypair_xonly_tweak_add");
  secp_lib.xonly_parse             = dlsym(h, "secp256k1_xonly_pubkey_parse");
  secp_lib.xonly_serialize         = dlsym(h, "secp256k1_xonly_pubkey_serialize");
  secp_lib.xonly_tweak_add         = dlsym(h, "secp256k1_xonly_pubkey_tweak_add");
  secp_lib.schnorr_sign            = dlsym(h, "secp256k1_schnorrsig_sign_custom");
  secp_lib.schnorr_verify          = dlsym(h, "secp256k1_schnorrsig_verify");
  bool ok = create && randomize && secp_lib.seckey_verify && secp_lib.pubkey_create && secp_lib.pubkey_parse
    && secp_lib.pubkey_serialize && secp_lib.ecdsa_sign && secp_lib.ecdsa_verify && secp_lib.sig_parse_compact
    && secp_lib.sig_serialize_compact && secp_lib.sig_parse_der && secp_lib.sig_serialize_der
    && secp_lib.seckey_tweak_add && secp_lib.pubkey_tweak_add && secp_lib.keypair_create && secp_lib.keypair_sec
    && secp_lib.keypair_xonly_pub && secp_lib.keypair_xonly_tweak_add && secp_lib.xonly_parse
    && secp_lib.xonly_serialize && secp_lib.xonly_tweak_add && secp_lib.schnorr_sign && secp_lib.schnorr_verify;
  unsigned char seed[32];
  ok = ok && getentropy(seed, sizeof seed) == 0;
  secp_lib.ctx = ok ? create(1) : NULL;
  // Randomizing blinds the signing tables against side channels.
  ok = ok && secp_lib.ctx != NULL && randomize(secp_lib.ctx, seed);
  secp_wipe(seed, sizeof seed);
  secp_lib.state = ok ? 1 : -1;
  return ok;
}

enum {
  SECP_SECKEY_VERIFY,
  SECP_PUBKEY_CREATE,
  SECP_XONLY_CREATE,
  SECP_ECDSA_SIGN,
  SECP_ECDSA_VERIFY,
  SECP_ECDSA_DER,
  SECP_ECDSA_FROM_DER,
  SECP_SCHNORR_SIGN,
  SECP_SCHNORR_VERIFY,
  SECP_SECKEY_TWEAK,
  SECP_PUBKEY_TWEAK,
  SECP_SECKEY_XONLY_TWEAK,
  SECP_XONLY_TWEAK,
};

#define SECP_BAD_KEY   "secret key must be 32 octets in [1, n - 1]"
#define SECP_BAD_PUB   "public key must be a valid 33- or 65-octet SEC1 point"
#define SECP_BAD_XONLY "x-only public key must be a valid 32-octet x coordinate"
#define SECP_BAD_TWEAK "tweak must be 32 octets below n and give a valid key"

// One op on the octet inputs a. Writes octets to out, or a verdict to *truth, and returns NULL; else the reason.
static const char* secp_op(int op, unsigned char** a, u64* n, unsigned char* out, size_t* on, int* truth) {
  void*          c = secp_lib.ctx;
  unsigned char  p[64];
  unsigned char  q[64];
  unsigned char  k[96];
  size_t         len = 33;
  switch (op) {
  case SECP_SECKEY_VERIFY:
    *truth = n[0] == 32 && secp_lib.seckey_verify(c, a[0]);
    return NULL;
  case SECP_PUBKEY_CREATE:
    if (n[0] != 32 || !secp_lib.pubkey_create(c, p, a[0])) {
      return SECP_BAD_KEY;
    }
    *on = 33;
    secp_lib.pubkey_serialize(c, out, on, p, 258);
    return NULL;
  case SECP_XONLY_CREATE:
    if (n[0] != 32 || !secp_lib.keypair_create(c, k, a[0])) {
      return SECP_BAD_KEY;
    }
    secp_lib.keypair_xonly_pub(c, p, NULL, k);
    secp_lib.xonly_serialize(c, out, p);
    secp_wipe(k, sizeof k);
    *on = 32;
    return NULL;
  case SECP_ECDSA_SIGN:
    if (n[1] != 32) {
      return "hash must be 32 octets";
    }
    if (n[0] != 32 || !secp_lib.ecdsa_sign(c, p, a[1], a[0], NULL, NULL)) {
      return SECP_BAD_KEY;
    }
    secp_lib.sig_serialize_compact(c, out, p);
    *on = 64;
    return NULL;
  case SECP_ECDSA_VERIFY:
    if (!secp_lib.pubkey_parse(c, p, a[0], n[0])) {
      return SECP_BAD_PUB;
    }
    if (n[1] != 32) {
      return "hash must be 32 octets";
    }
    *truth = n[2] == 64 && secp_lib.sig_parse_compact(c, q, a[2]) && secp_lib.ecdsa_verify(c, q, a[1], p);
    return NULL;
  case SECP_ECDSA_DER:
    if (n[0] != 64 || !secp_lib.sig_parse_compact(c, p, a[0])) {
      return "signature must be 64 octets r || s, each below n";
    }
    *on = 72;
    secp_lib.sig_serialize_der(c, out, on, p);
    return NULL;
  case SECP_ECDSA_FROM_DER:
    if (!secp_lib.sig_parse_der(c, p, a[0], n[0])) {
      return "signature must be strict DER";
    }
    secp_lib.sig_serialize_compact(c, out, p);
    *on = 64;
    return NULL;
  case SECP_SCHNORR_SIGN: {
    if (n[2] != 32) {
      return "aux randomness must be 32 octets";
    }
    if (n[0] != 32 || !secp_lib.keypair_create(c, k, a[0])) {
      return SECP_BAD_KEY;
    }
    secp_extraparams x = { { 0xda, 0x6f, 0xb3, 0x8c }, NULL, a[2] };
    int              r = secp_lib.schnorr_sign(c, out, a[1], n[1], k, &x);
    secp_wipe(k, sizeof k);
    *on = 64;
    return r ? NULL : "schnorr signing failed";
  }
  case SECP_SCHNORR_VERIFY:
    if (n[0] != 32 || !secp_lib.xonly_parse(c, p, a[0])) {
      return SECP_BAD_XONLY;
    }
    *truth = n[2] == 64 && secp_lib.schnorr_verify(c, a[2], a[1], n[1], p);
    return NULL;
  case SECP_SECKEY_TWEAK:
    if (n[0] != 32 || !secp_lib.seckey_verify(c, a[0])) {
      return SECP_BAD_KEY;
    }
    memcpy(out, a[0], 32);
    if (n[1] != 32 || !secp_lib.seckey_tweak_add(c, out, a[1])) {
      secp_wipe(out, 32);
      return SECP_BAD_TWEAK;
    }
    *on = 32;
    return NULL;
  case SECP_PUBKEY_TWEAK:
    if (!secp_lib.pubkey_parse(c, p, a[0], n[0])) {
      return SECP_BAD_PUB;
    }
    if (n[1] != 32 || !secp_lib.pubkey_tweak_add(c, p, a[1])) {
      return SECP_BAD_TWEAK;
    }
    secp_lib.pubkey_serialize(c, out, &len, p, 258);
    *on = len;
    return NULL;
  case SECP_SECKEY_XONLY_TWEAK:
    if (n[0] != 32 || !secp_lib.keypair_create(c, k, a[0])) {
      return SECP_BAD_KEY;
    }
    if (n[1] != 32 || !secp_lib.keypair_xonly_tweak_add(c, k, a[1])) {
      secp_wipe(k, sizeof k);
      return SECP_BAD_TWEAK;
    }
    secp_lib.keypair_sec(c, out, k);
    secp_wipe(k, sizeof k);
    *on = 32;
    return NULL;
  case SECP_XONLY_TWEAK:
    if (n[0] != 32 || !secp_lib.xonly_parse(c, p, a[0])) {
      return SECP_BAD_XONLY;
    }
    if (n[1] != 32 || !secp_lib.xonly_tweak_add(c, q, p, a[1])) {
      return SECP_BAD_TWEAK;
    }
    secp_lib.pubkey_serialize(c, out, &len, q, 258);
    *on = len;
    return NULL;
  }
  return "unknown op";
}

// f holds argc (len, words) pairs. Octet ops give Done (len, words); verdict ops give a Bool, wrapped when wrap.
static Term secp_run(Env e, Term* f, int op, int argc, bool octets, bool wrap) {
  unsigned char* a[3] = { NULL, NULL, NULL };
  u64            n[3] = { 0, 0, 0 };
  bool           bad  = false;
  for (int i = 0; i < argc; i += 1) {
    a[i] = secp_words_octets(e, f[2 * i + 1], (u64)(u32)f[2 * i], &n[i], &bad);
  }
  unsigned char out[80];
  size_t        on    = 0;
  int           truth = 0;
  const char*   why   = NULL;
  Term          t;
  if (!bad && secp_load()) {
    why = secp_op(op, a, n, out, &on, &truth);
  }
  if (!wrap) {
    t = term_pak(!bad && secp_lib.state > 0 && truth ? CID(True) : CID(False), 0);
  } else if (bad) {
    t = io_fail(e, EINVAL, NULL);
  } else if (secp_lib.state < 0) {
    t = io_fail(e, ENOENT, SECP_MISSING);
  } else if (why != NULL) {
    t = io_fail(e, EINVAL, why);
  } else if (octets) {
    t = io_done(e, secp_words(e, out, on));
  } else {
    t = io_done(e, term_pak(truth ? CID(True) : CID(False), 0));
  }
  secp_wipe(out, sizeof out);
  for (int i = 0; i < argc; i += 1) {
    secp_wipe(a[i], n[i]);
    free(a[i]);
  }
  return t;
}

#endif
#endif

#ifdef CID(seckey.verify.words)
Term seckey_verify_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_SECKEY_VERIFY, 1, false, false);
}
static void __attribute__((constructor)) seckey_verify_words_use(void) {
  io_eff(CID(seckey.verify.words), seckey_verify_words_run);
}
#endif

#ifdef CID(pubkey.create.words)
Term pubkey_create_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_PUBKEY_CREATE, 1, true, true);
}
static void __attribute__((constructor)) pubkey_create_words_use(void) {
  io_eff(CID(pubkey.create.words), pubkey_create_words_run);
}
#endif

#ifdef CID(xonly.create.words)
Term xonly_create_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_XONLY_CREATE, 1, true, true);
}
static void __attribute__((constructor)) xonly_create_words_use(void) {
  io_eff(CID(xonly.create.words), xonly_create_words_run);
}
#endif

#ifdef CID(ecdsa.sign.words)
Term ecdsa_sign_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_ECDSA_SIGN, 2, true, true);
}
static void __attribute__((constructor)) ecdsa_sign_words_use(void) {
  io_eff(CID(ecdsa.sign.words), ecdsa_sign_words_run);
}
#endif

#ifdef CID(ecdsa.verify.words)
Term ecdsa_verify_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_ECDSA_VERIFY, 3, false, true);
}
static void __attribute__((constructor)) ecdsa_verify_words_use(void) {
  io_eff(CID(ecdsa.verify.words), ecdsa_verify_words_run);
}
#endif

#ifdef CID(ecdsa.der.words)
Term ecdsa_der_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_ECDSA_DER, 1, true, true);
}
static void __attribute__((constructor)) ecdsa_der_words_use(void) {
  io_eff(CID(ecdsa.der.words), ecdsa_der_words_run);
}
#endif

#ifdef CID(ecdsa.from_der.words)
Term ecdsa_from_der_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_ECDSA_FROM_DER, 1, true, true);
}
static void __attribute__((constructor)) ecdsa_from_der_words_use(void) {
  io_eff(CID(ecdsa.from_der.words), ecdsa_from_der_words_run);
}
#endif

#ifdef CID(schnorr.sign.words)
Term schnorr_sign_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_SCHNORR_SIGN, 3, true, true);
}
static void __attribute__((constructor)) schnorr_sign_words_use(void) {
  io_eff(CID(schnorr.sign.words), schnorr_sign_words_run);
}
#endif

#ifdef CID(schnorr.verify.words)
Term schnorr_verify_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_SCHNORR_VERIFY, 3, false, true);
}
static void __attribute__((constructor)) schnorr_verify_words_use(void) {
  io_eff(CID(schnorr.verify.words), schnorr_verify_words_run);
}
#endif

#ifdef CID(seckey.tweak_add.words)
Term seckey_tweak_add_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_SECKEY_TWEAK, 2, true, true);
}
static void __attribute__((constructor)) seckey_tweak_add_words_use(void) {
  io_eff(CID(seckey.tweak_add.words), seckey_tweak_add_words_run);
}
#endif

#ifdef CID(pubkey.tweak_add.words)
Term pubkey_tweak_add_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_PUBKEY_TWEAK, 2, true, true);
}
static void __attribute__((constructor)) pubkey_tweak_add_words_use(void) {
  io_eff(CID(pubkey.tweak_add.words), pubkey_tweak_add_words_run);
}
#endif

#ifdef CID(seckey.xonly_tweak_add.words)
Term seckey_xonly_tweak_add_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_SECKEY_XONLY_TWEAK, 2, true, true);
}
static void __attribute__((constructor)) seckey_xonly_tweak_add_words_use(void) {
  io_eff(CID(seckey.xonly_tweak_add.words), seckey_xonly_tweak_add_words_run);
}
#endif

#ifdef CID(xonly.tweak_add.words)
Term xonly_tweak_add_words_run(Env e, Term* f, IoWork* w) {
  return secp_run(e, f, SECP_XONLY_TWEAK, 2, true, true);
}
static void __attribute__((constructor)) xonly_tweak_add_words_use(void) {
  io_eff(CID(xonly.tweak_add.words), xonly_tweak_add_words_run);
}
#endif
