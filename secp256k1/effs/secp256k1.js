// Secp256k1
// =========
// JS twins of secp256k1.c, through bun:ffi on the same libsecp256k1.

// Copies of wire_words and wire_words_octets in wire/effs/wire.js; keep them in step.
function secp_words(b, n) {
  const w = Math.ceil(n / 4);
  let size = 1;
  while (size < w) {
    size *= 2;
  }
  const a = Array(size).fill(0);
  for (let i = 0; i < n; i += 1) {
    a[i >> 2] = (a[i >> 2] | (b[i] << (8 * (i & 3)))) >>> 0;
  }
  return { $: CID(Tuple), fst: n, snd: a };
}

function secp_words_octets(n, a) {
  n = Number(n);
  if (n > 4 * a.length) {
    return null;
  }
  const b = new Uint8Array(n);
  for (let i = 0; i < n; i += 1) {
    b[i] = (a[i >> 2] >>> (8 * (i & 3))) & 255;
  }
  return b;
}

function secp_fail(code, why) {
  return { $: CID(Fail), error: io_tup(code, why) };
}

const SECP_MISSING = "secp256k1 needs libsecp256k1 0.2 or later; set BEND_LIBSECP256K1 to its path";
const SECP_BAD_KEY = "secret key must be 32 octets in [1, n - 1]";
const SECP_BAD_PUB = "public key must be a valid 33- or 65-octet SEC1 point";
const SECP_BAD_XONLY = "x-only public key must be a valid 32-octet x coordinate";
const SECP_BAD_TWEAK = "tweak must be 32 octets below n and give a valid key";

// libsecp256k1 and a randomized context, else null if no path loads.
function secp_lib() {
  if (globalThis.BEND_SECP !== undefined) {
    return globalThis.BEND_SECP;
  }
  globalThis.BEND_SECP = null;
  const ffi = require("bun:ffi");
  const p = "ptr", z = "u64", i = "i32";
  const syms = {
    secp256k1_context_create: { args: ["u32"], returns: p },
    secp256k1_context_randomize: { args: [p, p], returns: i },
    secp256k1_ec_seckey_verify: { args: [p, p], returns: i },
    secp256k1_ec_pubkey_create: { args: [p, p, p], returns: i },
    secp256k1_ec_pubkey_parse: { args: [p, p, p, z], returns: i },
    secp256k1_ec_pubkey_serialize: { args: [p, p, p, p, "u32"], returns: i },
    secp256k1_ecdsa_sign: { args: [p, p, p, p, p, p], returns: i },
    secp256k1_ecdsa_verify: { args: [p, p, p, p], returns: i },
    secp256k1_ecdsa_signature_parse_compact: { args: [p, p, p], returns: i },
    secp256k1_ecdsa_signature_serialize_compact: { args: [p, p, p], returns: i },
    secp256k1_ecdsa_signature_parse_der: { args: [p, p, p, z], returns: i },
    secp256k1_ecdsa_signature_serialize_der: { args: [p, p, p, p], returns: i },
    secp256k1_ec_seckey_tweak_add: { args: [p, p, p], returns: i },
    secp256k1_ec_pubkey_tweak_add: { args: [p, p, p], returns: i },
    secp256k1_keypair_create: { args: [p, p, p], returns: i },
    secp256k1_keypair_sec: { args: [p, p, p], returns: i },
    secp256k1_keypair_xonly_pub: { args: [p, p, p, p], returns: i },
    secp256k1_keypair_xonly_tweak_add: { args: [p, p, p], returns: i },
    secp256k1_xonly_pubkey_parse: { args: [p, p, p], returns: i },
    secp256k1_xonly_pubkey_serialize: { args: [p, p, p], returns: i },
    secp256k1_xonly_pubkey_tweak_add: { args: [p, p, p, p], returns: i },
    secp256k1_schnorrsig_sign_custom: { args: [p, p, p, z, p, p], returns: i },
    secp256k1_schnorrsig_verify: { args: [p, p, p, z, p], returns: i },
  };
  for (const path of [process.env.BEND_LIBSECP256K1, "/opt/homebrew/opt/secp256k1/lib/libsecp256k1.dylib",
    "/usr/local/opt/secp256k1/lib/libsecp256k1.dylib", "libsecp256k1.dylib", "libsecp256k1.so",
    "/usr/local/lib/libsecp256k1.so"]) {
    if (!path) {
      continue;
    }
    let s;
    try {
      s = ffi.dlopen(path, syms).symbols;
    } catch {
      continue;
    }
    const ctx = s.secp256k1_context_create(1);
    const seed = new Uint8Array(32);
    crypto.getRandomValues(seed);
    // Randomizing blinds the signing tables against side channels.
    const ok = ctx !== null && s.secp256k1_context_randomize(ctx, ffi.ptr(seed));
    seed.fill(0);
    if (ok) {
      globalThis.BEND_SECP = { s, ffi, ctx };
    }
    break;
  }
  return globalThis.BEND_SECP;
}

// A pointer to b; ffi.ptr refuses an empty array.
function secp_ptr(ffi, b) {
  return ffi.ptr(b.length ? b : new Uint8Array(1));
}

function secp_pub33(L, pk) {
  const out = new Uint8Array(33);
  const len = new BigUint64Array([33n]);
  L.s.secp256k1_ec_pubkey_serialize(L.ctx, L.ffi.ptr(out), L.ffi.ptr(len), L.ffi.ptr(pk), 258);
  return out;
}

// One op on the octet inputs a: { out } octets, { truth } a verdict, or { why } a reason.
function secp_op(L, op, a) {
  const { s, ffi, ctx } = L;
  const P = (b) => secp_ptr(ffi, b);
  const p = new Uint8Array(64);
  const q = new Uint8Array(64);
  const k = new Uint8Array(96);
  switch (op) {
    case "seckey.verify":
      return { truth: a[0].length === 32 && s.secp256k1_ec_seckey_verify(ctx, P(a[0])) === 1 };
    case "pubkey.create":
      if (a[0].length !== 32 || !s.secp256k1_ec_pubkey_create(ctx, P(p), P(a[0]))) {
        return { why: SECP_BAD_KEY };
      }
      return { out: secp_pub33(L, p) };
    case "xonly.create": {
      if (a[0].length !== 32 || !s.secp256k1_keypair_create(ctx, P(k), P(a[0]))) {
        return { why: SECP_BAD_KEY };
      }
      const out = new Uint8Array(32);
      s.secp256k1_keypair_xonly_pub(ctx, P(p), null, P(k));
      s.secp256k1_xonly_pubkey_serialize(ctx, P(out), P(p));
      k.fill(0);
      return { out };
    }
    case "ecdsa.sign": {
      if (a[1].length !== 32) {
        return { why: "hash must be 32 octets" };
      }
      if (a[0].length !== 32 || !s.secp256k1_ecdsa_sign(ctx, P(p), P(a[1]), P(a[0]), null, null)) {
        return { why: SECP_BAD_KEY };
      }
      const out = new Uint8Array(64);
      s.secp256k1_ecdsa_signature_serialize_compact(ctx, P(out), P(p));
      return { out };
    }
    case "ecdsa.verify":
      if (!s.secp256k1_ec_pubkey_parse(ctx, P(p), P(a[0]), a[0].length)) {
        return { why: SECP_BAD_PUB };
      }
      if (a[1].length !== 32) {
        return { why: "hash must be 32 octets" };
      }
      return { truth: a[2].length === 64 && s.secp256k1_ecdsa_signature_parse_compact(ctx, P(q), P(a[2])) === 1
        && s.secp256k1_ecdsa_verify(ctx, P(q), P(a[1]), P(p)) === 1 };
    case "ecdsa.der": {
      if (a[0].length !== 64 || !s.secp256k1_ecdsa_signature_parse_compact(ctx, P(p), P(a[0]))) {
        return { why: "signature must be 64 octets r || s, each below n" };
      }
      const out = new Uint8Array(72);
      const len = new BigUint64Array([72n]);
      s.secp256k1_ecdsa_signature_serialize_der(ctx, P(out), P(len), P(p));
      return { out: out.subarray(0, Number(len[0])) };
    }
    case "ecdsa.from_der": {
      if (!s.secp256k1_ecdsa_signature_parse_der(ctx, P(p), P(a[0]), a[0].length)) {
        return { why: "signature must be strict DER" };
      }
      const out = new Uint8Array(64);
      s.secp256k1_ecdsa_signature_serialize_compact(ctx, P(out), P(p));
      return { out };
    }
    case "schnorr.sign": {
      if (a[2].length !== 32) {
        return { why: "aux randomness must be 32 octets" };
      }
      if (a[0].length !== 32 || !s.secp256k1_keypair_create(ctx, P(k), P(a[0]))) {
        return { why: SECP_BAD_KEY };
      }
      // secp256k1_schnorrsig_extraparams: magic[4], noncefp at 8, ndata at 16.
      const x = new Uint8Array(24);
      x.set([0xda, 0x6f, 0xb3, 0x8c]);
      new DataView(x.buffer).setBigUint64(16, BigInt(P(a[2])), true);
      const out = new Uint8Array(64);
      const r = s.secp256k1_schnorrsig_sign_custom(ctx, P(out), P(a[1]), a[1].length, P(k), P(x));
      k.fill(0);
      return r ? { out } : { why: "schnorr signing failed" };
    }
    case "schnorr.verify":
      if (a[0].length !== 32 || !s.secp256k1_xonly_pubkey_parse(ctx, P(p), P(a[0]))) {
        return { why: SECP_BAD_XONLY };
      }
      return { truth: a[2].length === 64 && s.secp256k1_schnorrsig_verify(ctx, P(a[2]), P(a[1]), a[1].length, P(p)) === 1 };
    case "seckey.tweak_add": {
      if (a[0].length !== 32 || !s.secp256k1_ec_seckey_verify(ctx, P(a[0]))) {
        return { why: SECP_BAD_KEY };
      }
      const out = a[0].slice();
      if (a[1].length !== 32 || !s.secp256k1_ec_seckey_tweak_add(ctx, P(out), P(a[1]))) {
        out.fill(0);
        return { why: SECP_BAD_TWEAK };
      }
      return { out };
    }
    case "pubkey.tweak_add":
      if (!s.secp256k1_ec_pubkey_parse(ctx, P(p), P(a[0]), a[0].length)) {
        return { why: SECP_BAD_PUB };
      }
      if (a[1].length !== 32 || !s.secp256k1_ec_pubkey_tweak_add(ctx, P(p), P(a[1]))) {
        return { why: SECP_BAD_TWEAK };
      }
      return { out: secp_pub33(L, p) };
    case "seckey.xonly_tweak_add": {
      if (a[0].length !== 32 || !s.secp256k1_keypair_create(ctx, P(k), P(a[0]))) {
        return { why: SECP_BAD_KEY };
      }
      if (a[1].length !== 32 || !s.secp256k1_keypair_xonly_tweak_add(ctx, P(k), P(a[1]))) {
        k.fill(0);
        return { why: SECP_BAD_TWEAK };
      }
      const out = new Uint8Array(32);
      s.secp256k1_keypair_sec(ctx, P(out), P(k));
      k.fill(0);
      return { out };
    }
    case "xonly.tweak_add":
      if (a[0].length !== 32 || !s.secp256k1_xonly_pubkey_parse(ctx, P(p), P(a[0]))) {
        return { why: SECP_BAD_XONLY };
      }
      if (a[1].length !== 32 || !s.secp256k1_xonly_pubkey_tweak_add(ctx, P(q), P(p), P(a[1]))) {
        return { why: SECP_BAD_TWEAK };
      }
      return { out: secp_pub33(L, q) };
  }
  return { why: "unknown op" };
}

// args holds (len, words) pairs. Octet ops give Done (len, words); verdict ops give a Bool, wrapped when wrap.
function secp_run(op, wrap, args) {
  const a = [];
  let bad = false;
  for (let i = 0; i < args.length; i += 2) {
    const b = secp_words_octets(args[i], args[i + 1]);
    bad = bad || b === null;
    a.push(b ?? new Uint8Array(0));
  }
  const L = bad ? null : secp_lib();
  const r = L === null ? null : secp_op(L, op, a);
  for (const b of a) {
    b.fill(0);
  }
  if (!wrap) {
    return r !== null && r.truth === true;
  }
  if (bad) {
    return io_fail(22);
  }
  if (r === null) {
    return secp_fail(2, SECP_MISSING);
  }
  if (r.why !== undefined) {
    return secp_fail(22, r.why);
  }
  if (r.out !== undefined) {
    const t = secp_words(r.out, r.out.length);
    r.out.fill(0);
    return io_done(t);
  }
  return io_done(r.truth);
}

function seckey_verify_words(an, aw) {
  return secp_run("seckey.verify", false, [an, aw]);
}

function pubkey_create_words(an, aw) {
  return secp_run("pubkey.create", true, [an, aw]);
}

function xonly_create_words(an, aw) {
  return secp_run("xonly.create", true, [an, aw]);
}

function ecdsa_sign_words(an, aw, bn, bw) {
  return secp_run("ecdsa.sign", true, [an, aw, bn, bw]);
}

function ecdsa_verify_words(an, aw, bn, bw, cn, cw) {
  return secp_run("ecdsa.verify", true, [an, aw, bn, bw, cn, cw]);
}

function ecdsa_der_words(an, aw) {
  return secp_run("ecdsa.der", true, [an, aw]);
}

function ecdsa_from_der_words(an, aw) {
  return secp_run("ecdsa.from_der", true, [an, aw]);
}

function schnorr_sign_words(an, aw, bn, bw, cn, cw) {
  return secp_run("schnorr.sign", true, [an, aw, bn, bw, cn, cw]);
}

function schnorr_verify_words(an, aw, bn, bw, cn, cw) {
  return secp_run("schnorr.verify", true, [an, aw, bn, bw, cn, cw]);
}

function seckey_tweak_add_words(an, aw, bn, bw) {
  return secp_run("seckey.tweak_add", true, [an, aw, bn, bw]);
}

function pubkey_tweak_add_words(an, aw, bn, bw) {
  return secp_run("pubkey.tweak_add", true, [an, aw, bn, bw]);
}

function seckey_xonly_tweak_add_words(an, aw, bn, bw) {
  return secp_run("seckey.xonly_tweak_add", true, [an, aw, bn, bw]);
}

function xonly_tweak_add_words(an, aw, bn, bw) {
  return secp_run("xonly.tweak_add", true, [an, aw, bn, bw]);
}

io_eff(CID(seckey.verify.words), seckey_verify_words);
io_eff(CID(pubkey.create.words), pubkey_create_words);
io_eff(CID(xonly.create.words), xonly_create_words);
io_eff(CID(ecdsa.sign.words), ecdsa_sign_words);
io_eff(CID(ecdsa.verify.words), ecdsa_verify_words);
io_eff(CID(ecdsa.der.words), ecdsa_der_words);
io_eff(CID(ecdsa.from_der.words), ecdsa_from_der_words);
io_eff(CID(schnorr.sign.words), schnorr_sign_words);
io_eff(CID(schnorr.verify.words), schnorr_verify_words);
io_eff(CID(seckey.tweak_add.words), seckey_tweak_add_words);
io_eff(CID(pubkey.tweak_add.words), pubkey_tweak_add_words);
io_eff(CID(seckey.xonly_tweak_add.words), seckey_xonly_tweak_add_words);
io_eff(CID(xonly.tweak_add.words), xonly_tweak_add_words);
