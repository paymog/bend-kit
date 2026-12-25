# JWT benchmark

This times verifying one fixed HS256 token and one fixed RS256 token, 10,000 times each, in Bend, C, Rust, JavaScript (Bun and Node), and Python.

## Run

```sh
python3 run.py      # 3 runs per variant, median
python3 run.py 5    # 5 runs
```

You need `bend`, a C compiler, `pkg-config`, libjwt 3 (`brew install libjwt`, or your distro's `libjwt` 3.x dev package), `cargo`, `bun`, `node`, `uv`, and OpenSSL 3 for Bend's crypto effects. `run.py` reads libjwt's flags from `pkg-config libjwt`; set `PKG_CONFIG_PATH` for another install. Cargo fetches `jsonwebtoken`, `bun install --frozen-lockfile` fetches `jose` into `node_modules/` (git ignores it), and `uv` fetches PyJWT on the first run. Binaries go to `out/`, which git ignores. The run exits non-zero if a build fails, if a program fails to verify, or if two languages print different checksums.

## Input

Both tokens carry the same claims, `{"sub":"bend-kit","name":"Bench User","admin":true,"iat":1700000000,"exp":4102444800}`, under the header `{"alg":"HS256","typ":"JWT"}` or `{"alg":"RS256","typ":"JWT"}`. The tokens, the HMAC secret, and the RSA public key are string constants in each program; nothing is signed at run time.

- **hs256**: secret `bend-kit-jwt-bench-hs256-secret-0123456789` (42 octets).
- **rs256**: a 2048-bit RSA key, public exponent 65537, given as an SPKI `PUBLIC KEY` PEM. The private key was thrown away after it signed the token.

`exp` is 2100-01-01, so every library's default expiry check passes without a clock override. Each timed op is one verify call per iteration: split, base64url-decode, check the signature, parse the claims, check `exp`, and read `iat`:

| variant | call | key setup before the timer |
|---|---|---|
| Bend | `Jwt.verify(Jwt.policy(alg), key, token, 1700000000)` | none: `Key` is not copyable, so each call builds `Jwt.Hmac` or `Jwt.Pem` from the fixed text, and `crypto` reuses the OpenSSL key it parsed when the PEM text is the same |
| C | libjwt `jwt_checker_verify`, `iat` read with `jwt_claim_get` | `jwks_create_fromkey` (PEM, or raw HMAC octets), `jwt_checker_setkey` |
| Rust | `jsonwebtoken::decode::<Claims>` with `Validation::new(alg)` | `DecodingKey::from_secret`, `DecodingKey::from_rsa_pem` |
| Bun, Node | jose `jwtVerify(token, key, { algorithms: [alg] })` | `importSPKI` |
| Python | PyJWT `jwt.decode(token, key, algorithms=[alg])` | `load_pem_public_key` from `cryptography` |

Each program prints, per op, the u32 sum of the verified `iat` claims. A failed verify stops C, Rust, JavaScript, and Python, and adds 0 in Bend, so a wrong result changes the checksum. Expected for both ops: **519442432** (1,700,000,000 × 10,000 mod 2^32).

## Results

Apple M4 Pro, macOS arm64, 2026-12-25, three runs per variant (median), 10,000 verifies per algorithm; checksum **519442432** for each. Bend is jwt 0.21.0.0 with crypto 0.2.4.0. Before crypto 0.2.4.0 kept the parsed public key, a Bend rs256 verify took 49.09 µs.

| variant | hs256 ms | µs/verify | vs fastest | rs256 ms | µs/verify | vs fastest |
|---:|---:|---:|---:|---:|---:|---:|
| C | 25.8 | 2.58 | 1.7x | 116.4 | 11.64 | 1.0x |
| Rust | 15.1 | 1.51 | 1.0x | 896.8 | 89.68 | 7.7x |
| Bun | 121.7 | 12.17 | 8.1x | 192.7 | 19.27 | 1.7x |
| Node | 172.5 | 17.25 | 11.4x | 259.3 | 25.93 | 2.2x |
| Python | 166.9 | 16.69 | 11.0x | 300.9 | 30.09 | 2.6x |
| Bend | 123.3 | 12.33 | 8.2x | 339.9 | 33.99 | 2.9x |

## Caveats

- Rust uses `jsonwebtoken`'s `rust_crypto` backend: RSA from the pure-Rust `rsa` crate, HMAC from `hmac`/`sha2`. C (libjwt), Bun, Node, Python (`cryptography`), and Bend all verify through OpenSSL or BoringSSL-class native code, so Rust's rs256 is slower for that reason, not because of its JWT layer.
- Bend builds its key value from the fixed text on every call, and `crypto` compares the PEM with the one it parsed last; the others parse the key once, before the timer.
- jose is async; each verify is awaited in turn.

Versions: libjwt 3.6.1 (jansson 2.15.1, OpenSSL 4.0.2), Apple clang 17.0.0, Rust 1.91.0 (`jsonwebtoken` 10.4.0, `rsa` 0.9.10), jose 6.2.12 on Bun 1.4.4 and Node 24.22.1, Python 3.15.2 (PyJWT 2.15.1, `cryptography` 50.0.1), Bend 2.0.40.
