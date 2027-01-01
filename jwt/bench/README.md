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

Apple M4 Pro, macOS 27.2.1 arm64, 2027-01-01, five runs per variant (median), 10,000 verifies per algorithm; checksum **519442432** for each. Bend is jwt 0.23.4.0 with crypto 0.2.5.0. Other programs were running (load average about 15), and the Bun and Node rows varied by up to two times between runs. On 2026-12-27, jwt 0.22.0.0 took 12.48 µs for hs256 and 34.29 µs for rs256. Before crypto 0.2.4.0 kept the parsed public key, a Bend rs256 verify took 49.09 µs.

| variant | hs256 ms | µs/verify | vs fastest | rs256 ms | µs/verify | vs fastest |
|---:|---:|---:|---:|---:|---:|---:|
| C | 27.7 | 2.77 | 3.6x | 120.8 | 12.08 | 1.0x |
| Rust | 7.7 | 0.77 | 1.0x | 411.7 | 41.17 | 3.4x |
| Bun | 132.3 | 13.23 | 17.2x | 196.0 | 19.60 | 1.6x |
| Node | 187.3 | 18.73 | 24.3x | 277.3 | 27.73 | 2.3x |
| Python | 173.5 | 17.35 | 22.5x | 310.3 | 31.03 | 2.6x |
| Bend | 67.9 | 6.79 | 8.8x | 212.4 | 21.24 | 1.8x |

Rust is about twice as fast as with `jsonwebtoken` 10.4.0 and `rsa` 0.9.10. In five alternating runs with the same compiler, those versions took about 15.5 ms for hs256 and 924 ms for rs256.

### Stages of `parse`

CPU cycles for the hs256 token (195 chars), from `/usr/bin/time -l`, best of five runs. A stage that starts from text includes the cost of making its input.

| stage | 0.22.0.0 | 0.23.0.0 |
|---|---:|---:|
| `parse`, whole | 35,418 | 11,628 |
| split at the dots | 6,215 | in `parse` |
| base64url decode and canonical check, claims segment (114 chars) | 8,758 | 2,084 |
| of which: claims text to `Bytes` | none | 1,227 |

`parse` packs the token into `Bytes` once and decodes each segment in place. It then encodes the octets again, one group at a time, and compares them with the segment. Most of the rest is the token to `Bytes` step (2,295 cycles) and the JSON of the header and the claims.

## Caveats

- Rust uses `jsonwebtoken`'s `rust_crypto` backend: RSA from the pure-Rust `rsa` crate, HMAC from `hmac`/`sha2`. C (libjwt), Bun, Node, Python (`cryptography`), and Bend all verify through OpenSSL or BoringSSL-class native code, so Rust's rs256 is slower for that reason, not because of its JWT layer.
- Bend builds its key value from the fixed text on every call, and `crypto` compares the PEM with the one it parsed last; the others parse the key once, before the timer.
- jose is async; each verify is awaited in turn.

Versions: libjwt 3.6.1 (jansson 2.15.1, OpenSSL 4.1.1), Apple clang 21.0.0, Rust 1.100.1 (`jsonwebtoken` 12.0.0, `rsa` 0.10.0), jose 6.2.12 on Bun 1.4.4 and Node 24.22.1, Python 3.15.2 (PyJWT 2.15.1, `cryptography` 51.0.1), Bend 2.0.40.
