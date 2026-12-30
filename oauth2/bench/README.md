# OAuth2 benchmark

This times the two per-request pieces of `oauth2` that run in the client: the PKCE S256 challenge, and parsing a token endpoint's reply. It runs in Bend, C, Rust, JavaScript (Bun and Node), and Python.

## Run

```sh
python3 run.py      # best of 5 runs after one warm-up
python3 run.py 10   # best of 10
```

You need `bend`, `clang`, `cargo`, `bun`, `node`, `python3`, and OpenSSL 3. `run.py` builds C against `/opt/homebrew/opt/openssl@3`; set `OPENSSL_PREFIX` for another install. The binaries go to `out/`, which git ignores. It exits non-zero if a build fails or if two languages print different checksums.

## Input

**pkce**: **N = 10,000** chained S256 challenges, starting from the RFC 7636 Appendix B verifier: v(i+1) = BASE64URL(SHA256(v(i))). Each challenge is 43 base64url chars, so it is a valid verifier for the next step, and no language can skip one.

**parse**: **N = 10,000** parses of one token response: a 1,024-char `access_token`, `token_type`, `expires_in` 3600, a `refresh_token`, and a `scope`, about 1.1 KB.

- **Bend**: `O.challenge` calls libcrypto through `Crypto.sha256.words` and emits unpadded base64url directly from the digest. `O.parse` uses `Json.parse.bytes` and extracts the token fields.
- **C**: `EVP_Digest` and `EVP_EncodeBlock` in OpenSSL 3 libcrypto. C has no standard JSON parser, so C has no parse time.
- **Rust**: `Sha256::digest` from `sha2`, `URL_SAFE_NO_PAD` from `base64`, and `serde_json::from_slice` into a `Value`.
- **Bun and Node**: `createHash("sha256").digest("base64url")` from `node:crypto`, and `JSON.parse` of the decoded body.
- **Python**: `hashlib.sha256`, `base64.urlsafe_b64encode`, and `json.loads`.

Each program prints the last challenge, and for parse the good count and the last token's access length, refresh token, scope, and expires_in. Expected:

- pkce: **_h0O-eTcY3lh5-2H0DW4YNyqEBxw5lDnuJd-sByYD68**
- parse: **10000 1024 tGzv3JOkF0XG5Qx2TlKWIA openid profile email 3600**

## Results

M4 Pro, macOS, arm64, 2026-12-30. Best of five runs after one warm-up (`python3 run.py`), in ms. Each operation runs in a fresh process. Bend used 12 workers (the default) and local siblings from `de4590ccbb`, including bytes 0.4.4.0, encoding 0.6.4.0, json 0.9.4.0 and crypto 0.2.5.0.

| variant | pkce ms | per s | vs fastest | parse ms | per s | vs fastest |
|---:|---:|---:|---:|---:|---:|---:|
| C | 2.7 | 3,765,060 | 1.7x | — | — | — |
| Rust | 1.6 | 6,381,621 | 1.0x | 4.6 | 2,186,270 | 1.3x |
| Bun | 2.2 | 4,636,069 | 1.4x | 3.4 | 2,923,122 | 1.0x |
| Node | 5.6 | 1,776,514 | 3.6x | 7.1 | 1,405,086 | 2.1x |
| Python | 3.4 | 2,948,113 | 2.2x | 17.3 | 579,072 | 5.0x |
| Bend | 8.2 | 1,217,458 | 5.2x | 190.9 | 52,376 | 55.8x |

In separate Bend runs, JSON decoding and counting the five fields took 33 ms. Decoding their values into `String`s raised that to 175 ms. Most of the response is the 1,024-character access token, which needs one list cell per character.

Versions: Bend 2.0.40, Apple clang 21.0.0, Rust 1.100.1 (`sha2` 0.10, `base64` 0.22, `serde_json` 1), Bun 1.4.4, Node 24.22.1, Python 3.15.2.
