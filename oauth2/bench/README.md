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

The original **parse** comparison checks only for a nonempty access token in the other languages. Bend also checks the Bearer type, extracts the optional fields and computes expiry. **token** adds those steps to the other languages on the same successful reply, with the clock at the Unix epoch and no previous refresh token. Both rows call the same `O.parse` in Bend. These timings stop before formatting a bearer header.

- **Bend**: `O.challenge` calls libcrypto through `Crypto.sha256.words` and emits unpadded base64url directly from the digest. `O.parse` uses `Json.parse.bytes` and extracts the token fields.
- **C**: `EVP_Digest` and `EVP_EncodeBlock` in OpenSSL 3 libcrypto. C has no standard JSON parser, so C has no parse time.
- **Rust**: `Sha256::digest` from `sha2`, `URL_SAFE_NO_PAD` from `base64`, and `serde_json::from_slice` into a `Value`.
- **Bun and Node**: `createHash("sha256").digest("base64url")` from `node:crypto`, and `JSON.parse` of the decoded body.
- **Python**: `hashlib.sha256`, `base64.urlsafe_b64encode`, and `json.loads`.

Each program prints the last challenge, and for parse the good count and the last token's access length, refresh token, scope, and expires_in. Expected:

- pkce: **_h0O-eTcY3lh5-2H0DW4YNyqEBxw5lDnuJd-sByYD68**
- parse and token: **10000 1024 tGzv3JOkF0XG5Qx2TlKWIA openid profile email 3600**

## Results

M4 Pro, macOS, arm64, 2026-12-31. Best of five runs after one warm-up (`python3 run.py`), in ms. Each operation runs in a fresh process. Bend used the pinned bytes 0.4.4.0, encoding 0.6.4.0, json 0.9.4.0 and crypto 0.2.5.0.

| variant | pkce ms | per s | vs fastest | parse ms | per s | vs fastest | token ms | per s | vs fastest |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| C | 2.7 | 3,732,736 | 1.9x | — | — | — | — | — | — |
| Rust | 1.4 | 7,092,199 | 1.0x | 4.5 | 2,241,650 | 1.2x | 5.4 | 1,837,560 | 1.3x |
| Bun | 2.2 | 4,562,044 | 1.6x | 3.7 | 2,696,145 | 1.0x | 4.3 | 2,310,536 | 1.0x |
| Node | 5.7 | 1,741,250 | 4.1x | 7.3 | 1,362,955 | 2.0x | 7.7 | 1,291,156 | 1.8x |
| Python | 3.5 | 2,823,264 | 2.5x | 17.9 | 559,472 | 4.8x | 21.0 | 475,534 | 4.9x |
| Bend | 8.5 | 1,180,951 | 6.0x | 48.8 | 204,733 | 13.2x | 49.4 | 202,497 | 11.4x |

Bend now keeps the access token as bytes. The previous parser took 193.6 ms. On an eight-character access token, the time fell from 23.5 to 19.2 ms.

With the same body copies, `Json.parse.bytes` and counting the five fields took 35.2 ms. Converting the keys to strings and counting `access_token` matches took 39.5 ms including JSON. Neither measurement includes the other field values, validation or expiry.

Versions: Bend 2.0.40, Apple clang 21.0.0, Rust 1.100.1 (`sha2` 0.10, `base64` 0.22, `serde_json` 1), Bun 1.4.4, Node 24.22.1, Python 3.15.2.
