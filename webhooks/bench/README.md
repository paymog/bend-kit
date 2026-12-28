# Webhook verify benchmark

This times verifying one fixed Standard Webhooks message, 10,000 times, in Bend and in C, Rust, JavaScript (Bun and Node), and Python. Rust, JavaScript, and Python call the official `standardwebhooks` package for that language. C has no Standard Webhooks library, so `bench.c` writes the spec's verify over OpenSSL's `HMAC` and base64.

## Run

```sh
python3 run.py      # 3 runs per variant, median
python3 run.py 5    # 5 runs
```

You need `bend` (2.0.40, the version CI pins), `clang` with OpenSSL 3 (`brew install openssl@3`; set `OPENSSL_PREFIX` if it is not `/opt/homebrew/opt/openssl@3`), `cargo`, `npm`, `bun`, `node`, and `uv`. On the first run, Cargo fetches `standardwebhooks`, `npm` installs `standardwebhooks` into `out/js`, and `uv` fetches `standardwebhooks`. Binaries go to `out/`, which git ignores. The runner exits non-zero if a build or a run fails, or if any run prints a checksum other than `10000 msg_p5jXN8AQM9LWM0D4loKWxJek`. It prints the tool versions and a results table.

## Input

The id, secret, and body of the Standard Webhooks spec's reference vector:

```
webhook-id: msg_p5jXN8AQM9LWM0D4loKWxJek
secret: whsec_MfKQ9r8GKYqrTwjUPD8ILPZIo2LaLaSw
body: {"test": 2432232314}
```

The libraries check `webhook-timestamp` against the real clock with a five-minute tolerance, and none lets you set the clock, so the spec's fixed timestamp (1614265330) would fail. Before each run, `run.py` signs this message at the current time with `hmac` and base64, and passes `WEBHOOK_TS` and `WEBHOOK_SIG` in the environment. Every variant uses those two values for `webhook-timestamp` and `webhook-signature`. At timestamp 1614265330, the signing produces the spec's `v1,g0hM9SsE+OTPJTGt/tmIKtSyZlE3uFJELVlNIOLJ1OE=`. C reads the clock with `time(NULL)`. Bend's `verify` takes the time as an argument, and the bench passes `WEBHOOK_TS`. The headers, body, and verifier are built once, and only the loop is timed. Every program prints the number of verifies that passed and the webhook-id. The Bend id comes from `verify`'s result. The other variants echo the header, because their verify returns nothing.

## The calls

| language | library | verify |
|---|---|---|
| Bend | `webhooks` | `Webhooks.verify(secrets, now, headers, body)` |
| C | OpenSSL 3 `libcrypto` | `HMAC(EVP_sha256(), ...)`, `EVP_EncodeBlock`, `CRYPTO_memcmp` |
| Rust | standardwebhooks 1.0.1 | `Webhook::new(secret)?.verify(body, &HeaderMap)` |
| JavaScript | standardwebhooks 1.1.1 | `new Webhook(secret).verify(body, headers, {jsonParse: false})` |
| Python | standardwebhooks 1.1.0 | `Webhook(secret).verify(body, headers, json_parse=False)` |

Bend takes the secrets on each call, so its `verify` decodes the secret every time. The libraries decode it once in the constructor, and C decodes it once before the loop.

## Results

M4 Pro, macOS 27.2.1, Bend 2.0.40, Apple clang 21.0.0, OpenSSL 3.6.5, rustc 1.100.1, Bun 1.4.4, Node 24.22.1, Python 3.15.2. Median of five runs on 10,000 verifications. All checksums: `10000 msg_p5jXN8AQM9LWM0D4loKWxJek`.

| variant | ms | µs/verify | vs fastest |
|---|---:|---:|---:|
| C / OpenSSL | 8.7 | 0.87 | 1.0× |
| Rust / standardwebhooks | 9.5 | 0.95 | 1.1× |
| Bun / standardwebhooks | 33.2 | 3.32 | 3.8× |
| Node / standardwebhooks | 39.7 | 3.97 | 4.6× |
| Python / standardwebhooks | 33.1 | 3.31 | 3.8× |
| Bend / webhooks | 84.1 | 8.41 | 9.7× |

The table is from `webhooks` 0.20.0.0. Version 0.21.0.0 reads its headers from a packed list. The best of seven runs of the Bend program, with its start-up, went from 33,778 to 28,834 CPU cycles per verification. Version 0.21.1.0 imports the faster `int` and `encoding`, and takes 19,815 cycles.

Bend verifies the raw body and decodes each supplied secret on every call; the other libraries use a verifier initialized before the timed loop. This measures the public verification API, not just OpenSSL's HMAC. It is not an apples-to-apples crypto throughput comparison.
