# secp256k1

```bend
import bend-kit-secp256k1@0.1.0.1/secp256k1.bend as Secp
```

ECDSA, BIP340 Schnorr signatures, and key tweaks on the secp256k1 curve, the curve that Bitcoin uses. Every def calls [libsecp256k1](https://github.com/bitcoin-core/secp256k1), Bitcoin Core's constant-time library. The C and Bun effects load the same library: set `BEND_LIBSECP256K1` when it is not on the default path (`brew install secp256k1`, or build it from source on Linux). Version 0.2 or later has every module these defs need.

Inputs and outputs are packed octets: `(len, Array<U32>)`, with four octets per word in little-endian order, as in `crypto`. The `bytes` package converts to and from this form.

| def | gives |
|---|---|
| `seckey.verify.words(key)` | True when the 32 octets are in [1, n - 1]. |
| `pubkey.create.words(key)` | The 33-octet compressed public key. |
| `xonly.create.words(key)` | The 32-octet BIP340 x-only public key. |
| `ecdsa.sign.words(key, hash)` | Compact r \|\| s with low S, over a 32-octet hash, RFC 6979 nonce. |
| `ecdsa.verify.words(pub, hash, sig)` | Done True or False. High-S signatures give False. |
| `ecdsa.der.words(sig)`, `ecdsa.from_der.words(der)` | Compact to strict DER (BIP66) and back. |
| `schnorr.sign.words(key, msg, aux)` | A 64-octet BIP340 signature. Pass 32 octets of fresh randomness as `aux`. |
| `schnorr.verify.words(xonly, msg, sig)` | Done True or False. |
| `seckey.tweak_add.words(key, t)`, `pubkey.tweak_add.words(pub, t)` | key + t and pub + tG, for BIP32 child keys. |
| `seckey.xonly_tweak_add.words(key, t)`, `xonly.tweak_add.words(xonly, t)` | The BIP341 key-path secret and output key. The output key is compressed: its first octet is the parity. |

A bad length, key, point, or tweak gives `Fail` with `EINVAL` (22) and a reason. A missing library gives `ENOENT` (2). A wrong signature is `Done False`, not a failure. The effects wipe secret inputs and outputs after use.

## Laws

Every def is a host effect, so there is no pure code to prove. `check.bend` runs every row of the BIP340 test vectors, ECDSA and tweak vectors computed with python-ecdsa (an independent implementation), every case of Wycheproof `ecdsa_secp256k1_sha256_bitcoin_test.json` (464 DER signatures, where only strict DER with low S is valid; `wycheproof.txt` holds them, one per line), and the error paths. Wycheproof has no Schnorr set for secp256k1. It also checks properties on 64 random keys, tweaks, and messages: each signature verifies and fails on another message, DER conversion round-trips, and each secret-side tweak gives the key that its public-side tweak gives. Run `../scripts/check.sh secp256k1` for the Bun lane and `../scripts/native-check.sh secp256k1` for the C lane.

`bench/` compares Bend with C, Rust, Bun, and Python.
