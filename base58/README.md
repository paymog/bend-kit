# base58

```bend
import bend-kit-base58@0.1.0.1/base58.bend as B58
```

Base58 with the Bitcoin alphabet (`123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz`), as Bitcoin uses it for legacy addresses, WIF keys, and extended keys. Solana and IPFS use the same alphabet. The code is pure Bend. It imports `bend-kit-bytes@0.3.3.5`.

| def | gives |
|---|---|
| `encode.bytes(b: Bytes.Bytes) -> String` | The Base58 text of the octets. Each leading zero octet becomes a leading `1`. |
| `decode.bytes(s: String) -> Maybe<&1, Bytes.Bytes>` | The octets, or `None` when a character is outside the alphabet. |
| `encode(s: String) -> String`, `decode(s: String) -> Maybe<&2, String>` | The same, over a `String` of octet codes below 256. |

There is no checksum here. Base58Check appends four octets of double SHA-256, which is an IO effect, so the `bitcoin` package adds it.

The conversion runs in time quadratic in the input length, as every Base58 codec does. It is meant for short values such as keys and addresses.

## Laws

`LAWS.bend` states two universal laws over every input. `PROOF.bend` proves both with no unsafe or foreign code (`bend PROOF.bend --verdict` prints `ALL PROOFS CHECK`).

- `roundtrip`: for every octet string `s`, `decode(encode(s)) == Some{s}`. Leading NULs are included.
- `canonical`: whenever `decode(s) == Some{o}`, `encode(o) == s`. Decode accepts only the text that encode makes, so two different texts never decode to the same octets.

`encode.bytes` and `decode.bytes` convert through `Bytes.to_string` and `Bytes.from_string`, whose round trips `bytes` proves (`string_roundtrip`, `string_roundtrip_reverse`).

The proof shows that the digit conversion keeps the value, that two normal digit lists with the same value are equal, and that the alphabet maps each digit to a character that maps back. `check.bend` runs the Bitcoin Core `base58_encode_decode.json` vectors and rejects characters outside the alphabet.

`publish.bend` puts `LAWS.bend` and `PROOF.bend` on the hub next to the code, so another package can import `bend-kit-base58@0.1.0.1/LAWS.bend` and use these laws in its own proofs.

`bench/` compares Bend with Rust, Bun, and Python.
