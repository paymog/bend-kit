# bech32

```bend
import bend-kit-bech32@0.1.0.1/bech32.bend as B32
```

Bech32 (BIP173) and Bech32m (BIP350), the checksummed formats of SegWit and Taproot addresses. The code is pure Bend and has no imports beyond Base.

| def | gives |
|---|---|
| `encode(v: Variant, hrp: String, data: List<&2, Nat>) -> String` | `hrp`, then `1`, then one character per 5-bit value and the six checksum characters of variant `v` (`Bech32{}` or `Bech32m{}`). `hrp` must be lowercase. |
| `decode(s: String) -> Maybe<&2, Parsed>` | `Parsed{variant, hrp, data}`, or `None`. |
| `lower(s: String) -> String` | `s` with ASCII `A` to `Z` made lowercase. |

Decode follows BIP173: at most 90 characters, not mixed case, the last `1` splits the human-readable part from the data, the hrp has 1 to 83 characters from `!` to `~`, every data character is in the charset, and the data part holds at least the six checksum characters. Decode returns the variant whose checksum matches; the two constants differ, so at most one matches. It does not apply SegWit address rules such as witness version and program length.

## Laws

`LAWS.bend` states two universal laws. `PROOF.bend` proves both with no unsafe or foreign code (`bend PROOF.bend --verdict` prints `ALL PROOFS CHECK`).

- `roundtrip`: for every variant, every valid lowercase hrp, and every list of 5-bit values that fit in 90 characters, `decode(encode(v, hrp, data)) == Some{Parsed{v, hrp, data}}`.
- `canonical`: whenever `decode(s) == Some{Parsed{v, hrp, data}}`, `encode(v, hrp, data) == lower(s)`. Decode accepts only the strings encode makes, in lowercase or uppercase.

Decode checks a checksum by computing the checksum of the data and comparing it with the six characters it reads. That is equivalent to the BIP173 check that the polymod of the whole string equals the constant, because the checksum is the polymod residue. `check.bend` runs every valid and invalid string from the BIP173 and BIP350 reference tests, which confirms the checksum matches the specification. The proof covers the shipped validation steps, the charset lookup, and the XOR algebra of the checksum.

`publish.bend` puts `LAWS.bend` and `PROOF.bend` on the hub next to the code, so another package can import `bend-kit-bech32@0.1.0.1/LAWS.bend` and use these laws in its own proofs.

`bench/` compares Bend with Rust, Bun, and Python.
