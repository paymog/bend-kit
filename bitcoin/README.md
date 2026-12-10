# bitcoin

```bend
import bend-kit-bitcoin@0.1.0.0/bitcoin.bend as Btc
import bend-kit-bitcoin@0.1.0.0/tx.bend as Tx
```

Bitcoin transactions: the legacy serialization and the SegWit serialization of BIP144, with txid and wtxid. `tx.bend` is the pure codec. `bitcoin.bend` adds the hashes through `bend-kit-crypto@0.2.2.2`. Both import `bend-kit-bytes@0.3.3.5`.

| def | gives |
|---|---|
| `Tx.serialize.bytes(tx: Tx.Tx) -> Bytes.Bytes` | The BIP144 form when any input has a witness, else the legacy form. |
| `Tx.parse.bytes(b: Bytes.Bytes) -> Maybe<&2, Tx.Tx>` | The transaction, or `None` when the octets are not exactly what `serialize` makes. |
| `Tx.serialize(tx)`, `Tx.parse(xs)` | The same, over a `List<&2, Nat>` of octets. |
| `Tx.serialize.legacy(tx)` | The legacy form, without witnesses. |
| `Btc.hash256(b: Bytes.Bytes)` | Double SHA-256. |
| `Btc.txid(tx)`, `Btc.wtxid(tx)` | `hash256` of the legacy form and of the full form (BIP141), in internal byte order. Block explorers show them reversed. |

A `Tx` is `Tx{version, inputs, outputs, locktime}`. An input is `TxIn{OutPoint{txid, vout}, script, sequence, witness}`, where `witness` is a list of stack items. An output is `TxOut{Sats{hi, lo}, script}`; the amount is `hi * 2^32 + lo` satoshis, split because a native `Nat` past 2^48 crashes. Octets are `Nat` values below 256.

`parse` refuses:

- trailing octets, and input that ends early;
- a transaction with no inputs;
- the SegWit marker when every witness is empty;
- a CompactSize that a shorter form could hold, and the 9-octet CompactSize form, so sizes stay below 2^32.

These rules make the encoding one-to-one.

## Laws

`LAWS.bend` states two universal laws over every input. `PROOF.bend` proves both with no unsafe or foreign code (`bend PROOF.bend --verdict` prints `ALL PROOFS CHECK`).

- `roundtrip`: for every `Valid` transaction `tx`, `parse(serialize(tx)) == Some{tx}`. `Valid` means at least one input, a 32-octet txid in each outpoint, and every number and count within 32 bits. It covers both forms.
- `canonical`: for every list of octets `bs`, whenever `parse(bs) == Some{tx}`, `serialize(tx) == bs`. Parse accepts only the octets that serialize makes, so two different octet strings never parse to the same transaction.

`serialize.bytes` and `parse.bytes` convert through `Bytes.to_string` and `Bytes.from_string`, whose round trips `bytes` proves. The hashes are foreign code, so no law covers them. `check.bend` checks the block 170 transaction and the BIP143 native P2WPKH transaction against txids and wtxids from python-bitcoinlib, and runs seven rejection cases.

`bench/` compares Bend with Rust, Bun, and Python.
