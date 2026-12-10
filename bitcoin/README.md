# bitcoin

```bend
import bend-kit-bitcoin@0.1.1.0/bitcoin.bend as Btc
import bend-kit-bitcoin@0.1.1.0/tx.bend as Tx
import bend-kit-bitcoin@0.1.1.0/sighash.bend as Sig
```

Bitcoin transactions: the legacy serialization and the SegWit serialization of BIP144, with txid and wtxid, and the signature hashes of BIP143 (SegWit v0) and BIP341 (Taproot key path). `tx.bend` is the pure codec and `sighash.bend` the pure signature messages. `bitcoin.bend` adds the hashes through `bend-kit-crypto@0.2.2.2`. All import `bend-kit-bytes@0.3.3.5`.

| def | gives |
|---|---|
| `Tx.serialize.bytes(tx: Tx.Tx) -> Bytes.Bytes` | The BIP144 form when any input has a witness, else the legacy form. |
| `Tx.parse.bytes(b: Bytes.Bytes) -> Maybe<&2, Tx.Tx>` | The transaction, or `None` when the octets are not exactly what `serialize` makes. |
| `Tx.serialize(tx)`, `Tx.parse(xs)` | The same, over a `List<&2, Nat>` of octets. |
| `Tx.serialize.legacy(tx)` | The legacy form, without witnesses. |
| `Btc.hash256(b: Bytes.Bytes)` | Double SHA-256. |
| `Btc.txid(tx)`, `Btc.wtxid(tx)` | `hash256` of the legacy form and of the full form (BIP141), in internal byte order. Block explorers show them reversed. |
| `Btc.sighash.bip143(tx, i, sc, a, t)` | The BIP143 sighash of input `i`, which spends script code `sc` holding amount `a`, with sighash type `t`. |
| `Btc.sighash.bip341(tx, i, prevs, t, annex)` | The BIP341 key path sighash of input `i`. `prevs` are the outputs that the inputs spend, in input order. `annex` is `None` or `Some{octets}` starting with `0x50`. |
| `Sig.bip143(...)`, `Sig.bip341(...)` | The same messages before hashing, as a list of `Raw` pieces and `Hashed` or `Hashed2` pieces (SHA-256 or double SHA-256 of their octets). |

A `Tx` is `Tx{version, inputs, outputs, locktime}`. An input is `TxIn{OutPoint{txid, vout}, script, sequence, witness}`, where `witness` is a list of stack items. An output is `TxOut{Sats{hi, lo}, script}`; the amount is `hi * 2^32 + lo` satoshis, split because a native `Nat` past 2^48 crashes. Octets are `Nat` values below 256.

`parse` refuses:

- trailing octets, and input that ends early;
- a transaction with no inputs;
- the SegWit marker when every witness is empty;
- a CompactSize that a shorter form could hold, and the 9-octet CompactSize form, so sizes stay below 2^32.

These rules make the encoding one-to-one.

The sighash functions fail, instead of signing a fixed value, when:

- input `i` does not exist;
- the type is `SINGLE` and output `i` does not exist (BIP143 would commit zeros for the outputs, and BIP341 refuses it too);
- for BIP341, the type is not `0x00`–`0x03` or `0x81`–`0x83`, `prevs` does not have one output per input (it may differ with `ANYONECANPAY`), or the annex does not start with `0x50`.

## Laws

`LAWS.bend` states universal laws over every input. `PROOF.bend` proves all of them with no unsafe or foreign code (`bend PROOF.bend --verdict` prints `ALL PROOFS CHECK`).

- `roundtrip`: for every `Valid` transaction `tx`, `parse(serialize(tx)) == Some{tx}`. `Valid` means at least one input, a 32-octet txid in each outpoint, and every number and count within 32 bits. It covers both forms.
- `canonical`: for every list of octets `bs`, whenever `parse(bs) == Some{tx}`, `serialize(tx) == bs`. Parse accepts only the octets that serialize makes, so two different octet strings never parse to the same transaction.

The sighash laws say what a signature commits to. A `Hashed` piece stands for its hash, so the laws assume SHA-256 has no collisions.

- `acp_143`, `acp_341`: with `ANYONECANPAY`, the message stays the same when every other input (and, for BIP341, every other spent output) changes.
- `none_143`, `none_341`: with `NONE`, the message stays the same when the outputs change.
- `single_143`, `single_341`: with `SINGLE`, the message stays the same when any output other than output `i` changes.
- `commits_143`: two equal BIP143 messages for the same input sign the same script code and the same amount.
- `commits_341`: two equal BIP341 messages for the same input spend the same output, with the same amount and script.

`serialize.bytes` and `parse.bytes` convert through `Bytes.to_string` and `Bytes.from_string`, whose round trips `bytes` proves. The hashes are foreign code, so no law covers them. `check.bend` checks the block 170 transaction and the BIP143 native P2WPKH transaction against txids and wtxids from python-bitcoinlib, and runs seven rejection cases. It checks the BIP143 native P2WPKH sighash, every key path `sigHash` in BIP341 `wallet-test-vectors.json`, and four refused messages.

`bench/` compares Bend with Rust, Bun, and Python.
