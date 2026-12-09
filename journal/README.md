# journal

An append-only journal: checksummed frames, fsync'd appends, and crash recovery of the committed prefix. Use one to keep local state durable, such as a task list, a queue's progress, or applied commands.

```bend
import bend-kit-journal@0.4.0.3/journal.bend as J
```

It imports `bend-kit-hash@0.3.2.4` and `bend-kit-bytes@0.3.3.3`. Payloads are that version's `Bytes`.

## Example

A durable task list. Each record is `add <task>` or `done <task>`, and `open` folds them into the open tasks.

```bend
import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-journal@0.4.0.3/journal.bend as J

def without(xs: List<&2, String>, +x: String) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, t}:
      +rest = without(t, x)
      Bool.pick(List<&2, String>, String.eq(h, x), rest, Con{h, rest})

def task(ts: List<&2, String>, p: Bytes.Bytes) -> List<&2, String>:
  +open = ts
  +s = Bytes.to_string(p)
  Bool.pick(List<&2, String>, String.starts_with(s, "add "), List.append(&2, String, open, [String.drop(s, 4n)]),
    Bool.pick(List<&2, String>, String.starts_with(s, "done "), without(open, String.drop(s, 5n)), open))

def added(r: J.Journal & Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  match r:
    case (j, x):
      do IO<Unit>:
        J.close(j)
        u : Unit <- IO.try(Unit, IO.pure(Result<&1, &1, U32 & String, Unit>, x))
        return Unit{}

def opened(a: J.Journal & List<&2, String>) -> IO(Unit):
  match a:
    case (j, ts):
      do IO<Unit>:
        IO.print("open: " ++ String.join(ts, ", "))
        r : J.Journal & Result<&1, &1, U32 & String, Unit> <- J.append(j, Bytes.from_string("add write the docs"))
        added(r)

def main() -> IO(Unit):
  do IO<Unit>:
    a : J.Journal & List<&2, String> <- IO.try(J.Journal & List<&2, String>, J.open(~List<&2, String>, ~task, "tasks.journal", 1024, 16777216, Nil{}))
    opened(a)
```

Each run prints the open tasks and adds one. The record is on disk when `append` answers `Done`.

## API

| def | does |
|---|---|
| `open(~A, ~step, path, max, limit, acc)` | Opens or creates `path`, then folds `step` over its committed records from `acc`. Answers `Done{(journal, state)}`. |
| `append(j, p)` | Writes `p` as one frame, then fsyncs. Answers `Done` once the frame is durable. |
| `close(j)` | Closes the file. |
| `frame(p)` | The octets that `append(j, p)` writes. |
| `replay.bytes(~A, ~step, max, b, acc)` | The pure fold that `open` runs over a buffer. Answers `Replay{state, tail, Cur{b, end}}`. |

Import `bend-kit-journal@0.4.0.3/pure.bend` for `frame`, `replay.bytes`, `Tail`, `Step`, `Recovery`, `Replay`, `Cur`, the generic decoder, and the list model. Import `journal.bend` for `Journal` and file operations.

`max` caps a record's length in octets. `limit` caps the file size that `open` reads. `open` fails when:

- the file is larger than `limit`: `EFBIG`.
- a frame is corrupt: `EINVAL` (22), with the frame's offset and why. The file is not changed.

`append` fails without a write for a record over `max` (22), or when the file would reach 4 GiB (27). After any other failure, the journal refuses appends until you close and reopen it.

## Format

A frame is one record and one commit:

| octets | field |
|---|---|
| 0–3 | `len`, u32 little-endian |
| 4–7 | `U32.not(len)` |
| 8–11 | CRC-32 (ISO-HDLC, as zlib) of the payload |
| 12– | `len` payload octets |

Recovery reads frames from offset 0. Each one ends in one of four ways:

| ends with | tail | open does |
|---|---|---|
| no octets left | `Clean` | answers |
| fewer octets than the frame needs | `Torn` | truncates the file to the last whole frame, fsyncs, and answers |
| length fields that disagree, a length over `max`, or a CRC mismatch | `Corrupt{why}` | fails and leaves the file as it is |

Both length fields are checked before the payload is awaited. So a damaged length is `Corrupt`, not a torn tail that would cut off the frames after it.

## Laws

`LAWS.bend` states the recovery guarantees and `PROOF.bend` proves them. The headline laws cover the shipped `frame` and `replay.bytes`; file effects are outside the proofs.

| law | claim |
|---|---|
| `roundtrip` | Replaying a complete log written by `frame` applies every record in order and ends `Clean` at the log's length. |
| `torn` | At every byte cut of a log written by `frame`, replay applies just the complete records and stops at their final offset. It reports `Torn` inside a frame and `Clean` at a boundary, including the empty prefix. |
| `replay` | On arbitrary canonical `Bytes`, replay is a left fold over the model's recovered records, in order, with the same tail and committed offset. |
| `replay_bytes` | The byte reader and symbolic list decoder agree on applied payloads, tail status, and committed byte offset. |
| `bad_sum` | In the model, a whole frame whose payload fails its CRC is `Corrupt` at its offset, whatever follows it. |
| `bad_len` | In the model, length fields that disagree are `Corrupt` at their offset, whatever follows them. |
| `over_max` | In the model, a length over `max` is `Corrupt` at its offset, whatever follows it. |
| `slices` | In the model, the input is each recovered record after a header, in order, followed by the remaining input. |

The wire lift turns each complete little-endian header field into the model's four-cell form: its value followed by three zeros. It preserves offsets and leaves payload octets alone. The proofs also relate `Hash.crc32` to the model's `Hash.crc.byte` fold. A cut inside a header need not lift to the model's literal header prefix; the guarantee is that recovery sees the same committed records, tail, and offset.

## Trust boundary

- **Failure model.** A crash leaves a prefix of the octets written. Appends land at the end of the file (`O_APPEND`) and are not reordered. Under that model, a crash during an append gives `Torn`, and every frame before it is whole. A file system that leaves garbage or zeros after a crash (ext4 `data=writeback`, for example) can give `Corrupt` instead. `open` then refuses the file rather than guess. Zeros are `Corrupt`, because `len` 0 needs `U32.not(0)` beside it.
- **Durability.** `append` answers `Done` only after `fsync` returns. The C lane uses `F_FULLFSYNC` on macOS and falls back to `fsync` when the file system refuses it. The JS lane (`bend file.bend`, `-o x.js`) calls `fsync`, which on macOS does not flush the drive's cache. `open` fsyncs the file's directory, so a new file's name is durable too. A device or file system that lies about `fsync` breaks the guarantee.
- **What the tests show.** `check.bend` restarts the process, cuts a real file, and reopens it. That shows recovery and truncation, not power-loss durability. Power-loss durability rests on `fsync` and the device.
- **Checksums.** CRC-32 detects accidental damage: every burst of up to 32 bits, and other errors with probability about 1 − 2⁻³². It does not resist a deliberate change. Anyone who can write the file can forge a frame.
- **After a failed append.** The frame may be partly or wholly on disk, so it may or may not come back at the next open. The journal refuses appends until it is reopened. Then recovery decides: a whole frame is kept, and a torn frame is cut off.
- **One writer.** Nothing locks the file. Two processes appending to one journal can interleave frames.
- **Size.** Offsets are `U32`, so a journal stays under 4 GiB. `open` reads the whole file into memory.

## Checks

`bend check.bend` runs the pure checks and the file scenario on the JS lane. `scripts/native-check.sh journal` runs the same file natively. The pure checks:

- every cut of a 3-record log, at all 50 offsets, recovers exactly its committed prefix;
- damaged payloads, damaged lengths, lengths over `max`, and zero-filled tails are each `Corrupt`;
- frame octets match the format above.

The file scenario appends and reopens the task list, adds a torn append by hand, then reopens and appends again. It then overwrites the file with a corrupt frame and confirms that `open` refuses it twice with the same error. `bench/` times recovery against C, Rust, Python, and JavaScript. See [bench/README.md](bench/README.md).
