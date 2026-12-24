# ZIP reader

```bend
import bend-kit-archive@0.9.0.0/archive.bend as Archive
import bend-kit-archive@0.9.0.0/read.bend as Read
```

`archive.bend` checks ZIP headers and CRC-32 without foreign effects. It imports `bend-kit-bytes@0.4.0.0` for `Bytes` and `bend-kit-hash@0.4.0.0` for CRC-32.

`Read.read(max, input)` reads a ZIP archive from `Bytes.Bytes`. It returns entries in central-directory order. Each `Read.Entry` holds the raw byte name, decoded byte data, compression method, and CRC-32. The reader never extracts paths or writes files.

The reader supports stored (0) and DEFLATE (8) entries. It checks central-directory and local-header bounds, the decoded size, and CRC-32. `max` limits the total decoded data across entries. An archive above the limit fails with code 27; malformed or unsupported ZIP features fail with code 22 and a reason. ZIP64, encryption, and multi-disk archives are not supported.

`Archive.crc32` uses `bend-kit-hash` for the ZIP CRC-32. It accepts the same `Bytes.Bytes` type as `Read.read`.

`Archive.headers(input)` returns the input buffer and validated headers. It does not decode entry data. `read.bend` uses `bend-kit-zlib@0.8.0.0/native.bend` to decode DEFLATE entries. The host must provide libz (`BEND_LIBZ`).

Run `../scripts/check.sh archive` for the proof and runtime fixtures. Run `python3 bench/run.py` from this directory to compare checksums and throughput with C and Python.
