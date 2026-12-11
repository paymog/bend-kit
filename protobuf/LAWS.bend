import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ./protobuf.bend as P
import ./depth-proof.bend as D
import ./state-view-proof.bend as V
import ./group-rejection-proof.bend as Reject
import ./roundtrip-proof.bend as Wire

# Valid field numbers, canonical blob buffers, and representable wire size
# and group depth guarantee that encoding and decoding recover the fields.
law field_list_roundtrip:
  for -fs: List<&1, P.Field>
  for +max_size: U32
  for +depth: Nat
  for valid: Wire.Representable(fs, max_size, depth)
  {Result.bind(&2, &1, P.Error, B.Bytes, List<&1, P.Field>, P.encode(fs, max_size, depth), b => P.decode(b, max_size, depth)) ==
    Done{fs} : Result<&2, &1, P.Error, List<&1, P.Field>>}

# Every accepted input, including legal non-minimal varints, can be
# re-encoded within the same limits and decodes to the same fields.
law accepted_input_normalizes:
  for b: B.Bytes
  for +max_size: U32
  for +depth: Nat
  for -fs: List<&1, P.Field>
  for parsed: {P.decode(b, max_size, depth) == Done{fs} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  {Result.bind(&2, &1, P.Error, B.Bytes, List<&1, P.Field>, P.encode(fs, max_size, depth), b => P.decode(b, max_size, depth)) ==
    Done{fs} : Result<&2, &1, P.Error, List<&1, P.Field>>}

# The decoder's group stack never admits a returned tree beyond the caller's depth.
law decoded_group_depth:
  for b: B.Bytes
  for +max_size: U32
  for +depth: Nat
  for -fs: List<&1, P.Field>
  for parsed: {P.decode(b, max_size, depth) == Done{fs} : Result<&2, &1, P.Error, List<&1, P.Field>>}
  D.within(depth, fs)

# After any valid prefix, an unmatched, mismatched, unclosed, or too-deep
# group is refused with the corresponding error.
law rejects_group_errors:
  for b: B.Bytes
  for +max_size: U32
  for +depth: Nat
  for path: List<&2, V.StateView>
  for +reason: Reject.Fault
  for invalid: Reject.input(b, max_size, depth, path, reason)
  {P.decode(b, max_size, depth) == Fail{Reject.error(reason)} : Result<&2, &1, P.Error, List<&1, P.Field>>}
