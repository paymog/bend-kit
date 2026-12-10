import Base
import ./check.bend as Check
import bend-kit-bytes@0.3.3.3/bytes.bend as B
import ./protobuf.bend as P
import ./depth-proof.bend as D
import ./state-view-proof.bend as V
import ./group-rejection-proof.bend as Reject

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

law varint_roundtrip:
  {Check.roundtrip("089601") == "089601" : String}

law uint64_boundary_roundtrip:
  {Check.roundtrip("08ffffffffffffffffff01") == "08ffffffffffffffffff01" : String}

law field_number_boundary_roundtrip:
  {Check.roundtrip("f8ffffff0f01") == "f8ffffff0f01" : String}

law fixed32_roundtrip:
  {Check.roundtrip("0d78563412") == "0d78563412" : String}

law fixed64_roundtrip:
  {Check.roundtrip("091032547698badcfe") == "091032547698badcfe" : String}

law packed_bytes_roundtrip:
  {Check.roundtrip("0a030080ff") == "0a030080ff" : String}

law group_roundtrip:
  {Check.roundtrip("0b1096010c") == "0b1096010c" : String}

law incomplete_varint:
  {Check.roundtrip("0880") == "incomplete" : String}

law overflowing_varint:
  {Check.roundtrip("08ffffffffffffffffff02") == "malformed" : String}

law invalid_tag:
  {Check.roundtrip("00") == "malformed" : String}
