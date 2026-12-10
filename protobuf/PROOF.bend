import ./LAWS.bend as Laws
import ./decode-depth-proof.bend as Depth
import ./group-rejection-proof.bend as Reject

def Laws.decoded_group_depth(b, max_size, depth, fs, parsed):
  Depth.accepted(b, max_size, depth, fs, parsed, Depth.decode(b, max_size, depth))

def Laws.rejects_group_errors(b, max_size, depth, path, reason, invalid):
  Reject.reject(b, max_size, depth, path, reason, invalid)

def Laws.varint_roundtrip():
  {==}

def Laws.uint64_boundary_roundtrip():
  {==}

def Laws.field_number_boundary_roundtrip():
  {==}

def Laws.fixed32_roundtrip():
  {==}

def Laws.fixed64_roundtrip():
  {==}

def Laws.packed_bytes_roundtrip():
  {==}

def Laws.group_roundtrip():
  {==}

def Laws.incomplete_varint():
  {==}

def Laws.overflowing_varint():
  {==}

def Laws.invalid_tag():
  {==}
