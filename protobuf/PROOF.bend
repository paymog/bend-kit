import ./LAWS.bend as Laws
import ./decode-depth-proof.bend as Depth
import ./group-rejection-proof.bend as Reject
import ./blob-read-proof.bend as Blob
import ./fixed-read-proof.bend as FixedRead
import ./field-write-proof.bend as FieldWrite
import ./varint-split-proof.bend as VarintSplit
import ./varint-width-proof.bend as VarintWidth
import ./roundtrip-proof.bend as Wire
import ./normalize-proof.bend as Normalize

def Laws.field_list_roundtrip(fs, max_size, depth, valid):
  Wire.roundtrip(fs, max_size, depth, valid)

def Laws.accepted_input_normalizes(b, max_size, depth, fs, parsed):
  Normalize.normalize(b, max_size, depth, fs, parsed)

def Laws.decoded_group_depth(b, max_size, depth, fs, parsed):
  Depth.accepted(b, max_size, depth, fs, parsed, Depth.decode(b, max_size, depth))

def Laws.rejects_group_errors(b, max_size, depth, path, reason, invalid):
  Reject.reject(b, max_size, depth, path, reason, invalid)
