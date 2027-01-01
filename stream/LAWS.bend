import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./pure.bend as Stream
import ./copy-model.bend as Model

# Successful reads and writes only. The runtime uses the same request and read action.
law copy_prefix:
  for +chunk: U32
  for +cap: U32
  for +src: List<&2, Model.Octets()>
  for valid: {Stream.chunk.valid(chunk) == True{} : Bool}
  {Model.copy(chunk, cap, src) == Model.expected(U32.to_nat(cap), Model.flatten(src)) : Model.Copy}

law request_bounds:
  for +chunk: U32
  for +remaining: U32
  for valid: {Stream.chunk.valid(chunk) == True{} : Bool}
  for +positive: N.lt(0n, U32.to_nat(remaining))
  N.lt(0n, U32.to_nat(Stream.request(chunk, remaining))) &
    N.le(U32.to_nat(Stream.request(chunk, remaining)), U32.to_nat(chunk)) &
    N.le(U32.to_nat(Stream.request(chunk, remaining)), U32.to_nat(remaining))
