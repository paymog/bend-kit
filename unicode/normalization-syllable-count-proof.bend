import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import ./normalization-constants-proof.bend as C

def exact() -> {Nat.mul(19n, U32.to_nat(588)) == U32.to_nat(11172) : Nat}:
  +b = U32.to_nat(588)
  +one = N.one_mul(b)
  +two = C.scale_twice(1n, 2n, b, 588, 1176, {==}, one, C.add(588, 588, 1176, {==}, {==}))
  +four = C.scale_twice(2n, 4n, b, 1176, 2352, {==}, two, C.add(1176, 1176, 2352, {==}, {==}))
  +eight = C.scale_twice(4n, 8n, b, 2352, 4704, {==}, four, C.add(2352, 2352, 4704, {==}, {==}))
  +sixteen = C.scale_twice(8n, 16n, b, 4704, 9408, {==}, eight, C.add(4704, 4704, 9408, {==}, {==}))
  +three = C.scale_add(2n, 1n, 3n, b, 1176, 588, 1764, {==}, two, one, C.add(1176, 588, 1764, {==}, {==}))
  C.scale_add(16n, 3n, 19n, b, 9408, 1764, 11172, {==}, sixteen, three, C.add(9408, 1764, 11172, {==}, {==}))
