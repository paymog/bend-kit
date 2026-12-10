import Base
import ./random.bend as Rand
import bend-mathlib@0.8.0.0/nat.bend as MNat

# n draws of f, where xr is the next draw.
def draws.go(~f: Rand.Rng -> U32 & Rand.Rng, n: Nat, xr: U32 & Rand.Rng) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      (x, r) = xr
      x <> draws.go(~f, p, f(r))

def draws(~f: Rand.Rng -> U32 & Rand.Rng, n: Nat, r: Rand.Rng) -> List<&2, U32>:
  draws.go(~f, n, f(r))

def perm(xr: List<&2, U32> & Rand.Rng) -> List<&2, U32>:
  (xs, r) = xr
  xs

law next_reference:
  {draws(~Rand.next, 4n, Rand.from_state(1, 2, 3, 4)) == [11520, 0, 5927040, 70819200] : List<&2, U32>}

# xoshiro128** 1.1 reference order: https://prng.di.unimi.it/xoshiro128starstar.c
def reference.rotate(+x: U32, +k: Nat) -> U32:
  U32.or(U32.shln(x, k), U32.shrn(x, Nat.sub(32n, k)))

def reference.next(r: Rand.Rng) -> U32 & Rand.Rng:
  match r:
    case Rand.Rng{+s0, +s1, +s2, +s3}:
      +out = U32.mul(reference.rotate(U32.mul(s1, 5), 7n), 9)
      +t = U32.shln(s1, 9n)
      +s2x = U32.xor(s2, s0)
      +s3x = U32.xor(s3, s1)
      +s1x = U32.xor(s1, s2x)
      +s0x = U32.xor(s0, s3x)
      (out, Rand.Rng{s0x, s1x, U32.xor(s2x, t), reference.rotate(s3x, 11n)})

law xoshiro_reference_stream:
  for n: Nat
  for +state: Rand.Rng
  {draws(~Rand.next, n, state) == draws(~reference.next, n, state) : List<&2, U32>}

law seed_stream:
  {draws(~Rand.next, 4n, Rand.seed(42)) == [660444221, 3652823732, 77672526, 910233633] : List<&2, U32>}

def value(draw: U32 & Rand.Rng) -> U32:
  (x, r) = draw
  x

law below_bound:
  for n: U32
  for r: Rand.Rng
  for positive: MNat.lt(0n, U32.to_nat(n))
  MNat.lt(U32.to_nat(value(Rand.below(n, r))), U32.to_nat(n))

# 2^32 mod 3e9 is 1294967296, so this bound rejects draws below it.
law below_large:
  {draws(~(r => Rand.below(3000000000, r)), 4n, Rand.seed(7))
    == [993689120, 1089369890, 1706118055, 2746022466] : List<&2, U32>}

def InRange(+lo: U32, +hi: U32, draw: U32 & Rand.Rng) -> Type:
  +x = U32.to_nat(value(draw))
  MNat.le(U32.to_nat(lo), x) & MNat.lt(x, U32.to_nat(hi))

law range_bound:
  for lo: U32
  for hi: U32
  for r: Rand.Rng
  for ordered: MNat.lt(U32.to_nat(lo), U32.to_nat(hi))
  InRange(lo, hi, Rand.range(lo, hi, r))

law shuffle_nil:
  for r: Rand.Rng
  {Rand.shuffle(~U32, Nil{}, r) == (Nil{}, r) : List<&2, U32> & Rand.Rng}

law shuffle_one:
  for r: Rand.Rng
  {Rand.shuffle(~U32, [7], r) == ([7], r) : List<&2, U32> & Rand.Rng}

law shuffle_eight:
  {perm(Rand.shuffle(~U32, [1, 2, 3, 4, 5, 6, 7, 8], Rand.seed(42)))
    == [2, 5, 3, 7, 4, 1, 8, 6] : List<&2, U32>}
