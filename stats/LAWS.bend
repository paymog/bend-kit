import Base
import bend-kit-f64@0.1.4.0/f64.bend as F
import ./stats.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/lemmas.bend as L
import ./histogram-mass-proof.bend as HistMass
import ./histogram-public-proof.bend as Hist

def Divides(+d: Nat, +n: Nat) -> Data:
  {Nat.mod(n, d) == 0n : Nat}

law gcd_divides:
  for +a: U32
  for +b: U32
  Divides(U32.to_nat(S.U32.gcd(a, b)), U32.to_nat(a)) &
    Divides(U32.to_nat(S.U32.gcd(a, b)), U32.to_nat(b))

law gcd_greatest:
  for +a: U32
  for +b: U32
  for +d: Nat
  for ha: Divides(d, U32.to_nat(a))
  for hb: Divides(d, U32.to_nat(b))
  Divides(d, U32.to_nat(S.U32.gcd(a, b)))

def CommonMultiple(+a: U32, +b: U32, result: Maybe<&2, U32>) -> Type:
  match result:
    case None{}:
      Unit
    case Some{+m}:
      Divides(U32.to_nat(a), U32.to_nat(m)) & Divides(U32.to_nat(b), U32.to_nat(m))

law lcm_divisible:
  for +a: U32
  for +b: U32
  CommonMultiple(a, b, S.U32.lcm(a, b))

def missing(result: Maybe<&2, U32>) -> Bool:
  match result:
    case None{}: True{}
    case Some{_}: False{}

law lcm_overflow_iff:
  for +a: U32
  for +b: U32
  for +limit: Nat
  for word_limit: {limit == L.pow2(32n) : Nat}
  {missing(S.U32.lcm(a, b)) == Nat.is_le(limit,
    Nat.div(Nat.mul(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(S.U32.gcd(a, b)))) : Bool}

def LeastMultiple(+c: Nat, result: Maybe<&2, U32>) -> Type:
  match result:
    case None{}:
      Unit
    case Some{+m}:
      Divides(U32.to_nat(m), c)

law lcm_least:
  for +a: U32
  for +b: U32
  for +c: Nat
  for ha: Divides(U32.to_nat(a), c)
  for hb: Divides(U32.to_nat(b), c)
  LeastMultiple(c, S.U32.lcm(a, b))

def SqrtBounds(+n: Nat, +r: Nat) -> Type:
  N.le(Nat.mul(r, r), n) & N.lt(n, Nat.mul(1n+r, 1n+r))

law isqrt_bounds:
  for +n: U32
  SqrtBounds(U32.to_nat(n), U32.to_nat(S.U32.isqrt(n)))

# Keep both the array size and the per-bin counters in U32 range.
law histogram_conservation:
  for +edges: List<&2, F.F64>
  for +xs: List<&2, F.F64>
  for +edge_limit: Nat
  for +sample_limit: Nat
  for edge_word: {edge_limit == L.pow2(31n) : Nat}
  for sample_word: {sample_limit == L.pow2(32n) : Nat}
  for edges_fit: N.le(List.length(&2, F.F64, edges), edge_limit)
  for samples_fit: N.lt(List.length(&2, F.F64, xs), sample_limit)
  {HistMass.mass(S.Stats.histogram(edges, xs)) == Hist.expected(edges, xs) : Nat}
