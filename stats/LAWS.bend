import Base
import bend-kit-f64@0.1.4.0/f64.bend as F
import ./stats.bend as S
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/lemmas.bend as L
import ./histogram-mass-proof.bend as HistMass
import ./histogram-public-proof.bend as Hist

def n(k: U32) -> F.F64:
  F.F64.from_u32(k)

def bits(hi: U32, lo: U32) -> F.F64:
  F.F64{hi, lo}

# Sorted, this is 2 4 4 4 5 5 7 9: mean 5, population variance 4.
def data() -> List<&2, F.F64>:
  [n(5), n(2), n(9), n(4), n(7), n(4), n(5), n(4)]

def ten() -> List<&2, F.F64>:
  [n(1), n(2), n(3), n(4), n(5), n(6), n(7), n(8), n(9), n(10)]

law sum:
  {S.Stats.sum(data()) == n(40) : F.F64}

law mean:
  {S.Stats.mean(data()) == Some{n(5)} : Maybe<&2, F.F64>}

law pvariance:
  {S.Stats.pvariance(data()) == Some{n(4)} : Maybe<&2, F.F64>}

# 32 / 7, rounded: 4.571428571428571.
law variance:
  {S.Stats.variance(data()) == Some{bits(1074940196, 2454267026)} : Maybe<&2, F.F64>}

law pstdev:
  {S.Stats.pstdev(data()) == Some{bits(1073741824, 0)} : Maybe<&2, F.F64>}

law stdev:
  {S.Stats.stdev(data()) == Some{bits(1073814222, 3848283178)} : Maybe<&2, F.F64>}

law median_even:
  {S.Stats.median(data()) == Some{bits(1074921472, 0)} : Maybe<&2, F.F64>}

law median_odd:
  {S.Stats.median([n(3), n(1), n(2)]) == Some{n(2)} : Maybe<&2, F.F64>}

law quartile_low:
  {S.Stats.quantile(data(), 1, 4) == Some{n(4)} : Maybe<&2, F.F64>}

# Rank 5.25: 5 + 0.25 * (7 - 5).
law quartile_high:
  {S.Stats.quantile(data(), 3, 4) == Some{bits(1075183616, 0)} : Maybe<&2, F.F64>}

law quantile_min:
  {S.Stats.quantile(data(), 0, 1) == Some{n(2)} : Maybe<&2, F.F64>}

law quantile_max:
  {S.Stats.quantile(data(), 1, 1) == Some{n(9)} : Maybe<&2, F.F64>}

# Rank 8.1: 9 + 0.1 * (10 - 9), as NumPy gives 9.1.
law percentile_90:
  {S.Stats.quantile(ten(), 90, 100) == Some{bits(1075983155, 858993459)} : Maybe<&2, F.F64>}

law quantile_past_one:
  {S.Stats.quantile(data(), 5, 4) == None{} : Maybe<&2, F.F64>}

law quantile_zero_q:
  {S.Stats.quantile(data(), 0, 0) == None{} : Maybe<&2, F.F64>}

law quantile_big_q:
  {S.Stats.quantile(data(), 1, 65537) == None{} : Maybe<&2, F.F64>}

# 10 lands in the closed last bin; 11 and -1 land in no bin.
law histogram:
  {S.Stats.histogram([n(0), n(2), n(4), n(6), n(8), n(10)], [n(10), n(11), F.F64.neg(n(1)), n(5), n(2), n(9), n(4), n(7), n(4), n(5), n(4)]) == [0, 1, 5, 1, 2] : List<&2, U32>}

law regression_exact:
  {S.Stats.linear_regression([n(1), n(2), n(3), n(4)], [n(3), n(5), n(7), n(9)]) == Some{S.Fit{n(2), n(1)}} : Maybe<&2, S.Fit>}

# Python's statistics.linear_regression gives slope 0.6 and intercept 2.2.
law regression:
  {S.Stats.linear_regression([n(1), n(2), n(3), n(4), n(5)], [n(2), n(4), n(5), n(4), n(5)]) == Some{S.Fit{bits(1071854387, 858993459), bits(1073846681, 2576980378)}} : Maybe<&2, S.Fit>}

law regression_flat_x:
  {S.Stats.linear_regression([n(3), n(3)], [n(1), n(2)]) == None{} : Maybe<&2, S.Fit>}

law regression_lengths:
  {S.Stats.linear_regression([n(1), n(2), n(3)], [n(1), n(2)]) == None{} : Maybe<&2, S.Fit>}

law gcd:
  {S.U32.gcd(12, 18) == 6 : U32}

# The longest Euclid run below 2^32: consecutive Fibonacci numbers.
law gcd_fib:
  {S.U32.gcd(2971215073, 1836311903) == 1 : U32}

law lcm:
  {S.U32.lcm(4, 6) == Some{12} : Maybe<&2, U32>}

law lcm_max:
  {S.U32.lcm(65535, 65537) == Some{4294967295} : Maybe<&2, U32>}

law isqrt_below:
  {S.U32.isqrt(15) == 3 : U32}

law isqrt_square:
  {S.U32.isqrt(16) == 4 : U32}

law isqrt_max:
  {S.U32.isqrt(4294967295) == 65535 : U32}

law histogram_nan:
  {S.Stats.histogram([n(0), n(1)], [F.F64.nan(), n(0), n(1)]) == [2] : List<&2, U32>}

law histogram_duplicate_edges:
  {S.Stats.histogram([n(0), n(1), n(1), n(2)], [n(0), n(1), n(2)]) == [1, 0, 2] : List<&2, U32>}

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
