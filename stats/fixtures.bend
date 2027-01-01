# Fixed inputs with reference outputs, run as compiled assertions by check.bend.
import Base
import bend-kit-f64@0.1.6.0/f64.bend as F
import ./stats.bend as S

def fx.if(same: Bool, name: String, got: String, want: String) -> IO(Unit):
  match same:
    case True{}:
      do IO<Unit>:
        return Unit{}
    case False{}:
      IO.die(Unit, 1, "FAIL " ++ name ++ " gave " ++ got ++ ", want " ++ want)

def fx(name: String, +got: String, +want: String) -> IO(Unit):
  fx.if(String.eq(got, want), name, got, want)

def show.f(x: F.F64) -> String:
  match x:
    case F.F64{hi, lo}:
      U32.show(hi) ++ ":" ++ U32.show(lo)

def show.mf(m: Maybe<&2, F.F64>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some " ++ show.f(x)

def show.fit(m: Maybe<&2, S.Fit>) -> String:
  match m:
    case None{}:
      "None"
    case Some{S.Fit{slope, intercept}}:
      "Fit " ++ show.f(slope) ++ " " ++ show.f(intercept)

def show.mu(m: Maybe<&2, U32>) -> String:
  match m:
    case None{}:
      "None"
    case Some{x}:
      "Some " ++ U32.show(x)

def show.counts(xs: List<&2, U32>) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{h, t}:
      U32.show(h) ++ " " ++ show.counts(t)

def n(k: U32) -> F.F64:
  F.F64.from_u32(k)

def bits(hi: U32, lo: U32) -> F.F64:
  F.F64{hi, lo}

# Sorted, this is 2 4 4 4 5 5 7 9: mean 5, population variance 4.
def data() -> List<&2, F.F64>:
  [n(5), n(2), n(9), n(4), n(7), n(4), n(5), n(4)]

def ten() -> List<&2, F.F64>:
  [n(1), n(2), n(3), n(4), n(5), n(6), n(7), n(8), n(9), n(10)]

# Put the middle ranks on either side of a prefix boundary, or among ties.
def pad(k: Nat, middle: List<&2, F.F64>) -> List<&2, F.F64>:
  match k:
    case 0n:
      middle
    case 1n+p:
      F.F64.neg(n(1)) <> n(3) <> pad(p, middle)

def run.part0() -> IO(Unit):
  do IO<Unit>:
    fx("sum", show.f(S.Stats.sum(data())), show.f(n(40)))
    fx("mean", show.mf(S.Stats.mean(data())), show.mf(Some{n(5)}))
    # At 2^53, adding one rounds back down before cancellation.
    fx("mean_round_order", show.mf(S.Stats.mean([bits(1128267776, 0), n(1), bits(3275751424, 0)])), show.mf(Some{n(0)}))
    fx("pvariance", show.mf(S.Stats.pvariance(data())), show.mf(Some{n(4)}))
    # 32 / 7, rounded: 4.571428571428571.
    fx("variance", show.mf(S.Stats.variance(data())), show.mf(Some{bits(1074940196, 2454267026)}))
    fx("pstdev", show.mf(S.Stats.pstdev(data())), show.mf(Some{bits(1073741824, 0)}))
    fx("stdev", show.mf(S.Stats.stdev(data())), show.mf(Some{bits(1073814222, 3848283178)}))
    fx("median_even", show.mf(S.Stats.median(data())), show.mf(Some{bits(1074921472, 0)}))
    fx("median_odd", show.mf(S.Stats.median([n(3), n(1), n(2)])), show.mf(Some{n(2)}))
    fx("median_prefix_boundary", show.mf(S.Stats.median(pad(2049n, []))), show.mf(Some{n(1)}))
    fx("median_signed_zero", show.mf(S.Stats.median(pad(2048n, [n(0), bits(2147483648, 0), n(0)]))), show.mf(Some{bits(2147483648, 0)}))
    fx("quartile_low", show.mf(S.Stats.quantile(data(), 1, 4)), show.mf(Some{n(4)}))
    # Rank 5.25: 5 + 0.25 * (7 - 5).
    fx("quartile_high", show.mf(S.Stats.quantile(data(), 3, 4)), show.mf(Some{bits(1075183616, 0)}))
    fx("quantile_min", show.mf(S.Stats.quantile(data(), 0, 1)), show.mf(Some{n(2)}))
    fx("quantile_max", show.mf(S.Stats.quantile(data(), 1, 1)), show.mf(Some{n(9)}))
    # Rank 8.1: 9 + 0.1 * (10 - 9), as NumPy gives 9.1.
    fx("percentile_90", show.mf(S.Stats.quantile(ten(), 90, 100)), show.mf(Some{bits(1075983155, 858993459)}))
    fx("quantile_past_one", show.mf(S.Stats.quantile(data(), 5, 4)), show.mf(None{}))
    fx("quantile_zero_q", show.mf(S.Stats.quantile(data(), 0, 0)), show.mf(None{}))
    fx("quantile_big_q", show.mf(S.Stats.quantile(data(), 1, 65537)), show.mf(None{}))
    # 10 lands in the closed last bin; 11 and -1 land in no bin.
    fx("histogram", show.counts(S.Stats.histogram([n(0), n(2), n(4), n(6), n(8), n(10)], [n(10), n(11), F.F64.neg(n(1)), n(5), n(2), n(9), n(4), n(7), n(4), n(5), n(4)])), show.counts([0, 1, 5, 1, 2]))
    fx("regression_exact", show.fit(S.Stats.linear_regression([n(1), n(2), n(3), n(4)], [n(3), n(5), n(7), n(9)])), show.fit(Some{S.Fit{n(2), n(1)}}))
    # Python's statistics.linear_regression gives slope 0.6 and intercept 2.2.
    fx("regression", show.fit(S.Stats.linear_regression([n(1), n(2), n(3), n(4), n(5)], [n(2), n(4), n(5), n(4), n(5)])), show.fit(Some{S.Fit{bits(1071854387, 858993459), bits(1073846681, 2576980378)}}))
    fx("regression_flat_x", show.fit(S.Stats.linear_regression([n(3), n(3)], [n(1), n(2)])), show.fit(None{}))
    fx("regression_lengths", show.fit(S.Stats.linear_regression([n(1), n(2), n(3)], [n(1), n(2)])), show.fit(None{}))
    fx("gcd", U32.show(S.U32.gcd(12, 18)), U32.show(6))
    # The longest Euclid run below 2^32: consecutive Fibonacci numbers.
    fx("gcd_fib", U32.show(S.U32.gcd(2971215073, 1836311903)), U32.show(1))
    fx("lcm", show.mu(S.U32.lcm(4, 6)), show.mu(Some{12}))
    fx("lcm_max", show.mu(S.U32.lcm(65535, 65537)), show.mu(Some{4294967295}))
    fx("isqrt_below", U32.show(S.U32.isqrt(15)), U32.show(3))
    fx("isqrt_square", U32.show(S.U32.isqrt(16)), U32.show(4))
    fx("isqrt_max", U32.show(S.U32.isqrt(4294967295)), U32.show(65535))
    fx("histogram_nan", show.counts(S.Stats.histogram([n(0), n(1)], [F.F64.nan(), n(0), n(1)])), show.counts([2]))
    fx("histogram_duplicate_edges", show.counts(S.Stats.histogram([n(0), n(1), n(1), n(2)], [n(0), n(1), n(2)])), show.counts([1, 0, 2]))

def run() -> IO(Unit):
  do IO<Unit>:
    run.part0()
    IO.print("PASS 33 fixtures")
