# Descriptive statistics over F64 lists, and U32 gcd, lcm, and integer square root. Source: https://github.com/paymog/bend-kit/tree/main/stats
import Base
import bend-kit-f64@0.1.6.0/f64.bend as F

def Stats.length(xs: List<&2, F.F64>, n: U32) -> U32:
  match xs:
    case Nil{}:
      n
    case Con{x, rest}:
      Stats.length(rest, (n + 1 : U32))

# Specialize the fold so mean can release each cell as it goes, while
# variance borrows the list for its second pass.
def Stats.sum.go(~T: Type, ~finish: F.F64 -> U32 -> T, xs: List<&2, F.F64>, acc: F.Parts, n: U32) -> T:
  match xs:
    case Nil{}:
      finish(F.Parts.finish(acc), n)
    case Con{x, rest}:
      Stats.sum.go(~T, ~finish, rest, F.Parts.add(acc, x), (n + 1 : U32))

# Left to right, with no compensation. Parts rounds after each addition, as F64.add does.
def Stats.sum(xs: List<&2, F.F64>) -> F.F64:
  Stats.sum.go(~F.F64, ~(s => n => s), xs, F.F64.parts(F.F64.zero()), 0)

def Stats.avg.of(s: F.F64, n: U32) -> F.F64:
  F.F64.div(s, F.F64.from_u32(n))

def Stats.avg(xs: List<&2, F.F64>) -> F.F64:
  Stats.sum.go(~F.F64, ~Stats.avg.of, xs, F.F64.parts(F.F64.zero()), 0)

def Stats.mean(xs: List<&2, F.F64>) -> Maybe<&2, F.F64>:
  match xs:
    case Nil{}:
      None{}
    case Con{h, t}:
      Some{Stats.avg(Con{h, t})}

# The sum of (x - m)^2.
def Stats.ss.go(xs: List<&2, F.F64>, +m: F.F64, acc: F.Parts) -> F.F64:
  match xs:
    case Nil{}:
      F.Parts.finish(acc)
    case Con{x, t}:
      +d = F.F64.sub(x, m)
      Stats.ss.go(t, m, F.Parts.add(acc, F.F64.mul(d, d)))

def Stats.variance.finish(xs: List<&2, F.F64>, correction: U32, r: F.F64 & U32) -> F.F64:
  (s, +n) = r
  m = Stats.avg.of(s, n)
  F.F64.div(Stats.ss.go(xs, m, F.F64.parts(F.F64.zero())), F.F64.from_u32((n - correction : U32)))

def Stats.variance.of(+xs: List<&2, F.F64>, correction: U32) -> F.F64:
  Stats.variance.finish(xs, correction, Stats.sum.go(~(F.F64 & U32), ~(s => n => (s, n)), xs, F.F64.parts(F.F64.zero()), 0))

def Stats.pvariance(xs: List<&2, F.F64>) -> Maybe<&2, F.F64>:
  match xs:
    case Nil{}:
      None{}
    case Con{h, t}:
      Some{Stats.variance.of(Con{h, t}, 0)}

def Stats.variance(xs: List<&2, F.F64>) -> Maybe<&2, F.F64>:
  match xs:
    case Nil{}:
      None{}
    case Con{h, Nil{}}:
      None{}
    case Con{h, Con{h2, t}}:
      Some{Stats.variance.of(Con{h, Con{h2, t}}, 1)}

def Stats.pstdev(xs: List<&2, F.F64>) -> Maybe<&2, F.F64>:
  do Maybe<&2, F.F64>:
    v : F.F64 <- Stats.pvariance(xs)
    return F.F64.sqrt(v)

def Stats.stdev(xs: List<&2, F.F64>) -> Maybe<&2, F.F64>:
  do Maybe<&2, F.F64>:
    v : F.F64 <- Stats.variance(xs)
    return F.F64.sqrt(v)

def Stats.le(a: F.F64, b: F.F64) -> Bool:
  Bool.not(F.F64.is_lt(b, a))

def Stats.value(m: Maybe<&2, F.F64>) -> F.F64:
  match m:
    case Some{x}:
      x
    case None{}:
      F.F64.nan()

type Partition is Data:
  Partition{low: List<&2, F.F64>, equal: List<&2, F.F64>, high: List<&2, F.F64>, nl: U32, ne: U32}

def Stats.partition.high(gt: Bool, x: F.F64, st: Partition) -> Partition:
  match gt st:
    case True{} Partition{low, equal, high, nl, ne}:
      Partition{low, equal, Con{x, high}, nl, ne}
    case False{} Partition{low, equal, high, nl, ne}:
      Partition{low, Con{x, equal}, high, nl, (ne + 1 : U32)}

def Stats.partition.put(lt: Bool, +pivot: F.F64, +x: F.F64, st: Partition) -> Partition:
  match lt st:
    case True{} Partition{low, equal, high, nl, ne}:
      Partition{Con{x, low}, equal, high, (nl + 1 : U32), ne}
    case False{} Partition{low, equal, high, nl, ne}:
      Stats.partition.high(F.F64.is_lt(pivot, x), x, Partition{low, equal, high, nl, ne})

def Stats.partition(xs: List<&2, F.F64>, +pivot: F.F64, st: Partition) -> Partition:
  match xs:
    case Nil{}:
      st
    case Con{+x, rest}:
      Stats.partition(rest, pivot, Stats.partition.put(F.F64.is_lt(x, pivot), pivot, x, st))

# above is the first value above this bucket in the stable order.
type Selection is Data:
  Selection{xs: List<&2, F.F64>, rank: U32, len: U32, done: Bool, above: Maybe<&2, F.F64>}

def Stats.select.minimum(xs: List<&2, F.F64>, acc: Maybe<&2, F.F64>) -> Maybe<&2, F.F64>:
  match xs acc:
    case Nil{} _:
      acc
    case Con{x, rest} None{}:
      Stats.select.minimum(rest, Some{x})
    case Con{+x, rest} Some{+best}:
      Stats.select.minimum(rest, Some{Bool.pick(F.F64, Stats.le(x, best), x, best)})

def Stats.select.bucket(lower: Bool, middle: Bool, +rank: U32, +n: U32, +nl: U32, +ne: U32, low: List<&2, F.F64>, +equal: List<&2, F.F64>, high: List<&2, F.F64>, above: Maybe<&2, F.F64>) -> Selection:
  match lower middle:
    case True{} _:
      Selection{List.reverse(&2, F.F64, low), rank, nl, False{}, List.last(&2, F.F64, equal)}
    case False{} True{}:
      Selection{List.reverse(&2, F.F64, equal), (rank - nl : U32), ne, True{}, Stats.select.minimum(high, above)}
    case False{} False{}:
      Selection{List.reverse(&2, F.F64, high), (rank - nl - ne : U32), (n - nl - ne : U32), False{}, above}

def Stats.select.choose(+rank: U32, n: U32, above: Maybe<&2, F.F64>, st: Partition) -> Selection:
  match st:
    case Partition{low, equal, high, +nl, +ne}:
      Stats.select.bucket(U32.is_lt(rank, nl), U32.is_lt(rank, (nl + ne : U32)), rank, n, nl, ne, low, equal, high, above)

def Stats.select.result(rest: List<&2, F.F64>, above: Maybe<&2, F.F64>) -> F.F64 & F.F64:
  match rest:
    case Nil{}:
      (F.F64.nan(), F.F64.nan())
    case Con{a, Nil{}}:
      (a, Stats.value(above))
    case Con{a, Con{b, tail}}:
      (a, b)

def Stats.select.go(fuel: Nat, st: Selection) -> F.F64 & F.F64:
  match fuel st:
    case 0n Selection{xs, rank, n, done, above}:
      Stats.select.result(List.drop(&2, F.F64, List.sort(~F.F64, ~Stats.le, xs), U32.to_nat(rank)), above)
    case 1n+p Selection{xs, rank, n, True{}, above}:
      Stats.select.result(List.drop(&2, F.F64, xs, U32.to_nat(rank)), above)
    case 1n+p Selection{+xs, +rank, +n, False{}, above}:
      pivot = Stats.value(List.get(&2, F.F64, xs, U32.to_nat((n / 2 : U32))))
      Stats.select.go(p, Stats.select.choose(rank, n, above,
        Stats.partition(xs, pivot, Partition{Nil{}, Nil{}, Nil{}, 0, 0})))

# Bound partition passes, then sort only the remaining bucket.
def Stats.select(xs: List<&2, F.F64>, +n: U32, rank: U32) -> F.F64 & F.F64:
  Stats.select.go((2n * U32.log2(n) + 1n : Nat), Selection{xs, rank, n, False{}, None{}})

# Order by sign, exponent and the top three fraction bits. Reverse negative
# keys and keep both zeros in the same bin so ties stay in input order.
def Stats.prefix(x: F.F64) -> U32:
  match x:
    case F.F64{+h, l}:
      +key = (h >> 17n : U32)
      neg = Bool.and(U32.is_ge(h, 2147483648), Bool.not(U32.is_zero(((h .&. 2147483647) .|. l : U32))))
      Bool.pick(U32, neg, (32767 - key : U32), (key .|. 16384 : U32))

def Stats.bump(i: U32, r: Array<U32> & U32) -> Array<U32>:
  (counts, n) = r
  Array.set(U32, counts, i, (n + 1 : U32))

def Stats.bins(xs: List<&2, F.F64>, counts: Array<U32>) -> Array<U32>:
  match xs:
    case Nil{}:
      counts
    case Con{x, rest}:
      +i = Stats.prefix(x)
      Stats.bins(rest, Stats.bump(i, Array.get(U32, counts, i)))

def Stats.keep(ok: Bool, x: F.F64, acc: List<&2, F.F64>) -> List<&2, F.F64>:
  match ok:
    case True{}:
      Con{x, acc}
    case False{}:
      acc

def Stats.filter(xs: List<&2, F.F64>, +key: U32, acc: List<&2, F.F64>) -> List<&2, F.F64>:
  match xs:
    case Nil{}:
      List.reverse(&2, F.F64, acc)
    case Con{+x, rest}:
      Stats.filter(rest, key, Stats.keep(U32.is_eq(Stats.prefix(x), key), x, acc))

# Narrow only when both interpolation ranks lie in the same bin.
def Stats.narrow(ok: Bool, key: U32, size: U32, offset: U32, xs: List<&2, F.F64>, n: U32, rank: U32) -> F.F64 & F.F64:
  match ok:
    case True{}:
      Stats.select(Stats.filter(xs, key, Nil{}), size, offset)
    case False{}:
      Stats.select(xs, n, rank)

type Bin is Data:
  Bin{key: U32, size: U32, offset: U32}

def Stats.locate(fuel: Nat, found: Bool, +i: U32, +rank: U32, size: U32, r: Array<U32> & U32) -> Bin:
  match fuel found:
    case 0n _:
      Bin{(i - 1 : U32), size, rank}
    case 1n+p True{}:
      Bin{(i - 1 : U32), size, rank}
    case 1n+p False{}:
      (counts, +n) = r
      +next = (i + 1 : U32)
      +offset = (rank - size : U32)
      Stats.locate(p, U32.is_lt(offset, n), next, offset, n, Array.get(U32, counts, (next .&. 32767 : U32)))

def Stats.restrict(b: Bin, xs: List<&2, F.F64>, +n: U32, rank: U32) -> F.F64 & F.F64:
  match b:
    case Bin{key, +size, +offset}:
      use = Bool.and(U32.is_lt((offset + 1 : U32), size), U32.is_lt(size, n))
      Stats.narrow(use, key, size, offset, xs, n, rank)

def Stats.by_size(large: Bool, +xs: List<&2, F.F64>, n: U32, +rank: U32) -> F.F64 & F.F64:
  match large:
    case False{}:
      Stats.select(xs, n, rank)
    case True{}:
      bins = Stats.bins(xs, Array.new(U32, 15n, 0))
      b = Stats.locate(32768n, False{}, 0, rank, 0, Array.get(U32, bins, 0))
      Stats.restrict(b, xs, n, rank)

def Stats.quantile.result(exact: Bool, t: F.F64, r: F.F64 & F.F64) -> F.F64:
  match exact:
    case True{}:
      (a, b) = r
      a
    case False{}:
      (+a, b) = r
      F.F64.add(a, F.F64.mul(t, F.F64.sub(b, a)))

# Index h = n1 * k / q, split so no product passes q * q.
def Stats.quantile.at(xs: List<&2, F.F64>, +n1: U32, +k: U32, +q: U32) -> F.F64:
  +c = ((n1 % q) * k : U32)
  +r = (c % q : U32)
  Stats.quantile.result(U32.is_zero(r), F.F64.div(F.F64.from_u32(r), F.F64.from_u32(q)),
    Stats.by_size(U32.is_ge(n1, 4096), xs, (n1 + 1 : U32), ((n1 / q) * k + c / q : U32)))

def Stats.quantile.if(ok: Bool, xs: List<&2, F.F64>, n1: U32, k: U32, q: U32) -> Maybe<&2, F.F64>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Some{Stats.quantile.at(xs, n1, k, q)}

def Stats.quantile.n(+n: U32, xs: List<&2, F.F64>, +k: U32, +q: U32) -> Maybe<&2, F.F64>:
  +ok = Bool.and(Bool.and(U32.is_gt(n, 0), U32.is_le(k, q)), Bool.and(U32.is_gt(q, 0), U32.is_le(q, 65536)))
  Stats.quantile.if(ok, xs, (n - 1 : U32), k, q)

# The k/q quantile, linear between closest ranks (R type 7, NumPy's default).
def Stats.quantile(+xs: List<&2, F.F64>, k: U32, q: U32) -> Maybe<&2, F.F64>:
  Stats.quantile.n(Stats.length(xs, 0), xs, k, q)

def Stats.median(xs: List<&2, F.F64>) -> Maybe<&2, F.F64>:
  Stats.quantile(xs, 1, 2)

def Stats.histogram.edges(xs: List<&2, F.F64>, a: Array<F.F64>, +i: U32) -> Array<F.F64>:
  match xs:
    case Nil{}:
      a
    case Con{x, rest}:
      Stats.histogram.edges(rest, Array.set(F.F64, a, i, x), (i + 1 : U32))

def Stats.histogram.probe(active: Bool, edges: Array<F.F64>, mid: U32) -> Array<F.F64> & F.F64:
  match active:
    case False{}:
      (edges, F.F64.zero())
    case True{}:
      Array.get(F.F64, edges, mid)

def Stats.histogram.search(fuel: Nat, active: Bool, +lo: U32, +hi: U32, +mid: U32, +x: F.F64, r: Array<F.F64> & F.F64) -> Array<F.F64> & U32:
  match fuel active:
    case 0n _:
      (edges, pivot) = r
      (edges, lo)
    case 1n+p False{}:
      (edges, pivot) = r
      (edges, lo)
    case 1n+p True{}:
      (edges, pivot) = r
      +left = F.F64.is_lt(x, pivot)
      +a = Bool.pick(U32, left, lo, (mid + 1 : U32))
      +b = Bool.pick(U32, left, mid, hi)
      +next = (a + (b - a) / 2 : U32)
      Stats.histogram.search(p, U32.is_lt(a, b), a, b, next, x, Stats.histogram.probe(U32.is_lt(a, b), edges, next))

def Stats.histogram.store(edges: Array<F.F64>, +i: U32, r: Array<U32> & U32) -> Array<F.F64> & Array<U32>:
  (counts, n) = r
  (edges, Array.set(U32, counts, i, (n + 1 : U32)))

def Stats.histogram.increment(counts: Array<U32>, r: Array<F.F64> & U32) -> Array<F.F64> & Array<U32>:
  (edges, j) = r
  +i = (j - 1 : U32)
  Stats.histogram.store(edges, i, Array.get(U32, counts, i))

def Stats.histogram.hit(valid: Bool, +k: U32, x: F.F64, edges: Array<F.F64>, counts: Array<U32>) -> Array<F.F64> & Array<U32>:
  match valid:
    case False{}:
      (edges, counts)
    case True{}:
      +mid = (1 + (k - 1) / 2 : U32)
      Stats.histogram.increment(counts,
        Stats.histogram.search(32n, U32.is_lt(1, k), 1, k, mid, x, Stats.histogram.probe(U32.is_lt(1, k), edges, mid)))

def Stats.histogram.count(xs: List<&2, F.F64>, +k: U32, +lo: F.F64, +hi: F.F64, state: Array<F.F64> & Array<U32>) -> Array<U32>:
  match xs:
    case Nil{}:
      (edges, counts) = state
      counts
    case Con{+x, rest}:
      (edges, counts) = state
      Stats.histogram.count(rest, k, lo, hi,
        Stats.histogram.hit(Bool.and(F.F64.is_le(lo, x), F.F64.is_le(x, hi)), k, x, edges, counts))

def Stats.histogram.list(n: Nat, +i: U32, r: Array<U32> & U32, acc: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      acc
    case 1n:
      (counts, x) = r
      Con{x, acc}
    case 2n+p:
      (counts, x) = r
      +j = (i - 1 : U32)
      Stats.histogram.list(1n+p, j, Array.get(U32, counts, j), Con{x, acc})

def Stats.histogram.finish(+k: U32, counts: Array<U32>) -> List<&2, U32>:
  +i = (k - 1 : U32)
  Stats.histogram.list(U32.to_nat(k), i, Array.get(U32, counts, i), Nil{})

def Stats.histogram.bounds(+k: U32, xs: List<&2, F.F64>, depth: Nat, lo: F.F64, r: Array<F.F64> & F.F64) -> List<&2, U32>:
  (a, hi) = r
  Stats.histogram.finish(k, Stats.histogram.count(xs, k, lo, hi, (a, Array.new(U32, depth, 0))))

def Stats.histogram.first(+k: U32, xs: List<&2, F.F64>, depth: Nat, r: Array<F.F64> & F.F64) -> List<&2, U32>:
  (a, lo) = r
  Stats.histogram.bounds(k, xs, depth, lo, Array.get(F.F64, a, k))

def Stats.histogram.of(nonempty: Bool, +k: U32, edges: List<&2, F.F64>, xs: List<&2, F.F64>) -> List<&2, U32>:
  match nonempty:
    case False{}:
      Nil{}
    case True{}:
      +depth = {1n+U32.log2(k) : Nat}
      a = Stats.histogram.edges(edges, Array.new(F.F64, depth, F.F64.zero()), 0)
      Stats.histogram.first(k, xs, depth, Array.get(F.F64, a, 0))

# Binary search over ascending edges; the last bin includes its upper edge.
def Stats.histogram(+edges: List<&2, F.F64>, xs: List<&2, F.F64>) -> List<&2, U32>:
  +k = U32.from_nat(Nat.sub(List.length(&2, F.F64, edges), 1n))
  Stats.histogram.of(U32.is_gt(k, 0), k, edges, xs)

type Fit is Data:
  Fit{slope: F.F64, intercept: F.F64}

def Stats.sxy.go(xs: List<&2, F.F64>, ys: List<&2, F.F64>, +mx: F.F64, +my: F.F64, acc: F.Parts) -> F.F64:
  match xs ys:
    case Con{x, xt} Con{y, yt}:
      Stats.sxy.go(xt, yt, mx, my, F.Parts.add(acc, F.F64.mul(F.F64.sub(x, mx), F.F64.sub(y, my))))
    case Con{x, xt} Nil{}:
      F.Parts.finish(acc)
    case Nil{} _:
      F.Parts.finish(acc)

def Stats.fit(flat: Bool, +sxx: F.F64, sxy: F.F64, +mx: F.F64, +my: F.F64) -> Maybe<&2, Fit>:
  match flat:
    case True{}:
      None{}
    case False{}:
      +slope = F.F64.div(sxy, sxx)
      Some{Fit{slope, F.F64.sub(my, F.F64.mul(slope, mx))}}

def Stats.fit.of(+xs: List<&2, F.F64>, ys: List<&2, F.F64>, +mx: F.F64, +my: F.F64) -> Maybe<&2, Fit>:
  +sxx = Stats.ss.go(xs, mx, F.F64.parts(F.F64.zero()))
  Stats.fit(F.F64.is_zero(sxx), sxx, Stats.sxy.go(xs, ys, mx, my, F.F64.parts(F.F64.zero())), mx, my)

def Stats.regress.if(ok: Bool, +xs: List<&2, F.F64>, +ys: List<&2, F.F64>) -> Maybe<&2, Fit>:
  match ok:
    case False{}:
      None{}
    case True{}:
      Stats.fit.of(xs, ys, Stats.avg(xs), Stats.avg(ys))

# Least squares y = slope * x + intercept. None for unequal lengths, fewer than 2 points, or constant xs.
def Stats.linear_regression(+xs: List<&2, F.F64>, +ys: List<&2, F.F64>) -> Maybe<&2, Fit>:
  +n = List.length(&2, F.F64, xs)
  Stats.regress.if(Bool.and(Nat.is_eq(n, List.length(&2, F.F64, ys)), Nat.is_lt(1n, n)), xs, ys)

# Two Euclid steps halve the larger input; 65 steps cover every U32.
def U32.gcd.go(k: Nat, z: Bool, +a: U32, +b: U32) -> U32:
  match k z:
    case 0n _:
      1
    case 1n+p True{}:
      a
    case 1n+p False{}:
      U32.gcd.go(p, U32.is_zero((a % b : U32)), b, (a % b : U32))

def U32.gcd(+a: U32, +b: U32) -> U32:
  +lo = U32.min(a, b)
  U32.gcd.go(65n, U32.is_zero(lo), U32.max(a, b), lo)

def U32.lcm.if(ov: Bool, q: U32, b: U32) -> Maybe<&2, U32>:
  match ov:
    case True{}:
      None{}
    case False{}:
      Some{(q * b : U32)}

def U32.lcm.of(+q: U32, +b: U32) -> Maybe<&2, U32>:
  U32.lcm.if(Bool.and(Bool.not(U32.is_zero(b)), U32.is_gt(q, (4294967295 / b : U32))), q, b)

# None when the result passes 4294967295.
def U32.lcm(+a: U32, +b: U32) -> Maybe<&2, U32>:
  U32.lcm.of((a / U32.gcd(a, b) : U32), b)

def U32.isqrt.newton(+n: U32, +r: U32) -> U32:
  ((r + n / r) / 2 : U32)

def U32.isqrt.correct(high: Bool, r: U32) -> U32:
  match high:
    case True{}:
      (r - 1 : U32)
    case False{}:
      r

def U32.isqrt.steps(k: Nat, +n: U32, +r: U32) -> U32:
  match k:
    case 0n:
      U32.isqrt.correct(U32.is_gt(r, U32.div(n, r)), r)
    case 1n+p:
      U32.isqrt.steps(p, n, U32.isqrt.newton(n, r))

# Keep the iteration count folded during proofs (bendlang/bend#1071).
def U32.isqrt.count(n: U32) -> Nat:
  match n:
    case U32{w}:
      3n

def U32.isqrt.candidate(+n: U32) -> U32:
  r = (1 << Nat.add(1n, Nat.div(U32.log2(n), 2n)) : U32)
  r = U32.isqrt.newton(n, r)
  U32.isqrt.steps(U32.isqrt.count(n), n, r)

# The floor of the square root.
def U32.isqrt(+n: U32) -> U32:
  U32.isqrt.candidate(n)
