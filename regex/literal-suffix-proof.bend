import Base
import ./regex.bend as R
import ./literal-skip-proof.bend as Lit
import ./dfa-skip-cursor-proof.bend as Shift
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def Suffix(+r: String, +s: String) -> Type:
  Lit.Before(r, s, String.length(s))

def same(+s: String) -> Suffix(s, s):
  (0n, (N.zero_le(String.length(s)), {==}))

def empty(s: String) -> Suffix(SNil{}, s):
  match s:
    case SNil{}:
      same(SNil{})
    case SCon{+c, +t}:
      Lit.lift(SNil{}, c, t, String.length(t), empty(t))

def compose(+r: String, +s: String, +whole: String, front: Suffix(s, whole), back: Suffix(r, s)) -> Suffix(r, whole):
  (+k, (bound, +exact)) = front
  +add = Equal.trans(Nat, Nat.add(k, String.length(s)), Nat.add(String.length(s), k), String.length(whole), N.add_comm(k, String.length(s)),
    (%Equal.sym(String, s, R.str.drop(k, whole), exact) : {Nat.add(String.length(_), k) == String.length(whole) : Nat}; Shift.drop.length(k, whole, bound)))
  Lit.before.shift(r, s, whole, String.length(whole), k, String.length(s), exact, add, back)

def drop(s: String, n: Nat) -> Suffix(String.drop(s, n), s):
  match s:
    case SNil{}:
      same(SNil{})
    case SCon{+c, +t}:
      match n:
        case 0n:
          same(SCon{c, t})
        case 1n+ +j:
          Lit.lift(String.drop(t, j), c, t, String.length(t), drop(t, j))

def pass.zero(hit: Bool, +s: String, m: R.Asc, sets: List<&2, U32>) -> Suffix(R.lits.pass(0n, hit, s, m, sets), s):
  match hit:
    case True{}:
      same(s)
    case False{}:
      same(s)

def pass(fuel: Nat, hit: Bool, +s: String, +m: R.Asc, +sets: List<&2, U32>) -> Suffix(R.lits.pass(fuel, hit, s, m, sets), s):
  match fuel:
    case 0n:
      pass.zero(hit, s, m, sets)
    case 1n+ +f:
      match hit:
        case True{}:
          same(s)
        case False{}:
          match s:
            case SNil{}:
              same(SNil{})
            case SCon{+c, +t}:
              +h = R.fst.head(t, m, sets)
              Lit.lift(R.lits.pass(f, h, t, m, sets), c, t, String.length(t), pass(f, h, t, m, sets))

def find(fuel: Nat, hit: Bool, +s: String, +m: R.Asc, +sets: List<&2, U32>, +ls: List<&2, List<&2, List<&2, U32>>>) ->
    Suffix(R.lits.find(fuel, hit, s, m, sets, ls), s):
  match fuel:
    case 0n:
      empty(s)
    case 1n+ +f:
      match hit:
        case True{}:
          same(s)
        case False{}:
          match s:
            case SNil{}:
              same(SNil{})
            case SCon{+c, +t}:
              +h = R.fst.head(t, m, sets)
              +r = R.lits.pass(f, h, t, m, sets)
              +ok = R.lits.here(r, ls)
              +out = R.lits.find(f, ok, r, m, sets, ls)
              Lit.lift(out, c, t, String.length(t), compose(out, r, t, pass(f, h, t, m, sets), find(f, ok, r, m, sets, ls)))

def Inside(st: R.Sg, +whole: String) -> Type:
  match st:
    case R.SkDone{r}:
      Suffix(r, whole)
    case R.SkGo{_, _, b, _}:
      Suffix(b, whole)

def go(r: String & U32, +b: String, +bp: U32, +whole: String, suffix: Suffix(b, whole)) -> Inside(R.seek.go(r, b, bp), whole):
  (_, _) = r
  suffix

def next(+f: Nat, +rest: String, +p: U32, +b: String, +bp: U32, +m: R.Asc, +sets: List<&2, U32>, +whole: String,
    suffix: Suffix(b, whole)) -> Inside(R.seek.next(f, rest, p, b, bp, m, sets), whole):
  go(R.lits.passn(f, R.fst.head(rest, m, sets), rest, (p + 1 : U32), m, sets), b, bp, whole, suffix)

def full(ok: Bool, +f: Nat, +rest: String, +p: U32, +b: String, +bp: U32, +m: R.Asc, +sets: List<&2, U32>, +whole: String,
    suffix: Suffix(b, whole)) -> Inside(R.seek.full(ok, f, rest, p, b, bp, m, sets), whole):
  match ok:
    case True{}:
      suffix
    case False{}:
      next(f, rest, p, b, bp, m, sets, whole, suffix)

def candidate(ok: Bool, +f: Nat, +rest: String, +p: U32, +b: String, +bp: U32, +m: R.Asc, +sets: List<&2, U32>, +xs: List<&2, R.Anc>, +big: U32,
    +whole: String, suffix: Suffix(b, whole)) -> Inside(R.seek.cand(ok, f, rest, p, b, bp, m, sets, xs, big), whole):
  match ok:
    case False{}:
      next(f, rest, p, b, bp, m, sets, whole, suffix)
    case True{}:
      +tp = Bool.pick(U32, U32.is_le(big, p), (p - big : U32), 0)
      +n = U32.to_nat((tp - bp : U32))
      +b2 = String.drop(b, n)
      full(R.ancs.full(xs, b2, tp, p), f, rest, p, b2, tp, m, sets, whole, compose(b2, b, whole, suffix, drop(b, n)))

def step(t: String, +f: Nat, +p: U32, +b: String, +bp: U32, +m: R.Asc, +sets: List<&2, U32>, +xs: List<&2, R.Anc>, +big: U32, +whole: String,
    suffix: Suffix(b, whole)) -> Inside(R.seek.step(f, t, p, b, bp, m, sets, xs, big), whole):
  match t:
    case SNil{}:
      empty(whole)
    case SCon{+c, +rest}:
      candidate(R.ancs.tail(xs, SCon{c, rest}, p), f, rest, p, b, bp, m, sets, xs, big, whole, suffix)

def seek(fuel: Nat, +st: R.Sg, +m: R.Asc, +sets: List<&2, U32>, +xs: List<&2, R.Anc>, +big: U32, +whole: String, suffix: Inside(st, whole)) ->
    Suffix(R.lits.seek(fuel, st, m, sets, xs, big), whole):
  match fuel:
    case 0n:
      empty(whole)
    case 1n+ +f:
      match st:
        case R.SkDone{_}:
          suffix
        case R.SkGo{+t, +p, +b, +bp}:
          seek(f, R.seek.step(f, t, p, b, bp, m, sets, xs, big), m, sets, xs, big, whole, step(t, f, p, b, bp, m, sets, xs, big, whole, suffix))

def initial.seek(r: String & U32, +fuel: Nat, +s: String, +m: R.Asc, +sets: List<&2, U32>, +xs: List<&2, R.Anc>, +big: U32) ->
    Suffix(R.lits.seek(Nat.add(fuel, 1n), R.seek.go(r, s, 0), m, sets, xs, big), s):
  (t, p) = r
  seek(Nat.add(fuel, 1n), R.SkGo{t, p, s, 0}, m, sets, xs, big, s, same(s))

def by(zero: Bool, +big: U32, +fuel: Nat, +s: String, +m: R.Asc, +sets: List<&2, U32>, +xs: List<&2, R.Anc>, +ls: List<&2, List<&2, List<&2, U32>>>) ->
    Suffix(R.lits.find.by(zero, big, fuel, s, m, sets, xs, ls), s):
  match zero:
    case True{}:
      +h = R.fst.head(s, m, sets)
      +r = R.lits.pass(fuel, h, s, m, sets)
      +ok = R.lits.here(r, ls)
      compose(R.lits.find(fuel, ok, r, m, sets, ls), r, s, pass(fuel, h, s, m, sets), find(fuel, ok, r, m, sets, ls))
    case False{}:
      initial.seek(R.lits.passn(fuel, R.fst.head(s, m, sets), s, 0, m, sets), fuel, s, m, sets, xs, big)

# Both literal-search branches return a genuine suffix, even if they hit EOF.
def start(+s: String, +ls: List<&2, List<&2, List<&2, U32>>>) -> Suffix(R.lits.find.start(s, ls), s):
  +xs = R.lits.ancs(ls, False{})
  +sets = R.ancs.sets(xs, Nil{})
  +m = R.lits.asc(sets, R.Asc{0, 0, 0, 0})
  +big = R.ancs.big(xs, 0)
  by(U32.is_eq(big, 0), big, Nat.add(String.length(s), 1n), s, m, sets, xs, ls)

def index(+s: String, +r: String) -> U32:
  (U32.from_nat(String.length(s)) - U32.from_nat(String.length(r)) : U32)

def word(+a: Nat, +b: Nat, +k: Nat, +limit: Nat, +count: {Nat.add(b, k) == a : Nat},
    +fit: N.lt(a, limit), +lim: {limit == L.pow2(32n) : Nat}) -> {U32.to_nat((U32.from_nat(a) - U32.from_nat(b) : U32)) == k : Nat}:
  +u = U32.from_nat(a)
  +v = U32.from_nat(b)
  +b_le : N.le(b, a) = (%count : N.le(b, _); N.le_add_right(b, k))
  +bu = N.lt_of_le_of_lt(b, a, limit, b_le, fit)
  +ua = Equal.sym(Nat, U32.to_nat(u), a, L.u32_to_from_nat(a, (%lim : N.lt(a, _); fit)))
  +vb = Equal.sym(Nat, U32.to_nat(v), b, L.u32_to_from_nat(b, (%lim : N.lt(b, _); bu)))
  +sub = L.u32_sub_nat(u, v, (%ua : N.le(U32.to_nat(v), _); %vb : N.le(_, a); b_le))
  %Equal.sym(Nat, U32.to_nat((u - v : U32)), Nat.sub(U32.to_nat(u), U32.to_nat(v)), sub) : {_ == k : Nat}
  %ua : {Nat.sub(_, U32.to_nat(v)) == k : Nat}
  %vb : {Nat.sub(a, _) == k : Nat}
  %count : {Nat.sub(_, b) == k : Nat}
  %Equal.sym(Nat, Nat.add(b, k), Nat.add(k, b), N.add_comm(b, k)) : {Nat.sub(_, b) == k : Nat}
  N.add_sub_cancel(k, b)

def Indexed(+s: String, +r: String, +k: Nat) -> Data:
  +Sigma<N.le(k, String.length(s)), _ => {r == R.str.drop(k, s) : String}>

def Index(+s: String, +r: String) -> Data:
  Indexed(s, r, U32.to_nat(index(s, r)))

def relocate(+s: String, +r: String, +n: Nat, +k: Nat, same: {n == k : Nat}, proof: Indexed(s, r, k)) -> Indexed(s, r, n):
  %Equal.sym(Nat, n, k, same) : Indexed(s, r, _)
  proof

def length.align(+s: String, +r: String, +k: Nat, bound: N.le(k, String.length(s)), exact: {r == R.str.drop(k, s) : String}) ->
    {Nat.add(String.length(r), k) == String.length(s) : Nat}:
  %Equal.sym(String, r, R.str.drop(k, s), exact) : {Nat.add(String.length(_), k) == String.length(s) : Nat}
  Shift.drop.length(k, s, bound)

def indexed.use(+s: String, +r: String, +k: Nat, +limit: Nat, fit: N.lt(String.length(s), limit), lim: {limit == L.pow2(32n) : Nat},
    +bound: N.le(k, String.length(s)), +exact: {r == R.str.drop(k, s) : String}) -> Index(s, r):
  +a = String.length(s)
  +b = String.length(r)
  +n = U32.to_nat(index(s, r))
  eq : {n == k : Nat} = word(a, b, k, limit, length.align(s, r, k, bound, exact), fit, lim)
  relocate(s, r, n, k, eq, (bound, exact))

def indexed(+s: String, +r: String, +limit: Nat, fit: N.lt(String.length(s), limit), lim: {limit == L.pow2(32n) : Nat}, proof: Suffix(r, s)) -> Index(s, r):
  (+k, (bound, +exact)) = proof
  indexed.use(s, r, k, limit, fit, lim, bound, exact)
