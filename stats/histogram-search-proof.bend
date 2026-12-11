import Base
import ./stats.bend as S
import ./histogram-mass-proof.bend as M
import bend-kit-f64@0.1.4.0/f64.bend as F
import bend-mathlib@0.8.0.0/nat.bend as N
import ../lemmas/lemmas.bend as L
import ../lemmas/array.bend as A

def nat(+n: U32) -> Nat: U32.to_nat(n)
def le(+a: U32, +b: U32) -> Data: N.le(nat(a), nat(b))
def lt(+a: U32, +b: U32) -> Data: N.lt(nat(a), nat(b))
def mid(+a: U32, +b: U32) -> U32: (a + (b - a) / 2 : U32)

def half_small(+d: Nat, +p: N.lt(0n, d)) -> N.lt(Nat.div(d, 2n), d):
  +e : N.lt(Nat.add(d, 0n), Nat.add(d, d)) = N.add_lt_add_left(0n, d, d, p)
  +h : N.lt(d, Nat.add(d, d)) = (%N.add_zero(d) : N.lt(_, Nat.add(d, d)); e)
  N.lt_of_not_le(d, Nat.div(d, 2n),
    (%N.le_div_iff_mul_le_sym(d, d, 1n) : {_ == False{} : Bool}
      %N.mul_two_sym(d) : {Nat.is_le(_, d) == False{} : Bool}
      N.not_le_of_lt(d, Nat.add(d, d), h)))

def split_point(+a: Nat, +b: Nat, +z: Nat, +e: {Nat.add(a, z) == b : Nat}, h: N.le(Nat.div(z, 2n), z)) ->
  N.le(Nat.add(a, Nat.div(z, 2n)), b):
  %e : N.le(Nat.add(a, Nat.div(z, 2n)), _)
  N.add_le_add_left(Nat.div(z, 2n), z, a, h)
def word_room(+x: Nat, +b: U32, h: N.le(x, U32.to_nat(b))) -> N.lt(x, L.pow2(32n)):
  N.lt_of_le_of_lt(x, U32.to_nat(b), L.pow2(32n), h, L.u32_to_nat_lt(b))


def mid_nat(+a: U32, +b: U32, +h: le(a, b)) ->
  {nat(mid(a, b)) == Nat.add(nat(a), Nat.div(Nat.sub(nat(b), nat(a)), 2n)) : Nat}:
  +diff = U32.sub(b, a)
  +d = Nat.sub(nat(b), nat(a))
  +q = U32.div(diff, 2)
  +e = Equal.trans(Nat, nat(q), Nat.div(nat(diff), 2n), Nat.div(d, 2n), L.u32_div_nat(diff, 2, {==}),
    Equal.cong(Nat, Nat, x => Nat.div(x, 2n), nat(diff), d, L.u32_sub_nat(b, a, h)))
  +end = Nat.add(nat(a), Nat.div(d, 2n))
  u = word_room(end, b, split_point(nat(a), nat(b), d, N.add_sub_of_le(nat(a), nat(b), h), N.div_le_self(d, 2n)))
  +base = Nat.add(U32.to_nat(a), U32.to_nat(q))
  +shift : {base == end : Nat} =
    Equal.cong(Nat, Nat, x => Nat.add(U32.to_nat(a), x), U32.to_nat(q), Nat.div(d, 2n), e)
  fits : N.lt(base,L.pow2(32n)) = (%Equal.sym(Nat,base,end,shift) : N.lt(_,L.pow2(32n)); u)
  Equal.trans(Nat, U32.to_nat(mid(a,b)), base, end, L.u32_add_nat(a,q,fits), shift)

def mid_lower(+a: U32, +b: U32, h: le(a, b)) -> le(a, mid(a, b)):
  %Equal.sym(Nat, nat(mid(a, b)), Nat.add(nat(a), Nat.div(Nat.sub(nat(b), nat(a)), 2n)), mid_nat(a, b, h)) : N.le(nat(a), _)
  N.le_add_right(nat(a), Nat.div(Nat.sub(nat(b), nat(a)), 2n))

def mid_upper(+a: U32, +b: U32, +h: le(a, b)) -> le(mid(a, b), b):
  +d = Nat.sub(nat(b), nat(a))
  %Equal.sym(Nat, nat(mid(a, b)), Nat.add(nat(a), Nat.div(d, 2n)), mid_nat(a, b, h)) : N.le(_, nat(b))
  split_point(nat(a), nat(b), d, N.add_sub_of_le(nat(a), nat(b), h), N.div_le_self(d, 2n))

def mid_strict(+a: U32, +b: U32, +h: lt(a, b)) -> lt(mid(a, b), b):
  +d = Nat.sub(nat(b), nat(a))
  +le = N.le_of_lt(nat(a), nat(b), h)
  %Equal.sym(Nat, nat(mid(a, b)), Nat.add(nat(a), Nat.div(d, 2n)), mid_nat(a, b, le)) : N.lt(_, nat(b))
  %N.add_sub_of_le(nat(a), nat(b), le) : N.lt(Nat.add(nat(a), Nat.div(d, 2n)), _)
  N.add_lt_add_left(Nat.div(d, 2n), d, nat(a), half_small(d, N.sub_pos_of_lt(nat(a), nat(b), h)))

def plus_one(+a: U32, +b: U32, h: N.lt(U32.to_nat(a), U32.to_nat(b))) -> {U32.to_nat(U32.add(a, 1)) == 1n+U32.to_nat(a) : Nat}:
  fits : N.lt(1n+U32.to_nat(a), L.pow2(32n)) =
    word_room(1n+U32.to_nat(a), b, N.succ_le_of_lt(U32.to_nat(a), U32.to_nat(b), h))
  M.inc_word(a, fits)

def Interval(+k: U32, +a: U32, +b: U32) -> Type: le(1, a) & le(a, b) & le(b, k)
def lower(left: Bool, +a: U32, +b: U32) -> U32: Bool.pick(U32, left, a, U32.add(mid(a, b), 1))
def upper(left: Bool, +a: U32, +b: U32) -> U32: Bool.pick(U32, left, mid(a, b), b)

def raise_lower(+m: U32, +b: U32, +lo: le(1, m), +h: lt(m, b)) -> le(1, U32.add(m, 1)) & le(U32.add(m, 1), b):
  %Equal.sym(Nat, nat(U32.add(m, 1)), 1n+nat(m), plus_one(m, b, h)) : N.le(1n, _) & N.le(_, nat(b))
  (N.le_trans(1n, nat(m), 1n+nat(m), lo, N.le_succ(nat(m))), N.succ_le_of_lt(nat(m), nat(b), h))

def right_interval(+m: U32, +b: U32, +k: U32, hb: le(b, k), raised: le(1, U32.add(m, 1)) & le(U32.add(m, 1), b)) ->
  Interval(k, U32.add(m, 1), b):
  (lo, hi) = raised
  (lo, (hi, hb))

def branch(left: Bool, +k: U32, +a: U32, +b: U32, +ha: le(1, a), +hb: le(b, k), +h: lt(a, b)) ->
  Interval(k, lower(left, a, b), upper(left, a, b)):
  match left:
    case True{}:
      +m = mid(a, b)
      +le = N.le_of_lt(nat(a), nat(b), h)
      (ha, (mid_lower(a, b, le), N.le_trans(nat(m), nat(b), nat(k), mid_upper(a, b, le), hb)))
    case False{}:
      +m = mid(a, b)
      +l = mid_lower(a, b, N.le_of_lt(nat(a), nat(b), h))
      right_interval(m, b, k, hb, raise_lower(m, b, N.le_trans(1n, nat(a), nat(m), ha, l), mid_strict(a, b, h)))

def probe(active: Bool, +t: A.Tree<F.F64>, +m: U32) -> F.F64:
  match active:
    case False{}: F.F64.zero()
    case True{}: A.read(F.F64, t, m)

def probe_eq(active: Bool, +t: A.Tree<F.F64>, +m: U32) ->
  {(A.reify(F.F64, t), probe(active, t, m)) == S.Stats.histogram.probe(active, A.reify(F.F64, t), m) : Array<F.F64> & F.F64}:
  match active:
    case False{}: {==}
    case True{}: A.tree_get(F.F64, t, m)

def SearchResult(+t: A.Tree<F.F64>, +k: U32, out: Array<F.F64> & U32) -> Type:
  &j: U32 -> {out == (A.reify(F.F64, t), j) : Array<F.F64> & U32} & le(1, j) & le(j, k)

def finish(+t: A.Tree<F.F64>, +k: U32, +a: U32, +b: U32, h: Interval(k, a, b)) ->
  SearchResult(t, k, (A.reify(F.F64, t), a)):
  (lo, tail) = h
  (le, hi) = tail
  (a, ({==}, (lo, N.le_trans(nat(a), nat(b), nat(k), le, hi))))

def word_lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> lt(a, b):
  %L.u32_is_lt_nat(a, b) : {_ == True{} : Bool}
  h

def go(fuel: Nat, active: Bool, +t: A.Tree<F.F64>, +k: U32, +a: U32, +b: U32, +x: F.F64, +pivot: F.F64,
  he: {U32.is_lt(a, b) == active : Bool}, h: Interval(k, a, b)) ->
  SearchResult(t, k, S.Stats.histogram.search(fuel, active, a, b, mid(a, b), x, (A.reify(F.F64, t), pivot))):
  match fuel active:
    case 0n _: finish(t, k, a, b, h)
    case 1n+p False{}: finish(t, k, a, b, h)
    case 1n+p True{}:
      (lo, frame) = h
      (_, hi) = frame
      +left = F.F64.is_lt(x, pivot)
      +u = lower(left, a, b)
      +v = upper(left, a, b)
      +s = U32.is_lt(u, v)
      %probe_eq(s, t, mid(u, v)) : SearchResult(t, k, S.Stats.histogram.search(p, s, u, v, mid(u, v), x, _))
      go(p, s, t, k, u, v, x, probe(s, t, mid(u, v)), {==}, branch(left, k, a, b, lo, hi, word_lt(a, b, he)))

def search(+k: U32, +t: A.Tree<F.F64>, +x: F.F64, h: le(1, k)) ->
  SearchResult(t, k, S.Stats.histogram.search(32n, U32.is_lt(1, k), 1, k, mid(1, k), x,
    S.Stats.histogram.probe(U32.is_lt(1, k), A.reify(F.F64, t), mid(1, k)))):
  +s = U32.is_lt(1, k)
  %probe_eq(s, t, mid(1, k)) : SearchResult(t, k, S.Stats.histogram.search(32n, s, 1, k, mid(1, k), x, _))
  go(32n, s, t, k, 1, k, x, probe(s, t, mid(1, k)), {==}, ({==}, (h, N.le_refl(nat(k)))))
