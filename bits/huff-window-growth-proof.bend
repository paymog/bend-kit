import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./capacity-proof.bend as C
import ./huff-writer-slice-frame-proof.bend as Slice
import ./readback-proof.bend as Read
import ./writer-proof.bend as W

def field(+msb: Bool, +tree: A.Tree, +p: Nat, +n: U32) -> U32:
  B.field(msb, n, W.window(msb, tree, p))

def joined(+msb: Bool, +tree: A.Tree, +p: Nat, +n: U32) -> U32:
  +k = B.pos.index(p)
  B.field(msb, n, W.join(msb, B.pos.offset(p), A.get(tree, k), A.get(tree, U32.add(k, 1))))

def view(+msb: Bool, +tree: A.Tree, +p: Nat, +n: U32) -> {field(msb, tree, p, n) == joined(msb, tree, p, n) : U32}:
  +k = B.pos.index(p)
  Equal.cong(U32, U32, w => B.field(msb, n, w), W.window(msb, tree, p),
    W.join(msb, B.pos.offset(p), A.get(tree, k), A.get(tree, U32.add(k, 1))), W.window_join(msb, tree, p))

def observe(+msb: Bool, +a: A.Tree, +b: A.Tree, +p: Nat, +n: U32,
    e: {joined(msb, a, p, n) == joined(msb, b, p, n) : U32}) -> {field(msb, a, p, n) == field(msb, b, p, n) : U32}:
  Equal.trans(U32, field(msb, a, p, n), joined(msb, a, p, n), field(msb, b, p, n), view(msb, a, p, n),
    Equal.trans(U32, joined(msb, a, p, n), joined(msb, b, p, n), field(msb, b, p, n), e,
      Equal.sym(U32, field(msb, b, p, n), joined(msb, b, p, n), view(msb, b, p, n))))

def same(+msb: Bool, +s: U32, +n: U32, +lo: U32, +hi: U32, +lo2: U32, +hi2: U32,
    left: {lo2 == lo : U32}, right: {hi2 == hi : U32}) ->
    {B.field(msb, n, W.join(msb, s, lo2, hi2)) == B.field(msb, n, W.join(msb, s, lo, hi)) : U32}:
  %Equal.sym(U32, lo2, lo, left) : {B.field(msb, n, W.join(msb, s, _, hi2)) == B.field(msb, n, W.join(msb, s, lo, hi)) : U32}
  %Equal.sym(U32, hi2, hi, right) : {B.field(msb, n, W.join(msb, s, lo, _)) == B.field(msb, n, W.join(msb, s, lo, hi)) : U32}
  {==}

def same_narrow(+msb: Bool, +s: U32, +n: U32, +lo: U32, +hi: U32, +lo2: U32, +hi2: U32,
    left: {lo2 == lo : U32}, +width: N.le(U32.to_nat(n), 32n), +fits: N.le(U32.to_nat(n), U32.to_nat(U32.sub(32, s)))) ->
    {B.field(msb, n, W.join(msb, s, lo2, hi2)) == B.field(msb, n, W.join(msb, s, lo, hi)) : U32}:
  %Equal.sym(U32, lo2, lo, left) : {B.field(msb, n, W.join(msb, s, _, hi2)) == B.field(msb, n, W.join(msb, s, lo, hi)) : U32}
  Equal.trans(U32, B.field(msb, n, W.join(msb, s, lo, hi2)), B.field(msb, n, Slice.project(msb, s, lo)), B.field(msb, n, W.join(msb, s, lo, hi)),
    Slice.narrow(msb, s, n, lo, hi2, width, fits),
    Equal.sym(U32, B.field(msb, n, W.join(msb, s, lo, hi)), B.field(msb, n, Slice.project(msb, s, lo)), Slice.narrow(msb, s, n, lo, hi, width, fits)))

def grow_wide(+msb: Bool, +d: Nat, +t: A.Tree, +k: U32, +s: U32, +n: U32, copies: A.shape(d, t) & A.shape(d, t),
    +hd: N.lt(1n+d, 32n), hk: N.lt(U32.to_nat(k), L.pow2(d)), hj: N.lt(U32.to_nat(U32.add(k, 1)), L.pow2(d))) ->
    {B.field(msb, n, W.join(msb, s, A.get(A.grow(t, d), k), A.get(A.grow(t, d), U32.add(k, 1)))) ==
      B.field(msb, n, W.join(msb, s, A.get(t, k), A.get(t, U32.add(k, 1)))) : U32}:
  (a, b) = copies
  +j = U32.add(k, 1)
  +t2 = A.grow(t, d)
  same(msb, s, n, A.get(t, k), A.get(t, j), A.get(t2, k), A.get(t2, j),
    A.get_grow(d, t, k, a, hd, hk), A.get_grow(d, t, j, b, hd, hj))

def grow_slot(narrow: Bool, +msb: Bool, +d: Nat, +t: A.Tree, +k: U32, +s: U32, +n: U32,
    test: {Nat.is_le(U32.to_nat(n), U32.to_nat(U32.sub(32, s))) == narrow : Bool}, sh: A.shape(d, t), +hd: N.lt(1n+d, 32n),
    hk: N.lt(U32.to_nat(k), L.pow2(d)), width: N.le(U32.to_nat(n), 32n),
    next: {narrow == False{} : Bool} -> N.lt(U32.to_nat(U32.add(k, 1)), L.pow2(d))) ->
    {B.field(msb, n, W.join(msb, s, A.get(A.grow(t, d), k), A.get(A.grow(t, d), U32.add(k, 1)))) ==
      B.field(msb, n, W.join(msb, s, A.get(t, k), A.get(t, U32.add(k, 1)))) : U32}:
  match narrow:
    case True{}:
      +j = U32.add(k, 1)
      +t2 = A.grow(t, d)
      same_narrow(msb, s, n, A.get(t, k), A.get(t, j), A.get(t2, k), A.get(t2, j), A.get_grow(d, t, k, sh, hd, hk), width, test)
    case False{}: grow_wide(msb, d, t, k, s, n, A.shape_copy(d, t, sh), hd, hk, next({==}))

def grow_join(+msb: Bool, +d: Nat, +t: A.Tree, +p: Nat, +n: U32,
    sh: A.shape(d, t), +hd: N.lt(d, 31n), width: N.le(U32.to_nat(n), 32n), inside: N.lt(p, W.capacity(d)),
    ends: N.le(Nat.add(p, U32.to_nat(n)), W.capacity(d))) -> {joined(msb, A.grow(t, d), p, n) == joined(msb, t, p, n) : U32}:
  +s = B.pos.offset(p)
  +b = Nat.is_le(U32.to_nat(n), U32.to_nat(U32.sub(32, s)))
  grow_slot(b, msb, d, t, B.pos.index(p), s, n, {==}, sh, N.add_lt_add_left(d, 31n, 1n, hd), C.index_lt(d, p, hd, inside), width,
    e => C.cross_next_index_lt(d, p, n, hd, ends, Read.strict_cross(p, n, e)))

def grow(+msb: Bool, +d: Nat, +t: A.Tree, +p: Nat, +n: U32, sh: A.shape(d, t), hd: N.lt(d, 31n),
    width: N.le(U32.to_nat(n), 32n), +ends: N.le(Nat.add(p, U32.to_nat(n)), W.capacity(d)), nz: N.lt(0n, U32.to_nat(n))) ->
    {field(msb, A.grow(t, d), p, n) == field(msb, t, p, n) : U32}:
  observe(msb, A.grow(t, d), t, p, n, grow_join(msb, d, t, p, n, sh, hd, width, Read.positive_inside(p, U32.to_nat(n), W.capacity(d), nz, ends), ends))
