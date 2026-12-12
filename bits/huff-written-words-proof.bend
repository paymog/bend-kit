import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./capacity-proof.bend as C
import ./field-proof.bend as F
import ./huff-writer-cross-frame-proof.bend as Cross
import ./huff-writer-prefix-frame-proof.bend as Prefix
import ./readback-proof.bend as Read
import ./writer-proof.bend as W

def image(+msb: Bool, +t: A.Tree, +k: U32, +s: U32, +n: U32, +v: U32) -> A.Tree:
  W.put_parts(t, k, B.parts(msb, s, n, v))

def Lower(+msb: Bool, +t: A.Tree, +k: U32, +s: U32, +n: U32, +v: U32) -> Type:
  @+i: U32 -> @+before: N.lt(U32.to_nat(i), U32.to_nat(k)) -> {A.get(image(msb, t, k, s, n, v), i) == A.get(t, i) : U32}

def Current(+msb: Bool, +t: A.Tree, +k: U32, +s: U32, +n: U32, +v: U32) -> Data:
  {A.get(image(msb, t, k, s, n, v), k) == F.written_lo(msb, s, n, v, A.get(t, k)) : U32}

def ne_case(test: Bool, +a: U32, +b: U32, e: {U32.is_eq(a, b) == test : Bool},
    different: N.lt(U32.to_nat(b), U32.to_nat(a))) -> {test == False{} : Bool}:
  match test:
    case False{}: {==}
    case True{}:
      +x = U32.to_nat(a)
      +y = U32.to_nat(b)
      +same : {x == y : Nat} = N.eq_of_is_eq(x, y, (%L.u32_is_eq_nat(a, b) : {_ == True{} : Bool}; e))
      Empty.absurd({True{} == False{} : Bool}, N.lt_irrefl(y)((%same : N.lt(y, _); different)))

def ne(+a: U32, +b: U32, different: N.lt(U32.to_nat(b), U32.to_nat(a))) -> {U32.is_eq(a, b) == False{} : Bool}:
  ne_case(U32.is_eq(a, b), a, b, {==}, different)

def narrow_lower(+msb: Bool, +t: A.Tree, +k: U32, +s: U32, +n: U32, +v: U32,
    +d: Nat, shape: A.shape(d, t), +depth: N.lt(d, 32n), +bound: N.lt(U32.to_nat(k), L.pow2(d)),
    width: N.le(U32.to_nat(n), 32n), fit: N.le(U32.to_nat(n), U32.to_nat(U32.sub(32, s)))) -> Lower(msb, t, k, s, n, v):
  i => before =>
    %Equal.sym(A.Tree, image(msb, t, k, s, n, v), W.or_if(U32.is_ne(F.first(B.parts(msb, s, n, v)), 0), t, k, F.first(B.parts(msb, s, n, v))),
      W.put_parts_no_spill(t, k, B.parts(msb, s, n, v), W.no_spill(msb, s, n, v, width, fit))) : {A.get(_, i) == A.get(t, i) : U32}
    W.or_frame(d, t, k, i, F.first(B.parts(msb, s, n, v)), shape, depth, bound, N.lt_trans(U32.to_nat(i), U32.to_nat(k), L.pow2(d), before, bound), ne(k, i, before))

def wide_lower(+msb: Bool, +t: A.Tree, +k: U32, +s: U32, +n: U32, +v: U32,
    +d: Nat, shapes: A.shape(d, t) & A.shape(d, t), +depth: N.lt(d, 32n), +bound: N.lt(U32.to_nat(k), L.pow2(d)),
    +next: N.lt(U32.to_nat(U32.add(k, 1)), L.pow2(d)), +advance: N.lt(U32.to_nat(k), U32.to_nat(U32.add(k, 1)))) -> Lower(msb, t, k, s, n, v):
  i => before =>
    Prefix.old_word(d, t, k, i, B.parts(msb, s, n, v), shapes, depth, bound, next, N.lt_trans(U32.to_nat(i), U32.to_nat(k), L.pow2(d), before, bound),
      ne(k, i, before), ne(U32.add(k, 1), i, N.lt_trans(U32.to_nat(i), U32.to_nat(k), U32.to_nat(U32.add(k, 1)), before, advance)))

def wide_current(+msb: Bool, +t: A.Tree, +k: U32, +s: U32, +n: U32, +v: U32,
    +d: Nat, shape: A.shape(d, t), +depth: N.lt(d, 32n), +bound: N.lt(U32.to_nat(k), L.pow2(d)),
    +next: N.lt(U32.to_nat(U32.add(k, 1)), L.pow2(d)), advance: N.lt(U32.to_nat(k), U32.to_nat(U32.add(k, 1)))) -> Current(msb, t, k, s, n, v):
  Cross.low_read(d, t, k, B.parts(msb, s, n, v), shape, depth, bound, next, ne(U32.add(k, 1), k, advance))

def Reads(+msb: Bool, +t: A.Tree, +p: Nat, +n: U32, +v: U32) -> Type:
  +k = B.pos.index(p)
  +s = B.pos.offset(p)
  (Lower(msb, t, k, s, n, v) & Lower(msb, t, k, s, n, v)) & Current(msb, t, k, s, n, v)

def narrow(+msb: Bool, +t: A.Tree, +d: Nat, +p: Nat, +n: U32, +v: U32, copies: A.shape(d, t) & A.shape(d, t),
    +depth: N.lt(d, 32n), +bound: N.lt(U32.to_nat(B.pos.index(p)), L.pow2(d)), +width: N.le(U32.to_nat(n), 32n),
    +fit: N.le(U32.to_nat(n), U32.to_nat(U32.sub(32, B.pos.offset(p))))) -> Reads(msb, t, p, n, v):
  (left, right) = copies
  +k = B.pos.index(p)
  +s = B.pos.offset(p)
  ((narrow_lower(msb, t, k, s, n, v, d, left, depth, bound, width, fit), narrow_lower(msb, t, k, s, n, v, d, right, depth, bound, width, fit)),
    W.put_parts_noncross_read(t, k, msb, s, n, v, width, fit))

def wide_pair(+msb: Bool, +t: A.Tree, +d: Nat, +p: Nat, +n: U32, +v: U32, first: A.shape(d, t), copies: A.shape(d, t) & A.shape(d, t),
    +hd: N.lt(d, 32n), +bound: N.lt(U32.to_nat(B.pos.index(p)), L.pow2(d)),
    +next: N.lt(U32.to_nat(U32.add(B.pos.index(p), 1)), L.pow2(d)), +inc: N.lt(U32.to_nat(B.pos.index(p)), U32.to_nat(U32.add(B.pos.index(p), 1)))) ->
    Reads(msb, t, p, n, v):
  (second, current) = copies
  +k = B.pos.index(p)
  +s = B.pos.offset(p)
  ((wide_lower(msb, t, k, s, n, v, d, A.shape_copy(d, t, first), hd, bound, next, inc),
    wide_lower(msb, t, k, s, n, v, d, A.shape_copy(d, t, second), hd, bound, next, inc)),
   wide_current(msb, t, k, s, n, v, d, current, hd, bound, next, inc))

def wide(+msb: Bool, +t: A.Tree, +d: Nat, +p: Nat, +n: U32, +v: U32, copies: A.shape(d, t) & A.shape(d, t),
    +hd: N.lt(d, 31n), +bound: N.lt(U32.to_nat(B.pos.index(p)), L.pow2(d)), +start: N.le(p, W.capacity(d)),
    +ends: N.le(Nat.add(p, U32.to_nat(n)), W.capacity(d)), cross: {Nat.is_le(U32.to_nat(n), U32.to_nat(U32.sub(32, B.pos.offset(p)))) == False{} : Bool}) ->
    Reads(msb, t, p, n, v):
  (left, rest) = copies
  +depth = N.lt_trans(d, 31n, 32n, hd, {==})
  +k = B.pos.index(p)
  +s = B.pos.offset(p)
  +k2 = U32.add(k, 1)
  +next = C.cross_next_index_lt(d, p, n, hd, ends, Read.strict_cross(p, n, cross))
  +inc : N.lt(U32.to_nat(k), U32.to_nat(k2)) = (%Equal.sym(Nat, U32.to_nat(k2), 1n+U32.to_nat(k), C.next_index_nat(d, p, hd, start)) :
    N.lt(U32.to_nat(k), _); N.lt_succ_self(U32.to_nat(k)))
  wide_pair(msb, t, d, p, n, v, left, A.shape_copy(d, t, rest), depth, bound, next, inc)

def ready_branch(fit: Bool, +msb: Bool, +t: A.Tree, +d: Nat, +p: Nat, +n: U32, +v: U32, sh: A.shape(d, t),
    +hd: N.lt(d, 31n), +inside: N.lt(p, W.capacity(d)), +ends: N.le(Nat.add(p, U32.to_nat(n)), W.capacity(d)), width: N.le(U32.to_nat(n), 32n),
    test: {Nat.is_le(U32.to_nat(n), U32.to_nat(U32.sub(32, B.pos.offset(p)))) == fit : Bool}) -> Reads(msb, t, p, n, v):
  match fit:
    case True{}:
      narrow(msb, t, d, p, n, v, A.shape_copy(d, t, sh), N.lt_trans(d, 31n, 32n, hd, {==}), C.index_lt(d, p, hd, inside), width, test)
    case False{}:
      wide(msb, t, d, p, n, v, A.shape_copy(d, t, sh), hd, C.index_lt(d, p, hd, inside), N.le_of_lt(p, W.capacity(d), inside), ends, test)

def ready(+msb: Bool, +t: A.Tree, +d: Nat, +p: Nat, +n: U32, +v: U32, sh: A.shape(d, t),
    +hd: N.lt(d, 31n), +inside: N.lt(p, W.capacity(d)), +ends: N.le(Nat.add(p, U32.to_nat(n)), W.capacity(d)), width: N.le(U32.to_nat(n), 32n)) -> Reads(msb, t, p, n, v):
  ready_branch(Nat.is_le(U32.to_nat(n), U32.to_nat(U32.sub(32, B.pos.offset(p)))), msb, t, d, p, n, v, sh, hd, inside, ends, width, {==})
