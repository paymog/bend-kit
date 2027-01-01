import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./bits.bend as B
import ./array-proof.bend as A
import ./huff-array-writes-proof.bend as Writes
import ./huff-count-proof.bend as Count
import ./huff-cursors-proof.bend as C
import ./huff-program-proof.bend as P
import ./huff-reserve-proof.bend as R

def run(es: List<&2, B.Encoding>, +msb: Bool, +root: U32, +max: U32, r: R.Layout) -> R.Layout:
  match es r:
    case Nil{} R.Reserved{t, used}:
      R.Reserved{t, used}
    case Con{B.Encoding{s, +l, code}, tail} R.Reserved{t, used}:
      run(tail, msb, root, max, R.reserve(U32.is_gt(l, root), msb, root, max, l, code, t, used))

# Reservation advances the zero cursor; assignment never reads it.
def agrees(+a: A.Tree, +b: A.Tree) -> Data:
  {A.set(a, 0, 0) == A.set(b, 0, 0) : A.Tree}

def zero_ne(+i: U32, nz: {U32.is_eq(i, 0) == False{} : Bool}) -> {U32.is_eq(0, i) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(0, i), Nat.is_eq(0n, U32.to_nat(i)), L.u32_is_eq_nat(0, i)) : {_ == False{} : Bool}
  %N.is_eq_comm(U32.to_nat(i), 0n) : {_ == False{} : Bool}
  %L.u32_is_eq_nat(i, 0) : {_ == False{} : Bool}
  nz

def at(+a: A.Tree, +b: A.Tree, +i: U32, +hi: N.lt(U32.to_nat(i), 32n), +ni: {U32.is_eq(i, 0) == False{} : Bool},
    sa: A.shape(5n, a), sb: A.shape(5n, b), e: agrees(a, b)) -> {A.get(a, i) == A.get(b, i) : U32}:
  %A.frame(5n, a, 0, i, 0, sa, {==}, {==}, hi, zero_ne(i, ni)) : {_ == A.get(b, i) : U32}
  %A.frame(5n, b, 0, i, 0, sb, {==}, {==}, hi, zero_ne(i, ni)) : {A.get(A.set(a, 0, 0), i) == _ : U32}
  Equal.cong(A.Tree, U32, t => A.get(t, i), A.set(a, 0, 0), A.set(b, 0, 0), e)

def both(+a: A.Tree, +b: A.Tree, +l: U32, +hl: N.lt(U32.to_nat(l), 32n), +nl: {U32.is_eq(l, 0) == False{} : Bool},
    sa: A.shape(5n, a), sb: A.shape(5n, b), e: agrees(a, b), eq: {A.get(a, l) == A.get(b, l) : U32}) -> agrees(C.bump(a, l), C.bump(b, l)):
  +x = U32.add(A.get(a, l), 1)
  +y = U32.add(A.get(b, l), 1)
  %Equal.sym(A.Tree, A.set(C.bump(a, l), 0, 0), A.set(A.set(a, 0, 0), l, x),
    Writes.commute(5n, a, l, 0, x, 0, A.shape_copy(5n, a, sa), {==}, hl, {==}, nl)) : {_ == A.set(C.bump(b, l), 0, 0) : A.Tree}
  %Equal.sym(A.Tree, A.set(C.bump(b, l), 0, 0), A.set(A.set(b, 0, 0), l, y),
    Writes.commute(5n, b, l, 0, y, 0, A.shape_copy(5n, b, sb), {==}, hl, {==}, nl)) : {A.set(A.set(a, 0, 0), l, x) == _ : A.Tree}
  %e : {A.set(A.set(a, 0, 0), l, x) == A.set(_, l, y) : A.Tree}
  Equal.cong(U32, A.Tree, v => A.set(A.set(a, 0, 0), l, U32.add(v, 1)), A.get(a, l), A.get(b, l), eq)

def zero_only(+a: A.Tree, +b: A.Tree, e: agrees(a, b)) -> agrees(C.bump(a, 0), b):
  %Equal.sym(A.Tree, A.set(C.bump(a, 0), 0, 0), A.set(a, 0, 0), Writes.shadow(a, 0, U32.add(A.get(a, 0), 1), 0)) : {_ == A.set(b, 0, 0) : A.Tree}
  e

def zero_step(+msb: Bool, +root: U32, +max: U32, +l: U32, +a: A.Tree, +t: A.Tree, +used: U32, e: {l == 0 : U32}) ->
    {R.next(msb, root, max, l, a, t, used) == R.Reserved{t, used} : R.Layout}:
  %Equal.sym(U32, l, 0, e) : {R.next(msb, root, max, _, a, t, used) == R.Reserved{t, used} : R.Layout}
  %Equal.sym(Bool, U32.is_gt(0, root), False{}, P.zero_short(root)) : {R.reserve(_, msb, root, max, 0, A.get(a, 0), t, used) == R.Reserved{t, used} : R.Layout}
  {==}

def step(z: Bool, +msb: Bool, +root: U32, +max: U32, +s: U32, +l: U32, +a: A.Tree, +b: A.Tree, +t: A.Tree, +used: U32,
    +xs: List<&2, B.Code>, e: {U32.is_eq(l, 0) == z : Bool}, hl: N.lt(U32.to_nat(l), 32n), sa: A.shape(5n, a) & (A.shape(5n, a) & A.shape(5n, a)),
    sb: A.shape(5n, b) & (A.shape(5n, b) & A.shape(5n, b)), +relation: agrees(a, b),
    rest: @x:A.Tree -> @y:A.Tree -> @r:R.Layout -> A.shape(5n, x) -> A.shape(5n, y) -> agrees(x, y) ->
      {R.run(xs, msb, root, max, x, r) == run(C.ordered(xs, y), msb, root, max, r) : R.Layout}) ->
    {R.run(xs, msb, root, max, C.bump(a, l), R.next(msb, root, max, l, a, t, used)) ==
      run(C.pick(List<&2, B.Encoding>, z, u => C.ordered(xs, b), u => Con{C.stamp(b, s, l), C.ordered(xs, C.bump(b, l))}), msb, root, max, R.Reserved{t, used}) : R.Layout}:
  match z:
    case True{}:
      (s1, s2) = sa
      (b1, b2) = sb
      +eq = Count.same_index(l, 0, e)
      %Equal.sym(R.Layout, R.next(msb, root, max, l, a, t, used), R.Reserved{t, used}, zero_step(msb, root, max, l, a, t, used, eq)) :
        {R.run(xs, msb, root, max, C.bump(a, l), _) == run(C.ordered(xs, b), msb, root, max, R.Reserved{t, used}) : R.Layout}
      %Equal.sym(U32, l, 0, eq) :
        {R.run(xs, msb, root, max, C.bump(a, _), R.Reserved{t, used}) == run(C.ordered(xs, b), msb, root, max, R.Reserved{t, used}) : R.Layout}
      rest(C.bump(a, 0), b, R.Reserved{t, used}, A.set_shape(5n, a, 0, U32.add(A.get(a, 0), 1), s1), b1, zero_only(a, b, relation))
    case False{}:
      (a1, a2) = sa
      (a3, a4) = a2
      (b1, b2) = sb
      (b3, b4) = b2
      +hl = hl
      +e = e
      +layout = R.next(msb, root, max, l, a, t, used)
      +same = at(a, b, l, hl, e, a3, b3, relation)
      %same :
        {R.run(xs, msb, root, max, C.bump(a, l), layout) ==
          run(C.ordered(xs, C.bump(b, l)), msb, root, max, R.reserve(U32.is_gt(l, root), msb, root, max, l, _, t, used)) : R.Layout}
      rest(C.bump(a, l), C.bump(b, l), layout, A.set_shape(5n, a, l, U32.add(A.get(a, l), 1), a1), A.set_shape(5n, b, l, U32.add(A.get(b, l), 1), b1),
        both(a, b, l, hl, e, a4, b4, relation, same))

def shape_three(+a: A.Tree, s: A.shape(5n, a) & A.shape(5n, a)) -> A.shape(5n, a) & (A.shape(5n, a) & A.shape(5n, a)):
  (p, q) = s
  (p, A.shape_copy(5n, a, q))

def exact(xs: List<&2, B.Code>, +msb: Bool, +root: U32, +max: U32, +a: A.Tree, +b: A.Tree, r: R.Layout,
    sa: A.shape(5n, a), sb: A.shape(5n, b), relation: agrees(a, b), bounded: Count.bounded(xs)) ->
    {R.run(xs, msb, root, max, a, r) == run(C.ordered(xs, b), msb, root, max, r) : R.Layout}:
  match xs r:
    case Nil{} R.Reserved{t, used}:
      {==}
    case Con{B.Code{+s, +l}, +tail} R.Reserved{+t, +used}:
      (h, hs) = bounded
      step(U32.is_eq(l, 0), msb, root, max, s, l, a, b, t, used, tail, {==}, h, shape_three(a, A.shape_copy(5n, a, sa)), shape_three(b, A.shape_copy(5n, b, sb)), relation,
        x => y => next => sx => sy => same => exact(tail, msb, root, max, x, y, next, sx, sy, same, hs))
