import Base
import bend-mathlib@0.8.0.0/nat.bend as N
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./array-proof.bend as A
import ./huff-count-nat-proof.bend as Exact
import ./huff-cursors-proof.bend as C

def tree(c: C.Cursors) -> A.Tree:
  C.CursorTable{t, ok} = c
  t

def nat_ne(a: Nat, b: Nat, h: N.lt(a, b)) -> {Nat.is_eq(b, a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Empty.absurd({True{} == False{} : Bool}, N.lt_zero(0n)(h))
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      nat_ne(p, q, h)

def distinct(+a: U32, +b: U32, h: N.lt(U32.to_nat(a), U32.to_nat(b))) -> {U32.is_eq(b, a) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(b, a), Nat.is_eq(U32.to_nat(b), U32.to_nat(a)), L.u32_is_eq_nat(b, a)) : {_ == False{} : Bool}
  nat_ne(U32.to_nat(a), U32.to_nat(b), h)

def open_index(+i: U32, +p: Nat, b: N.le(Nat.add(U32.to_nat(i), 1n+p), 18n)) -> N.le(1n+Nat.add(U32.to_nat(i), p), 18n):
  %N.add_succ(U32.to_nat(i), p) : N.le(_, 18n)
  b

def index_small(+i: U32, +p: Nat, b: N.le(Nat.add(U32.to_nat(i), 1n+p), 18n)) -> N.lt(U32.to_nat(i), 32n):
  N.lt_of_le_of_lt(U32.to_nat(i), 18n, 32n,
    N.le_trans(U32.to_nat(i), Nat.add(U32.to_nat(i), 1n+p), 18n, N.le_add_right(U32.to_nat(i), 1n+p), b), {==})

def bump_index(+i: U32, +p: Nat, +limit: Nat, width: {L.pow2(32n) == limit : Nat}, high: N.lt(18n, limit), b: N.le(Nat.add(U32.to_nat(i), 1n+p), 18n)) ->
    {U32.to_nat(U32.add(i, 1)) == 1n+U32.to_nat(i) : Nat}:
  Exact.inc(i, limit, width, N.lt_of_le_of_lt(1n+U32.to_nat(i), 18n, limit,
    N.le_trans(1n+U32.to_nat(i), 1n+Nat.add(U32.to_nat(i), p), 18n, N.le_add_right(1n+U32.to_nat(i), p), open_index(i, p, b)), high))

def frame_step(+n: A.Tree, +l: U32, +j: U32, +v: U32, +p: Nat, b: N.le(Nat.add(U32.to_nat(l), 1n+p), 18n), +earlier: N.lt(U32.to_nat(j), U32.to_nat(l)),
    hs: A.shape(5n, n) & A.shape(5n, n), +out: A.Tree,
    go: A.shape(5n, A.set(n, l, v)) -> {A.get(out, j) == A.get(A.set(n, l, v), j) : U32}) ->
    {A.get(out, j) == A.get(n, j) : U32}:
  (sx, sy) = hs
  +il = index_small(l, p, b)
  %A.frame(5n, n, l, j, v, sx, {==}, il, N.lt_trans(U32.to_nat(j), U32.to_nat(l), 32n, earlier, il), distinct(j, l, earlier)) :
    {A.get(out, j) == _ : U32}
  go(A.set_shape(5n, n, l, v, sy))

def before(f: Nat, +l: U32, +q: U32, +code: U32, +slots: U32, +ok: Bool, +n: A.Tree, +hist: A.Tree, +j: U32,
    +limit: Nat, +width: {L.pow2(32n) == limit : Nat}, +high: N.lt(18n, limit), +b: N.le(Nat.add(U32.to_nat(l), f), 18n),
    +earlier: N.lt(U32.to_nat(j), U32.to_nat(l)), sh: A.shape(5n, n)) ->
    {A.get(tree(C.next(f, l, q, code, slots, ok, n, hist)), j) == A.get(n, j) : U32}:
  match f:
    case 0n:
      {==}
    case 1n+ +p:
      +v = A.get(hist, q)
      +nx = U32.shln(U32.add(code, v), 1n)
      +sl = U32.mul(U32.sub(slots, v), 2)
      +yes = Bool.and(ok, U32.is_le(v, slots))
      +nl = U32.add(l, 1)
      +nt = A.set(n, l, nx)
      +en = bump_index(l, p, limit, width, high, b)
      frame_step(n, l, j, nx, p, b, earlier, A.shape_copy(5n, n, sh), tree(C.next(p, nl, l, nx, sl, yes, nt, hist)),
        s => before(p, nl, l, nx, sl, yes, nt, hist, j, limit, width, high,
          (%Equal.sym(Nat, U32.to_nat(nl), 1n+U32.to_nat(l), en) : N.le(Nat.add(_, p), 18n); open_index(l, p, b)),
          (%Equal.sym(Nat, U32.to_nat(nl), 1n+U32.to_nat(l), en) : N.lt(U32.to_nat(j), _)
           N.lt_trans(U32.to_nat(j), U32.to_nat(l), 1n+U32.to_nat(l), earlier, N.lt_succ_self(U32.to_nat(l)))), s))

def written(+p: Nat, +l: U32, +q: U32, +code: U32, +slots: U32, +ok: Bool, +n: A.Tree, +hist: A.Tree,
    +limit: Nat, +width: {L.pow2(32n) == limit : Nat}, +high: N.lt(18n, limit),
    +b: N.le(Nat.add(U32.to_nat(l), 1n+p), 18n), sh: A.shape(5n, n)) ->
    {A.get(tree(C.next(1n+p, l, q, code, slots, ok, n, hist)), l) == U32.shln(U32.add(code, A.get(hist, q)), 1n) : U32}:
  +v = A.get(hist, q)
  +nx = U32.shln(U32.add(code, v), 1n)
  +sl = U32.mul(U32.sub(slots, v), 2)
  +yes = Bool.and(ok, U32.is_le(v, slots))
  +nl = U32.add(l, 1)
  +nt = A.set(n, l, nx)
  +en = bump_index(l, p, limit, width, high, b)
  %Equal.sym(U32, A.get(tree(C.next(p, nl, l, nx, sl, yes, nt, hist)), l), A.get(nt, l),
    before(p, nl, l, nx, sl, yes, nt, hist, l, limit, width, high,
      (%Equal.sym(Nat, U32.to_nat(nl), 1n+U32.to_nat(l), en) : N.le(Nat.add(_, p), 18n); open_index(l, p, b)),
      (%Equal.sym(Nat, U32.to_nat(nl), 1n+U32.to_nat(l), en) : N.lt(U32.to_nat(l), _); N.lt_succ_self(U32.to_nat(l))),
      A.set_shape(5n, n, l, nx, sh))) : {_ == nx : U32}
  A.get_set(n, l, nx)

def shape(f: Nat, +l: U32, +q: U32, +code: U32, +slots: U32, +ok: Bool, +n: A.Tree, +hist: A.Tree, h: A.shape(5n, n)) ->
    A.shape(5n, tree(C.next(f, l, q, code, slots, ok, n, hist))):
  match f:
    case 0n:
      h
    case 1n+ +p:
      +v = A.get(hist, q)
      +nx = U32.shln(U32.add(code, v), 1n)
      shape(p, U32.add(l, 1), l, nx, U32.mul(U32.sub(slots, v), 2), Bool.and(ok, U32.is_le(v, slots)), A.set(n, l, nx), hist, A.set_shape(5n, n, l, nx, h))
