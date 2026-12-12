import Base
import ./window-proof.bend as W
import ./header-relocate-proof.bend as Rel
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as M
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def index_below(+i: Nat, +f: Nat, +p: Nat, +cap: Nat, h: N.lt(i, f), room: N.le(Nat.add(f, p), cap)) -> N.lt(Nat.add(i, p), cap):
  N.lt_of_lt_of_le(Nat.add(i, p), Nat.add(f, p), cap, N.add_lt_add_right(i, f, p, h), room)

def byte_pos(+i: Nat, +p: U32, +cap: Nat, bound: N.lt(Nat.add(i, U32.to_nat(p)), cap), small: N.le(cap, L.pow2(32n))) ->
    {U32.to_nat(Packed.advance(i, p)) == Nat.add(U32.to_nat(p), i) : Nat}:
  Equal.trans(Nat, U32.to_nat(Packed.advance(i, p)), Nat.add(i, U32.to_nat(p)), Nat.add(U32.to_nat(p), i), Packed.advance_nat(i, p, cap, small, bound), N.add_comm(i, U32.to_nat(p)))

def word_pos(+i: Nat, +p: U32, e: {U32.to_nat(Packed.advance(i, p)) == Nat.add(U32.to_nat(p), i) : Nat}) ->
    {Nat.mul(U32.to_nat(Packed.advance(i, p)), 4n) == Nat.add(Nat.mul(U32.to_nat(p), 4n), Nat.mul(i, 4n)) : Nat}:
  %Equal.sym(Nat, U32.to_nat(Packed.advance(i, p)), Nat.add(U32.to_nat(p), i), e) :
    {Nat.mul(_, 4n) == Nat.add(Nat.mul(U32.to_nat(p), 4n), Nat.mul(i, 4n)) : Nat}
  N.add_mul(U32.to_nat(p), i, 4n)

def byte_fit(+i: Nat, +f: Nat, +p: U32, +cap: Nat, +small: N.le(cap, L.pow2(32n)), h: N.lt(i, f), room: N.le(Nat.add(f, U32.to_nat(p)), cap)) ->
    {U32.to_nat(Packed.advance(i, p)) == Nat.add(U32.to_nat(p), i) : Nat} & N.lt(U32.to_nat(Packed.advance(i, p)), cap):
  +b = index_below(i, f, U32.to_nat(p), cap, h, room)
  +e = Packed.advance_nat(i, p, cap, small, b)
  (Equal.trans(Nat, U32.to_nat(Packed.advance(i, p)), Nat.add(i, U32.to_nat(p)), Nat.add(U32.to_nat(p), i), e, N.add_comm(i, U32.to_nat(p))),
   (%Equal.sym(Nat, U32.to_nat(Packed.advance(i, p)), Nat.add(i, U32.to_nat(p)), e) : N.lt(_, cap); b))

def equal_at(+a: String, +b: String, +f: Nat, +m: Nat, +p: Nat, +q: Nat, +i: Nat, +r: Nat, +s: Nat,
    ep: {r == Nat.add(p, i) : Nat}, eq: {s == Nat.add(q, i) : Nat}, h: N.le(Nat.add(i, m), f),
    view: {W.window(p, f, a) == W.window(q, f, b) : String}) -> {W.window(r, m, a) == W.window(s, m, b) : String}:
  %Equal.sym(Nat, r, Nat.add(p, i), ep) : {W.window(_, m, a) == W.window(s, m, b) : String}
  %Equal.sym(Nat, s, Nat.add(q, i), eq) : {W.window(Nat.add(p, i), m, a) == W.window(_, m, b) : String}
  W.sub_equal(f, p, q, i, m, a, b, h, view)

def bytes_at(+f: Nat, +i: Nat, +da: Nat, +db: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +q: U32,
    sa: M.Shape3(da, a), sb: M.Shape3(db, b), ha: N.lt(da, 31n), hb: N.lt(db, 31n), +h: N.lt(i, f),
    pa: ({U32.to_nat(Packed.advance(i, p)) == Nat.add(U32.to_nat(p), i) : Nat} & N.lt(U32.to_nat(Packed.advance(i, p)), Nat.mul(L.pow2(da), 4n))),
    pb: ({U32.to_nat(Packed.advance(i, q)) == Nat.add(U32.to_nat(q), i) : Nat} & N.lt(U32.to_nat(Packed.advance(i, q)), Nat.mul(L.pow2(db), 4n))),
    view: {W.window(U32.to_nat(p), f, M.bytes_of(a)) == W.window(U32.to_nat(q), f, M.bytes_of(b)) : String}) ->
    {Packed.peek(a, Packed.advance(i, p)) == Packed.peek(b, Packed.advance(i, q)) : U32}:
  (ex, bx) = pa
  (ey, by) = pb
  +x = Packed.advance(i, p)
  +y = Packed.advance(i, q)
  W.byte_equal(da, db, a, b, x, y, sa, sb, ha, hb, bx, by,
    equal_at(M.bytes_of(a), M.bytes_of(b), f, 1n, U32.to_nat(p), U32.to_nat(q), i, U32.to_nat(x), U32.to_nat(y), ex, ey,
      (%N.add_comm(1n, i) : N.le(_, f); N.succ_le_of_lt(i, f, h)), view))

def words_at(+f: Nat, +i: Nat, +da: Nat, +db: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +q: U32,
    sa: M.Shape3(da, a), sb: M.Shape3(db, b), ha: N.lt(da, 31n), hb: N.lt(db, 31n), h: N.lt(i, f),
    pa: ({U32.to_nat(Packed.advance(i, p)) == Nat.add(U32.to_nat(p), i) : Nat} & N.lt(U32.to_nat(Packed.advance(i, p)), L.pow2(da))),
    pb: ({U32.to_nat(Packed.advance(i, q)) == Nat.add(U32.to_nat(q), i) : Nat} & N.lt(U32.to_nat(Packed.advance(i, q)), L.pow2(db))),
    view: {W.window(Nat.mul(U32.to_nat(p), 4n), Nat.mul(f, 4n), M.bytes_of(a)) == W.window(Nat.mul(U32.to_nat(q), 4n), Nat.mul(f, 4n), M.bytes_of(b)) : String}) ->
    {Tree.read(U32, a, Packed.advance(i, p)) == Tree.read(U32, b, Packed.advance(i, q)) : U32}:
  (ex, bx) = pa
  (ey, by) = pb
  +x = Packed.advance(i, p)
  +y = Packed.advance(i, q)
  +i4 = Nat.mul(i, 4n)
  W.word_equal(da, db, a, b, x, y, sa, sb, ha, hb, bx, by,
    equal_at(M.bytes_of(a), M.bytes_of(b), Nat.mul(f, 4n), 4n, Nat.mul(U32.to_nat(p), 4n), Nat.mul(U32.to_nat(q), 4n),
      i4, Nat.mul(U32.to_nat(x), 4n), Nat.mul(U32.to_nat(y), 4n), word_pos(i, p, ex), word_pos(i, q, ey),
      (%N.add_comm(4n, i4) : N.le(_, Nat.mul(f, 4n)); N.mul_le_mul_right(1n+i, f, 4n, N.succ_le_of_lt(i, f, h))), view))

def advance_next(+i: Nat, +p: U32) -> {Packed.advance(1n+i, p) == U32.add(Packed.advance(i, p), 1) : U32}:
  %N.add_comm(i, 1n) : {Packed.advance(_, p) == U32.add(Packed.advance(i, p), 1) : U32}
  Packed.advance_add(i, 1n, p)

def bump(+i: Nat, +k: Nat, +f: Nat, h: N.le(Nat.add(i, 1n+k), f)) -> N.le(Nat.add(1n+i, k), f):
  %N.add_succ(i, k) : N.le(_, f)
  h

def current(+i: Nat, +k: Nat, +f: Nat, h: N.le(Nat.add(1n+i, k), f)) -> N.lt(i, f):
  N.lt_of_lt_of_le(i, 1n+Nat.add(i, k), f,
    N.lt_of_le_of_lt(i, Nat.add(i, k), 1n+Nat.add(i, k), N.le_add_right(i, k), N.lt_succ_self(Nat.add(i, k))), h)

def bytes_loop(left: Nat, +f: Nat, +i: Nat, +da: Nat, +db: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +q: U32,
    sa: Shape.shape(da, Packed.as_bits(a)) & Shape.shape(da, Packed.as_bits(a)), sb: Shape.shape(db, Packed.as_bits(b)) & Shape.shape(db, Packed.as_bits(b)),
    +ha: N.lt(da, 31n), +hb: N.lt(db, 31n), +ma: N.le(Nat.mul(L.pow2(da), 4n), L.pow2(32n)), +mb: N.le(Nat.mul(L.pow2(db), 4n), L.pow2(32n)),
    +fa: N.le(Nat.add(f, U32.to_nat(p)), Nat.mul(L.pow2(da), 4n)), +fb: N.le(Nat.add(f, U32.to_nat(q)), Nat.mul(L.pow2(db), 4n)),
    count: N.le(Nat.add(i, left), f), +view: {W.window(U32.to_nat(p), f, M.bytes_of(a)) == W.window(U32.to_nat(q), f, M.bytes_of(b)) : String}) ->
    Rel.BytesAt(left, a, b, Packed.advance(i, p), Packed.advance(i, q)):
  match left:
    case 0n: Unit{}
    case 1n+ +k:
      (xa, ya) = sa
      (xb, yb) = sb
      +next = bump(i, k, f, count)
      +h = current(i, k, f, next)
      head = bytes_at(f, i, da, db, a, b, p, q, M.triple(da, a, xa), M.triple(db, b, xb), ha, hb, h,
        byte_fit(i, f, p, Nat.mul(L.pow2(da), 4n), ma, h, fa), byte_fit(i, f, q, Nat.mul(L.pow2(db), 4n), mb, h, fb), view)
      tail : Rel.BytesAt(k, a, b, U32.add(Packed.advance(i, p), 1), U32.add(Packed.advance(i, q), 1)) =
        (%advance_next(i, p) : Rel.BytesAt(k, a, b, _, U32.add(Packed.advance(i, q), 1));
         %advance_next(i, q) : Rel.BytesAt(k, a, b, Packed.advance(1n+i, p), _);
         bytes_loop(k, f, 1n+i, da, db, a, b, p, q, Shape.shape_copy(da, Packed.as_bits(a), ya), Shape.shape_copy(db, Packed.as_bits(b), yb),
           ha, hb, ma, mb, fa, fb, next, view))
      (head, tail)

def words_loop(left: Nat, +f: Nat, +i: Nat, +da: Nat, +db: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>, +p: U32, +q: U32,
    sa: Shape.shape(da, Packed.as_bits(a)) & Shape.shape(da, Packed.as_bits(a)), sb: Shape.shape(db, Packed.as_bits(b)) & Shape.shape(db, Packed.as_bits(b)),
    +ha: N.lt(da, 31n), +hb: N.lt(db, 31n), +ma: N.le(L.pow2(da), L.pow2(32n)), +mb: N.le(L.pow2(db), L.pow2(32n)),
    +fa: N.le(Nat.add(f, U32.to_nat(p)), L.pow2(da)), +fb: N.le(Nat.add(f, U32.to_nat(q)), L.pow2(db)),
    count: N.le(Nat.add(i, left), f), +view: {W.window(Nat.mul(U32.to_nat(p), 4n), Nat.mul(f, 4n), M.bytes_of(a)) == W.window(Nat.mul(U32.to_nat(q), 4n), Nat.mul(f, 4n), M.bytes_of(b)) : String}) ->
    Rel.Words(left, a, b, Packed.advance(i, p), Packed.advance(i, q)):
  match left:
    case 0n: Unit{}
    case 1n+ +k:
      (xa, ya) = sa
      (xb, yb) = sb
      +next = bump(i, k, f, count)
      +h = current(i, k, f, next)
      head = words_at(f, i, da, db, a, b, p, q, M.triple(da, a, xa), M.triple(db, b, xb), ha, hb, h,
        byte_fit(i, f, p, L.pow2(da), ma, h, fa), byte_fit(i, f, q, L.pow2(db), mb, h, fb), view)
      tail : Rel.Words(k, a, b, U32.add(Packed.advance(i, p), 1), U32.add(Packed.advance(i, q), 1)) =
        (%advance_next(i, p) : Rel.Words(k, a, b, _, U32.add(Packed.advance(i, q), 1));
         %advance_next(i, q) : Rel.Words(k, a, b, Packed.advance(1n+i, p), _);
         words_loop(k, f, 1n+i, da, db, a, b, p, q, Shape.shape_copy(da, Packed.as_bits(a), ya), Shape.shape_copy(db, Packed.as_bits(b), yb),
           ha, hb, ma, mb, fa, fb, next, view))
      (head, tail)
