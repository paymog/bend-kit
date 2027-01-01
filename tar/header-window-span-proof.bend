import Base
import ./header-relocate-proof.bend as R
import ./window-proof.bend as W
import ./window-relocate-proof.bend as Rel
import ../bytes/append-proof.bend as Packed
import ../bytes/canonical-model.bend as M
import ../bits/array-proof.bend as Shape
import ../lemmas/array.bend as Tree
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def position(+f: Nat, +i: U32, +p: U32, +cap: Nat, +lim: N.le(cap, L.pow2(32n)),
    +inside: N.lt(U32.to_nat(i), f), +range: N.le(Nat.add(f, U32.to_nat(p)), cap)) ->
    {Packed.advance(U32.to_nat(i), p) == U32.add(p, i) : U32}:
  Packed.advance_index(p, i, cap, Rel.index_below(U32.to_nat(i), f, U32.to_nat(p), cap, inside, range), lim)

def span(+f: Nat, +count: Nat, +x: U32, +y: U32, +i: U32, +da: Nat, +db: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
    sa: Shape.shape(da, Packed.as_bits(a)) & Shape.shape(da, Packed.as_bits(a)), sb: Shape.shape(db, Packed.as_bits(b)) & Shape.shape(db, Packed.as_bits(b)),
    +ha: N.lt(da, 31n), +hb: N.lt(db, 31n), +ma: N.le(Nat.mul(L.pow2(da), 4n), L.pow2(32n)), +mb: N.le(Nat.mul(L.pow2(db), 4n), L.pow2(32n)),
    +fa: N.le(Nat.add(f, U32.to_nat(x)), Nat.mul(L.pow2(da), 4n)), +fb: N.le(Nat.add(f, U32.to_nat(y)), Nat.mul(L.pow2(db), 4n)),
    +inside: N.lt(U32.to_nat(i), f), +len: N.le(Nat.add(U32.to_nat(i), count), f),
    view: {W.window(U32.to_nat(x), f, M.bytes_of(a)) == W.window(U32.to_nat(y), f, M.bytes_of(b)) : String}) -> R.BytesAt(count, a, b, U32.add(x, i), U32.add(y, i)):
  %position(f, i, x, Nat.mul(L.pow2(da), 4n), ma, inside, fa) : R.BytesAt(count, a, b, _, U32.add(y, i))
  %position(f, i, y, Nat.mul(L.pow2(db), 4n), mb, inside, fb) : R.BytesAt(count, a, b, Packed.advance(U32.to_nat(i), x), _)
  Rel.bytes_loop(count, f, U32.to_nat(i), da, db, a, b, x, y, sa, sb, ha, hb, ma, mb, fa, fb, len, view)

def byte(+f: Nat, +x: U32, +y: U32, +i: U32, +da: Nat, +db: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
    sa: Shape.shape(da, Packed.as_bits(a)), sb: Shape.shape(db, Packed.as_bits(b)),
    +ha: N.lt(da, 31n), +hb: N.lt(db, 31n), +ma: N.le(Nat.mul(L.pow2(da), 4n), L.pow2(32n)), +mb: N.le(Nat.mul(L.pow2(db), 4n), L.pow2(32n)),
    +fa: N.le(Nat.add(f, U32.to_nat(x)), Nat.mul(L.pow2(da), 4n)), +fb: N.le(Nat.add(f, U32.to_nat(y)), Nat.mul(L.pow2(db), 4n)),
    +inside: N.lt(U32.to_nat(i), f), view: {W.window(U32.to_nat(x), f, M.bytes_of(a)) == W.window(U32.to_nat(y), f, M.bytes_of(b)) : String}) ->
    {Packed.peek(a, U32.add(x, i)) == Packed.peek(b, U32.add(y, i)) : U32}:
  +j = U32.to_nat(i)
  +ca = Nat.mul(L.pow2(da), 4n)
  +cb = Nat.mul(L.pow2(db), 4n)
  %position(f, i, x, ca, ma, inside, fa) : {Packed.peek(a, _) == Packed.peek(b, U32.add(y, i)) : U32}
  %position(f, i, y, cb, mb, inside, fb) : {Packed.peek(a, Packed.advance(j, x)) == Packed.peek(b, _) : U32}
  Rel.bytes_at(f, j, da, db, a, b, x, y, M.triple(da, a, sa), M.triple(db, b, sb), ha, hb, inside,
    Rel.byte_fit(j, f, x, ca, ma, inside, fa), Rel.byte_fit(j, f, y, cb, mb, inside, fb), view)

def word(+f: Nat, +x: U32, +y: U32, +i: U32, +da: Nat, +db: Nat, +a: Tree.Tree<U32>, +b: Tree.Tree<U32>,
    sa: Shape.shape(da, Packed.as_bits(a)), sb: Shape.shape(db, Packed.as_bits(b)),
    +ha: N.lt(da, 31n), +hb: N.lt(db, 31n), +ma: N.le(L.pow2(da), L.pow2(32n)), +mb: N.le(L.pow2(db), L.pow2(32n)),
    +fa: N.le(Nat.add(f, U32.to_nat(x)), L.pow2(da)), +fb: N.le(Nat.add(f, U32.to_nat(y)), L.pow2(db)),
    +inside: N.lt(U32.to_nat(i), f),
    view: {W.window(Nat.mul(U32.to_nat(x), 4n), Nat.mul(f, 4n), M.bytes_of(a)) == W.window(Nat.mul(U32.to_nat(y), 4n), Nat.mul(f, 4n), M.bytes_of(b)) : String}) ->
    {Tree.read(U32, a, U32.add(x, i)) == Tree.read(U32, b, U32.add(y, i)) : U32}:
  +j = U32.to_nat(i)
  +ca = L.pow2(da)
  +cb = L.pow2(db)
  %position(f, i, x, ca, ma, inside, fa) : {Tree.read(U32, a, _) == Tree.read(U32, b, U32.add(y, i)) : U32}
  %position(f, i, y, cb, mb, inside, fb) : {Tree.read(U32, a, Packed.advance(j, x)) == Tree.read(U32, b, _) : U32}
  Rel.words_at(f, j, da, db, a, b, x, y, M.triple(da, a, sa), M.triple(db, b, sb), ha, hb, inside,
    Rel.byte_fit(j, f, x, ca, ma, inside, fa), Rel.byte_fit(j, f, y, cb, mb, inside, fb), view)
