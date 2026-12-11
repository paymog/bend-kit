import Base
import ./archive-copy-proof.bend as A
import ./window-proof.bend as W
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N

def starts(+n: U32, +p: U32, +len: U32, fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(len))) -> N.le(U32.to_nat(p), U32.to_nat(len)):
  +a = U32.to_nat(p)
  +b = U32.to_nat(n)
  N.le_trans(a, Nat.add(a, b), U32.to_nat(len), N.le_add_right(a, b), fit)

def width(+n: U32, +p: U32, +len: U32, +fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(len))) ->
    N.le(U32.to_nat(n), U32.to_nat(U32.sub(len, p))):
  +a = U32.to_nat(p)
  +b = U32.to_nat(n)
  +c = U32.to_nat(len)
  %Equal.sym(Nat, U32.to_nat(U32.sub(len, p)), Nat.sub(c, a), L.u32_sub_nat(len, p, starts(n, p, len, fit))) : N.le(b, _)
  %N.add_sub_cancel(b, a) : N.le(_, Nat.sub(c, a))
  N.sub_le_sub_right(Nat.add(b, a), c, (%N.add_comm(a, b) : N.le(_, c); fit), a)

def slice(+len: U32, +a: Tree.Tree<U32>, +p: U32, +n: U32, +s: Tree.Tree<U32>,
    ca: A.Canonical(len, a), cs: A.Canonical(n, s), +l: Nat,
    ha: N.lt(Nat.add(U32.to_nat(len), 3n), l), hs: N.lt(Nat.add(U32.to_nat(n), 3n), l), hu: N.le(l, L.pow2(32n)),
    +fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(len)), view: {W.window(U32.to_nat(p), U32.to_nat(n), A.content(len, a)) == A.content(n, s) : String}) ->
    {Bytes.slice(Bytes.Bytes{len, Tree.reify(U32, a)}, p, n) == (Bytes.Bytes{len, Tree.reify(U32, a)}, Bytes.Bytes{n, Tree.reify(U32, s)}) : Bytes.Bytes & Bytes.Bytes}:
  A.slice(len, a, p, n, s, ca, cs, l, ha, hs, hu, A.count_exact(n, p, len, starts(n, p, len, fit), width(n, p, len, fit)), view)

def copy(+len: U32, +a: Tree.Tree<U32>, +p: U32, +n: U32, +s: Tree.Tree<U32>,
    ca: A.Canonical(len, a), cs: A.Canonical(n, s), +l: Nat,
    ha: N.lt(Nat.add(U32.to_nat(len), 3n), l), hs: N.lt(Nat.add(U32.to_nat(n), 3n), l), hu: N.le(l, L.pow2(32n)),
    +fit: N.le(Nat.add(U32.to_nat(p), U32.to_nat(n)), U32.to_nat(len)), view: {W.window(U32.to_nat(p), U32.to_nat(n), A.content(len, a)) == A.content(n, s) : String}) ->
    {Bytes.copy(n, Tree.reify(U32, a), Bytes.alloc(n), p, 0) == (Tree.reify(U32, a), Tree.reify(U32, s)) : Array<U32> & Array<U32>}:
  +start = starts(n, p, len, fit)
  A.copy(len, a, p, n, s, ca, cs, l, ha, hs, hu, A.min_left(p, len, start), A.count_exact(n, p, len, start, width(n, p, len, fit)), view)
