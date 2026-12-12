import Base
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-mathlib@0.8.0.0/nat.bend as N
import ./bits.bend as B
import ./field-proof.bend as F
import ./writer-proof.bend as W
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import ./array-proof.bend as A

def first(x: U32 & U32) -> U32:
  (a, b) = x
  a

def view(+msb: Bool, +k: U32, +word: U32) -> U32:
  B.field(msb, k, Bool.pick(U32, msb, Bytes.bswap(word), word))

def lsb(+k: U32, +s: U32, +n: U32, +v: U32, +old: U32, fits: N.le(U32.to_nat(k), U32.to_nat(s))) ->
    {view(False{}, k, U32.or(old, first(B.parts(False{}, s, n, v)))) == view(False{}, k, old) : U32}:
  +j = U32.to_nat(k)
  +d = U32.to_nat(s)
  +x = U32.and(v, B.mask(n))
  +p = U32.shln(x, d)
  +next = U32.or(old, p)
  +w = F.word(old)
  +z = F.word(x)
  +out = F.word(next)
  +lo = F.low(32n, j, w)
  %Equal.sym(U32, view(False{}, k, next), U32{F.low(32n, j, out)}, F.and_mask_word(next, k)) : {_ == view(False{}, k, old) : U32}
  %Equal.sym(U32, view(False{}, k, old), U32{lo}, F.and_mask_word(old, k)) : {U32{F.low(32n, j, out)} == _ : U32}
  %Equal.sym(Word(32n), out, Word.or(32n, w, F.word(p)), F.word_or(old, p)) : {U32{F.low(32n, j, _)} == U32{lo} : U32}
  %Equal.sym(Word(32n), F.word(p), F.wshl(d, 32n, z), F.word_shln(d, x)) : {U32{F.low(32n, j, Word.or(32n, w, _))} == U32{lo} : U32}
  Equal.cong(Word(32n), U32, q => U32{q}, F.low(32n, j, Word.or(32n, w, F.wshl(d, 32n, z))), lo, F.low_or_shift(32n, j, d, w, z, fits))

def msb(+k: U32, +s: U32, +n: U32, +v: U32, +old: U32, fit: N.le(U32.to_nat(k), U32.to_nat(s)), wide: N.le(U32.to_nat(k), 32n)) ->
    {view(True{}, k, U32.or(old, first(B.parts(True{}, s, n, v)))) == view(True{}, k, old) : U32}:
  +start = U32.shln(v, U32.to_nat(U32.sub(32, n)))
  +s0 = U32.to_nat(s)
  +c = U32.to_nat(U32.sub(32, k))
  +d = U32.shrn(start, s0)
  +x = Bytes.bswap(d)
  +y = Bytes.bswap(old)
  +t = U32.shrn(y, c)
  %Equal.sym(U32, Bytes.bswap(U32.or(old, x)), U32.or(y, Bytes.bswap(x)), F.bswap_or(old, x)) : {U32.shrn(_, c) == t : U32}
  %Equal.sym(U32, Bytes.bswap(x), d, F.bswap_invol(d)) : {U32.shrn(U32.or(y, _), c) == t : U32}
  %Equal.sym(U32, U32.shrn(U32.or(y, d), c), U32.or(t, U32.shrn(d, c)), F.shrn_or(c, y, d)) : {_ == t : U32}
  %Equal.sym(U32, U32.shrn(d, c), 0, F.shrn_shrn_zero(c, s0, start, F.complement_lower(k, s0, wide, fit))) : {U32.or(t, _) == t : U32}
  W.or_zero(t)

def preserve(order: Bool, +k: U32, +s: U32, +n: U32, +v: U32, +old: U32, fit: N.le(U32.to_nat(k), U32.to_nat(s)), wide: N.le(U32.to_nat(k), 32n)) ->
    {view(order, k, U32.or(old, first(B.parts(order, s, n, v)))) == view(order, k, old) : U32}:
  match order:
    case False{}: lsb(k, s, n, v, old, fit)
    case True{}: msb(k, s, n, v, old, fit, wide)

def old_word(+d: Nat, +tree: A.Tree, +k: U32, +j: U32, parts: U32 & U32,
    shape: A.shape(d, tree) & A.shape(d, tree), +depth: N.lt(d, 32n), hi: N.lt(U32.to_nat(k), L.pow2(d)),
    hn: N.lt(U32.to_nat(U32.add(k, 1)), L.pow2(d)), +hj: N.lt(U32.to_nat(j), L.pow2(d)),
    a: {U32.is_eq(k, j) == False{} : Bool}, b: {U32.is_eq(U32.add(k, 1), j) == False{} : Bool}) ->
    {A.get(W.put_parts(tree, k, parts), j) == A.get(tree, j) : U32}:
  (+v, +w) = parts
  (s1, s2) = shape
  +x = W.or_if(U32.is_ne(v, 0), tree, k, v)
  +y = W.put(tree, k, v, w)
  Equal.trans(U32, A.get(y, j), A.get(x, j), A.get(tree, j),
    W.or_frame(d, x, U32.add(k, 1), j, w, W.or_shape(d, U32.is_ne(v, 0), tree, k, v, s1), depth, hn, hj, b),
    W.or_frame(d, tree, k, j, v, s2, depth, hi, hj, a))

def current_word(order: Bool, +d: Nat, +tree: A.Tree, +k: U32, +s: U32, +n: U32, +v: U32, +h: U32,
    shape: A.shape(d, tree), depth: N.lt(d, 32n), hi: N.lt(U32.to_nat(k), L.pow2(d)),
    hn: N.lt(U32.to_nat(U32.add(k, 1)), L.pow2(d)), ne: {U32.is_eq(U32.add(k, 1), k) == False{} : Bool},
    hp: N.le(U32.to_nat(h), U32.to_nat(s)), wide: N.le(U32.to_nat(h), 32n)) ->
    {view(order, h, A.get(W.put_parts(tree, k, B.parts(order, s, n, v)), k)) == view(order, h, A.get(tree, k)) : U32}:
  match order:
    case False{}:
      +m = U32.and(v, B.mask(n))
      +a = U32.shln(m, U32.to_nat(s))
      +b = U32.shrn(m, U32.to_nat(U32.sub(32, s)))
      %Equal.sym(U32, A.get(W.put(tree, k, a, b), k), U32.or(A.get(tree, k), a), W.put_read_low(d, tree, k, a, b, shape, depth, hi, hn, ne)) :
        {view(False{}, h, _) == view(False{}, h, A.get(tree, k)) : U32}
      lsb(h, s, n, v, A.get(tree, k), hp)
    case True{}:
      +m = U32.shln(v, U32.to_nat(U32.sub(32, n)))
      +a = Bytes.bswap(U32.shrn(m, U32.to_nat(s)))
      +b = Bytes.bswap(U32.shln(m, U32.to_nat(U32.sub(32, s))))
      %Equal.sym(U32, A.get(W.put(tree, k, a, b), k), U32.or(A.get(tree, k), a), W.put_read_low(d, tree, k, a, b, shape, depth, hi, hn, ne)) :
        {view(True{}, h, _) == view(True{}, h, A.get(tree, k)) : U32}
      msb(h, s, n, v, A.get(tree, k), hp, wide)
