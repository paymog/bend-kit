import Base
import bend-kit-lemmas@0.1.5.1/lemmas.bend as L
import bend-mathlib@0.8.0.0/nat.bend as N
import ./array-proof.bend as A
import ./bits.bend as B
import ./capacity-proof.bend as C
import ./field-proof.bend as F
import ./huff-window-growth-proof.bend as G
import ./huff-window-order-proof.bend as O
import ./huff-writer-cross-frame-proof.bend as Cross
import ./huff-writer-slice-frame-proof.bend as Slice
import ./huff-written-words-proof.bend as WordWrite
import ./position-proof.bend as P
import ./readback-proof.bend as Read
import ./writer-proof.bend as W

def slice_fit(+s: U32, +n: U32, off: N.le(U32.to_nat(s), 32n), fit: N.le(Nat.add(U32.to_nat(s), U32.to_nat(n)), 32n)) ->
    N.le(U32.to_nat(n), U32.to_nat(U32.sub(32, s))):
  +a = U32.to_nat(s)
  +k = U32.to_nat(n)
  +gap = U32.to_nat(U32.sub(32, s))
  O.cancel(a, k, gap, (%Equal.sym(Nat, Nat.add(a, gap), 32n, F.complement_sum(s, off)) : N.le(Nat.add(a, k), _); fit))

def settle(+msb: Bool, +t: A.Tree, +k: U32, +j: U32, +s: U32, +c: U32, +n: U32, +m: U32, +v: U32,
    room: O.Relation<k, j, s, c, n>, +sfit: N.le(U32.to_nat(s), 32n), +cfit: N.le(U32.to_nat(c), 32n), +width: N.le(U32.to_nat(n), 32n),
    lower: WordWrite.Lower(msb, t, j, c, m, v) & WordWrite.Lower(msb, t, j, c, m, v), cur: WordWrite.Current(msb, t, j, c, m, v)) ->
    {B.field(msb, n, W.join(msb, s, A.get(WordWrite.image(msb, t, j, c, m, v), k), A.get(WordWrite.image(msb, t, j, c, m, v), U32.add(k, 1)))) ==
      B.field(msb, n, W.join(msb, s, A.get(t, k), A.get(t, U32.add(k, 1)))) : U32}:
  match room:
    case O.Same{index, +fit}:
      +out = WordWrite.image(msb, t, j, c, m, v)
      %Equal.sym(U32, k, j, index) : {B.field(msb, n, W.join(msb, s, A.get(out, _), A.get(out, U32.add(_, 1)))) ==
        B.field(msb, n, W.join(msb, s, A.get(t, _), A.get(t, U32.add(_, 1)))) : U32}
      Slice.same_word(msb, s, n, c, m, v, A.get(t, j), A.get(t, U32.add(j, 1)), A.get(out, j), A.get(out, U32.add(j, 1)), width, sfit,
        slice_fit(s, n, sfit, N.le_trans(Nat.add(U32.to_nat(s), U32.to_nat(n)), U32.to_nat(c), 32n, fit, cfit)), fit, cur)
    case O.Adjacent{first, index, fit}:
      (left, _) = lower
      +out = WordWrite.image(msb, t, j, c, m, v)
      %Equal.sym(U32, U32.add(k, 1), j, index) : {B.field(msb, n, W.join(msb, s, A.get(out, k), A.get(out, _))) ==
        B.field(msb, n, W.join(msb, s, A.get(t, k), A.get(t, _))) : U32}
      Cross.high_change(msb, s, n, c, m, v, A.get(t, k), A.get(t, j), A.get(out, k), A.get(out, j), left(k, first), cur, width, fit)
    case O.Older{first, second}:
      (left, right) = lower
      +out = WordWrite.image(msb, t, j, c, m, v)
      +h = U32.add(k, 1)
      G.same(msb, s, n, A.get(t, k), A.get(t, h), A.get(out, k), A.get(out, h), left(k, first), right(h, second))

def bound32(+p: Nat) -> N.le(U32.to_nat(B.pos.offset(p)), 32n):
  N.le_trans(U32.to_nat(B.pos.offset(p)), 31n, 32n, P.offset_bound(p), {==})

def placed(+msb: Bool, +t: A.Tree, +d: Nat, +p: Nat, +q: Nat, +n: U32, +m: U32, +v: U32,
    +hd: N.lt(d, 31n), hp: N.le(Nat.add(p, U32.to_nat(n)), q), hq: N.le(q, W.capacity(d)), width: N.le(U32.to_nat(n), 32n),
    reads: (WordWrite.Lower(msb, t, B.pos.index(q), B.pos.offset(q), m, v) & WordWrite.Lower(msb, t, B.pos.index(q), B.pos.offset(q), m, v)) &
      WordWrite.Current(msb, t, B.pos.index(q), B.pos.offset(q), m, v)) ->
    {G.field(msb, WordWrite.image(msb, t, B.pos.index(q), B.pos.offset(q), m, v), p, n) == G.field(msb, t, p, n) : U32}:
  (lower, cur) = reads
  +out = WordWrite.image(msb, t, B.pos.index(q), B.pos.offset(q), m, v)
  G.observe(msb, out, t, p, n, settle(msb, t, B.pos.index(p), B.pos.index(q), B.pos.offset(p), B.pos.offset(q), n, m, v,
    O.order(d, p, q, n, hd, hp, hq), bound32(p), bound32(q), width, lower, cur))
