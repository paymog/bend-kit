# br.sym on a checked table: where the stream holds symbol s's code, it reads s and the code's bits.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./reader-proof.bend as R
import ./huff-proof.bend as H
import ./zlib.bend as Z
import ../lemmas/array.bend as Tree
import ../bits/field-proof.bend as Field
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def not_true(b: Bool, e: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MNat.internal_false_ne_true(e))

def code_l_le(+v: U32) -> MNat.le(U32.to_nat(H.code_l(v)), 32n):
  %Equal.sym(Nat, U32.to_nat(U32.and(v, 31)), Nat.mod(U32.to_nat(v), 32n), Field.mask_mod(v, 5, {==})) : MNat.le(_, 32n)
  MNat.le_of_lt(Nat.mod(U32.to_nat(v), 32n), 32n, MNat.mod_lt(U32.to_nat(v), 31n))

def sym_dec(+d: Nat, +max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +s: U32, +l: U32, hl: R.LsbLast(last), ent: H.Ent(tt, ts, max, R.wv(tb, p), s, l), +hnz: {U32.is_ne(l, 0) == True{} : Bool}, +hpl: MNat.le(Nat.add(p, U32.to_nat(l)), total)) -> {Z.br.sym(H.hf(max, tt, ts), R.br(tb, total, p, last)) == (H.hf(max, tt, ts), R.br(tb, total, Nat.add(p, U32.to_nat(l)), Some{False{}}), s) : Bits.Huff & Z.Br & U32}:
  match ent:
    case Tuple{+e31, +e5}:
      %Equal.sym(Bits.Huff & Bits.Reader & Maybe<&2, U32>, Bits.Huff.decode(H.hf(max, tt, ts), R.rd(tb, total, p, last)), (H.hf(max, tt, ts), R.rd(tb, total, Nat.add(p, U32.to_nat(l)), Some{False{}}), Some{s}), H.dec_eq(d, max, tt, ts, tb, total, p, last, s, l, hl, e31, e5, hnz, hpl)) : {Z.br.sym.got(False{}, _) == (H.hf(max, tt, ts), R.br(tb, total, Nat.add(p, U32.to_nat(l)), Some{False{}}), s) : Bits.Huff & Z.Br & U32}
      {==}

# Symbol s < count of a checked table, with a code (length l != 0, bits c), read where the stream holds c.
def br_sym(+d: Nat, +max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +ta: Tree.Tree<U32>, +count: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +s: U32, hl: R.LsbLast(last), +htab: {H.tab_b(count, U32.is_le(max, 16), tt, ts, max, ta, 0) == True{} : Bool}, +hs: MNat.lt(U32.to_nat(s), count), +hnz: {U32.is_ne(H.code_l(Tree.read(U32, ta, s)), 0) == True{} : Bool}, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +hstream: {B.tk(U32.to_nat(H.code_l(Tree.read(U32, ta, s))), B.dp(p, TB.tb(tb))) == B.tk(U32.to_nat(H.code_l(Tree.read(U32, ta, s))), B.ub(H.code_c(Tree.read(U32, ta, s)))) : List<&2, Bool>}, +hpl: MNat.le(Nat.add(p, U32.to_nat(H.code_l(Tree.read(U32, ta, s)))), total), +htc: MNat.le(total, TB.cap(d))) -> {Z.br.sym(H.hf(max, tt, ts), R.br(tb, total, p, last)) == (H.hf(max, tt, ts), R.br(tb, total, Nat.add(p, U32.to_nat(H.code_l(Tree.read(U32, ta, s)))), Some{False{}}), s) : Bits.Huff & Z.Br & U32}:
  +v = Tree.read(U32, ta, s)
  +l = H.code_l(v)
  +c = H.code_c(v)
  +w = R.wv(tb, p)
  +fact : {H.sym_b(U32.is_eq(l, 0), tt, ts, max, s, l, c) == True{} : Bool} = H.tab_at(count, U32.is_le(max, 16), tt, ts, max, ta, s, hs, htab)
  +ez : {U32.is_eq(l, 0) == False{} : Bool} = not_true(U32.is_eq(l, 0), hnz)
  +fact2 : {H.sym_b(False{}, tt, ts, max, s, l, c) == True{} : Bool} = (%ez : {H.sym_b(_, tt, ts, max, s, l, c) == True{} : Bool}; fact)
  +hm : MNat.le(U32.to_nat(max), 16n) = H.u32_le(max, 16, H.tab_ok(count, U32.is_le(max, 16), tt, ts, max, ta, 0, htab))
  +hpc : MNat.le(Nat.add(p, U32.to_nat(l)), TB.cap(d)) = MNat.le_trans(Nat.add(p, U32.to_nat(l)), total, TB.cap(d), hpl, htc)
  +hw : {B.tk(U32.to_nat(l), B.ub(w)) == B.tk(U32.to_nat(l), B.ub(c)) : List<&2, Bool>} = Equal.trans(List<&2, Bool>, B.tk(U32.to_nat(l), B.ub(w)), B.tk(U32.to_nat(l), B.dp(p, TB.tb(tb))), B.tk(U32.to_nat(l), B.ub(c)), R.win_bits(d, tb, p, l, hb, hd, code_l_le(v), hpc), hstream)
  sym_dec(d, max, tt, ts, tb, total, p, last, s, l, hl, H.sym_ok(tt, ts, max, s, l, c, w, fact2, hw, hm), hnz, hpl)
