# append and copy over any source tree: they read the source only by words, so a well-shaped tree with
# the same words stands in for it.
import Base
import ./bytes.bend as Bytes
import ./append-proof.bend as Packed
import ./lane-proof.bend as Lane
import ./canonical-model.bend as Model
import ./reverse-proof.bend as Reverse
import ./copy-model.bend as Copy
import ../lemmas/array.bend as Tree
import ../bits/array-proof.bend as Bound
import ../bits/field-proof.bend as Field
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/bool.bend as MBool

def norm(+d: Nat, +src: Tree.Tree<U32>) -> Tree.Tree<U32>:
  Packed.copy.words(Lemmas.pow2(d), src, Packed.fresh(d), 0, 0, Tree.read(U32, src, 0))

def norm_shape(+d: Nat, +src: Tree.Tree<U32>) -> Bound.shape(d, Packed.as_bits(norm(d, src))):
  Packed.copy.words_shape(Lemmas.pow2(d), d, src, Packed.fresh(d), 0, 0, Tree.read(U32, src, 0), Packed.fresh_shape(d))

def zero_index(+j: U32, +limit: Nat, +h: MNat.lt(U32.to_nat(j), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {Packed.advance(U32.to_nat(j), 0) == j : U32}:
  Equal.trans(U32, Packed.advance(U32.to_nat(j), 0), U32.add(0, j), j,
    Packed.advance_index(0, j, limit, (%Equal.sym(Nat, Nat.add(U32.to_nat(j), 0n), U32.to_nat(j), MNat.add_zero(U32.to_nat(j))) : MNat.lt(_, limit); h), hu),
    Packed.zero_add(j, limit, h, hu))

def norm_word(+d: Nat, +src: Tree.Tree<U32>, +j: U32, +hd: MNat.lt(d, 31n), +hj: MNat.lt(U32.to_nat(j), Lemmas.pow2(d))) -> {Tree.read(U32, norm(d, src), j) == Tree.read(U32, src, j) : U32}:
  +k = U32.to_nat(j)
  +p = Lemmas.pow2(d)
  +n = Nat.sub(p, 1n+k)
  +d32 = MNat.lt_trans(d, 31n, 32n, hd, {==})
  +hu = MNat.succ_le_of_lt(p, Lemmas.pow2(32n), Field.pow2_lt(d, 32n, d32))
  +ep : {Nat.add(k, 1n+n) == p : Nat} = Equal.trans(Nat, Nat.add(k, 1n+n), 1n+Nat.add(k, n), p, MNat.add_succ(k, n), MNat.add_sub_of_le(1n+k, p, MNat.succ_le_of_lt(k, p, hj)))
  +en : {Nat.add(n, 1n+Nat.add(k, 0n)) == p : Nat} = (
    %Equal.sym(Nat, Nat.add(k, 0n), k, MNat.add_zero(k)) : {Nat.add(n, 1n+_) == p : Nat}
    Equal.trans(Nat, Nat.add(n, 1n+k), Nat.add(1n+k, n), p, MNat.add_comm(n, 1n+k), MNat.add_sub_of_le(1n+k, p, MNat.succ_le_of_lt(k, p, hj))))
  +end : MNat.lt(Nat.add(n, 1n+Nat.add(k, 0n)), 1n+p) = (%Equal.sym(Nat, Nat.add(n, 1n+Nat.add(k, 0n)), p, en) : MNat.lt(_, 1n+p); MNat.lt_succ_self(p))
  +ea = zero_index(j, 1n+p, MNat.lt_trans(k, p, 1n+p, hj, MNat.lt_succ_self(p)), hu)
  %ea : {Tree.read(U32, norm(d, src), _) == Tree.read(U32, src, _) : U32}
  %ep : {Tree.read(U32, Packed.copy.words(_, src, Packed.fresh(d), 0, 0, Tree.read(U32, src, 0)), Packed.advance(k, 0)) == Tree.read(U32, src, Packed.advance(k, 0)) : U32}
  Packed.copy.words_bounded(k, n, d, src, Packed.fresh(d), 0, 0, 1n+p, Packed.fresh_shape(d), d32, MNat.le_refl(1n+p), hu, end)

def quarter_lt(+i: U32, +p: Nat, h: MNat.lt(U32.to_nat(i), Nat.mul(p, 4n))) -> MNat.lt(U32.to_nat(U32.shrn(i, 2n)), p):
  +q = U32.to_nat(U32.shrn(i, 2n))
  MNat.lt_of_mul_lt_mul_right(q, p, 4n, MNat.lt_of_le_of_lt(Nat.mul(q, 4n), U32.to_nat(i), Nat.mul(p, 4n),
    (%Packed.index_nat(i) : MNat.le(Nat.mul(q, 4n), _); MNat.le_add_right(Nat.mul(q, 4n), U32.to_nat(U32.and(i, 3)))), h))

def norm_peek(+d: Nat, +src: Tree.Tree<U32>, +i: U32, +hd: MNat.lt(d, 31n), hi: MNat.lt(U32.to_nat(i), Nat.mul(Lemmas.pow2(d), 4n))) -> {Packed.peek(norm(d, src), i) == Packed.peek(src, i) : U32}:
  Packed.peek_word_equal(norm(d, src), src, i, i, norm_word(d, src, U32.shrn(i, 2n), hd, quarter_lt(i, Lemmas.pow2(d), hi)), {==})

# The next index of a walk that has 1 + n steps left below cap.
def step_nat(+s: U32, +n: Nat, +cap: Nat, +hu: MNat.lt(cap, Lemmas.pow2(32n)), +h: MNat.le(Nat.add(U32.to_nat(s), 1n+n), cap)) -> {U32.to_nat(U32.add(s, 1)) == 1n+U32.to_nat(s) : Nat}:
  +sn = U32.to_nat(s)
  +h1 : MNat.le(1n+Nat.add(sn, n), cap) = (%MNat.add_succ(sn, n) : MNat.le(_, cap); h)
  Packed.add_one_nat(s, MNat.lt_of_le_of_lt(1n+sn, cap, Lemmas.pow2(32n), MNat.le_trans(1n+sn, 1n+Nat.add(sn, n), cap, MNat.le_add_right(sn, n), h1), hu))

def step_fits(+s: U32, +n: Nat, +cap: Nat, +hu: MNat.lt(cap, Lemmas.pow2(32n)), +h: MNat.le(Nat.add(U32.to_nat(s), 1n+n), cap)) -> MNat.le(Nat.add(U32.to_nat(U32.add(s, 1)), n), cap):
  %Equal.sym(Nat, U32.to_nat(U32.add(s, 1)), 1n+U32.to_nat(s), step_nat(s, n, cap, hu, h)) : MNat.le(Nat.add(_, n), cap)
  %MNat.add_succ(U32.to_nat(s), n) : MNat.le(_, cap)
  h

def head_lt(+s: U32, +n: Nat, +cap: Nat, h: MNat.le(Nat.add(U32.to_nat(s), 1n+n), cap)) -> MNat.lt(U32.to_nat(s), cap):
  +sn = U32.to_nat(s)
  +h1 : MNat.le(1n+Nat.add(sn, n), cap) = (%MNat.add_succ(sn, n) : MNat.le(_, cap); h)
  MNat.lt_of_lt_of_le(sn, 1n+Nat.add(sn, n), cap, MNat.lt_succ_of_le(sn, Nat.add(sn, n), MNat.le_add_right(sn, n)), h1)

def go_same(n: Nat, +d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +at: U32, +hd: MNat.lt(d, 31n), +top: Nat, +ht: MNat.le(top, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.lt(top, Lemmas.pow2(32n)), +h: MNat.le(Nat.add(U32.to_nat(s), n), top)) -> {Packed.copy.go(n, norm(d, src), dst, s, at, Packed.peek(norm(d, src), s)) == Packed.copy.go(n, src, dst, s, at, Packed.peek(src, s)) : Tree.Tree<U32>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +cap = Nat.mul(Lemmas.pow2(d), 4n)
      %Equal.sym(U32, Packed.peek(norm(d, src), s), Packed.peek(src, s), norm_peek(d, src, s, hd, MNat.lt_of_lt_of_le(U32.to_nat(s), top, cap, head_lt(s, p, top, h), ht))) : {Packed.copy.go(1n+p, norm(d, src), dst, s, at, _) == Packed.copy.go(1n+p, src, dst, s, at, Packed.peek(src, s)) : Tree.Tree<U32>}
      go_same(p, d, src, Packed.poke(dst, at, Packed.peek(src, s)), U32.add(s, 1), U32.add(at, 1), hd, top, ht, hu, step_fits(s, p, top, hu, h))

def words_same(n: Nat, +d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +k: U32, +at: U32, +hd: MNat.lt(d, 31n), +hu: MNat.lt(Lemmas.pow2(d), Lemmas.pow2(32n)), +h: MNat.le(Nat.add(U32.to_nat(k), n), Lemmas.pow2(d))) -> {Packed.copy.words(n, norm(d, src), dst, k, at, Tree.read(U32, norm(d, src), k)) == Packed.copy.words(n, src, dst, k, at, Tree.read(U32, src, k)) : Tree.Tree<U32>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(U32, Tree.read(U32, norm(d, src), k), Tree.read(U32, src, k), norm_word(d, src, k, hd, head_lt(k, p, Lemmas.pow2(d), h))) : {Packed.copy.words(1n+p, norm(d, src), dst, k, at, _) == Packed.copy.words(1n+p, src, dst, k, at, Tree.read(U32, src, k)) : Tree.Tree<U32>}
      words_same(p, d, src, Packed.set(dst, at, Tree.read(U32, src, k)), U32.add(k, 1), U32.add(at, 1), hd, hu, step_fits(k, p, Lemmas.pow2(d), hu, h))

def shift_same(n: Nat, +d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +lo: Nat, +hi: Nat, +prev: U32, +k: U32, +at: U32, +hd: MNat.lt(d, 31n), +hu: MNat.lt(Lemmas.pow2(d), Lemmas.pow2(32n)), +h: MNat.le(Nat.add(U32.to_nat(k), n), Lemmas.pow2(d))) -> {Packed.copy.shift(n, norm(d, src), dst, lo, hi, prev, k, at, Tree.read(U32, norm(d, src), k)) == Packed.copy.shift(n, src, dst, lo, hi, prev, k, at, Tree.read(U32, src, k)) : Tree.Tree<U32>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      +w = Tree.read(U32, src, k)
      %Equal.sym(U32, Tree.read(U32, norm(d, src), k), w, norm_word(d, src, k, hd, head_lt(k, p, Lemmas.pow2(d), h))) : {Packed.copy.shift(1n+p, norm(d, src), dst, lo, hi, prev, k, at, _) == Packed.copy.shift(1n+p, src, dst, lo, hi, prev, k, at, w) : Tree.Tree<U32>}
      shift_same(p, d, src, Packed.set(dst, at, U32.or(U32.shrn(prev, lo), U32.shln(w, hi))), lo, hi, w, U32.add(k, 1), U32.add(at, 1), hd, hu, step_fits(k, p, Lemmas.pow2(d), hu, h))

def pow_small(+d: Nat, +hd: MNat.lt(d, 31n)) -> MNat.lt(Lemmas.pow2(d), Lemmas.pow2(32n)):
  Field.pow2_lt(d, 32n, MNat.lt_trans(d, 31n, 32n, hd, {==}))

def quarter_le(+i: U32) -> MNat.le(Nat.mul(U32.to_nat(U32.shrn(i, 2n)), 4n), U32.to_nat(i)):
  Packed.copied_words_cover(i)

# The words of s and of m, rounded down, end at or before p words.
def words_end(+s: U32, +m: U32, +p: Nat, +h: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(p, 4n))) -> MNat.le(Nat.add(U32.to_nat(U32.shrn(s, 2n)), U32.to_nat(U32.shrn(m, 2n))), p):
  +a = U32.to_nat(U32.shrn(s, 2n))
  +b = U32.to_nat(U32.shrn(m, 2n))
  +sm = Nat.add(U32.to_nat(s), U32.to_nat(m))
  +e : MNat.le(Nat.mul(Nat.add(a, b), 4n), sm) = (
    %Equal.sym(Nat, Nat.mul(Nat.add(a, b), 4n), Nat.add(Nat.mul(a, 4n), Nat.mul(b, 4n)), MNat.add_mul(a, b, 4n)) : MNat.le(_, sm)
    MNat.add_le_add(Nat.mul(a, 4n), Nat.mul(b, 4n), U32.to_nat(s), U32.to_nat(m), quarter_le(s), quarter_le(m)))
  MNat.le_of_lt_succ(Nat.add(a, b), p, MNat.lt_of_mul_lt_mul_right(Nat.add(a, b), 1n+p, 4n,
    MNat.lt_of_le_of_lt(Nat.mul(Nat.add(a, b), 4n), Nat.mul(p, 4n), Nat.mul(1n+p, 4n), MNat.le_trans(Nat.mul(Nat.add(a, b), 4n), sm, Nat.mul(p, 4n), e, h),
      MNat.lt_of_lt_of_le(Nat.mul(p, 4n), 1n+Nat.mul(p, 4n), Nat.mul(1n+p, 4n), MNat.lt_succ_self(Nat.mul(p, 4n)), Packed.le_add_left(1n+Nat.mul(p, 4n), 3n)))))

# When s is inside a word there is one more word to read.
def words_end_odd(+s: U32, +m: U32, +p: Nat, +h: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(p, 4n)), +odd: MNat.lt(0n, U32.to_nat(U32.and(s, 3)))) -> MNat.le(Nat.add(U32.to_nat(U32.shrn(s, 2n)), 1n+U32.to_nat(U32.shrn(m, 2n))), p):
  +a = U32.to_nat(U32.shrn(s, 2n))
  +b = U32.to_nat(U32.shrn(m, 2n))
  +r = U32.to_nat(U32.and(s, 3))
  +sm = Nat.add(U32.to_nat(s), U32.to_nat(m))
  +hs : MNat.lt(Nat.mul(a, 4n), U32.to_nat(s)) = (
    %Packed.index_nat(s) : MNat.lt(Nat.mul(a, 4n), _)
    %MNat.add_zero(Nat.mul(a, 4n)) : MNat.lt(_, Nat.add(Nat.mul(a, 4n), r))
    MNat.add_lt_add_left(0n, r, Nat.mul(a, 4n), odd))
  +e : MNat.lt(Nat.mul(Nat.add(a, b), 4n), sm) = (
    %Equal.sym(Nat, Nat.mul(Nat.add(a, b), 4n), Nat.add(Nat.mul(a, 4n), Nat.mul(b, 4n)), MNat.add_mul(a, b, 4n)) : MNat.lt(_, sm)
    MNat.lt_of_lt_of_le(Nat.add(Nat.mul(a, 4n), Nat.mul(b, 4n)), Nat.add(U32.to_nat(s), Nat.mul(b, 4n)), sm,
      MNat.add_lt_add_right(Nat.mul(a, 4n), U32.to_nat(s), Nat.mul(b, 4n), hs), MNat.add_le_add_left(Nat.mul(b, 4n), U32.to_nat(m), U32.to_nat(s), quarter_le(m))))
  %Equal.sym(Nat, Nat.add(a, 1n+b), 1n+Nat.add(a, b), MNat.add_succ(a, b)) : MNat.le(_, p)
  MNat.succ_le_of_lt(Nat.add(a, b), p, MNat.lt_of_mul_lt_mul_right(Nat.add(a, b), p, 4n, MNat.lt_of_lt_of_le(Nat.mul(Nat.add(a, b), 4n), sm, Nat.mul(p, 4n), e, h)))

def rest_same(+d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +m: U32, +k: U32, +s: U32, +at: U32, +hd: MNat.lt(d, 31n), +hkm: MNat.le(U32.to_nat(k), U32.to_nat(m)), +h: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(Lemmas.pow2(d), 4n)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), Lemmas.pow2(32n))) -> {Packed.copy.bytes(U32.sub(m, k), norm(d, src), dst, U32.add(s, k), at) == Packed.copy.bytes(U32.sub(m, k), src, dst, U32.add(s, k), at) : Tree.Tree<U32>}:
  +e = Copy.rest_end(m, k, s, Lemmas.pow2(32n), MNat.le_refl(Lemmas.pow2(32n)), hkm, us)
  go_same(U32.to_nat(U32.sub(m, k)), d, src, dst, U32.add(s, k), at, hd, Nat.add(U32.to_nat(s), U32.to_nat(m)), h, us, Copy.rest_fits(m, k, s, Nat.add(U32.to_nat(s), U32.to_nat(m)), e, MNat.le_refl(Nat.add(U32.to_nat(s), U32.to_nat(m)))))

def pick_same(aligned: Bool, +m: U32, +d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +at: U32, +hd: MNat.lt(d, 31n), +ea: {U32.is_eq(U32.and(s, 3), 0) == aligned : Bool}, +h: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(Lemmas.pow2(d), 4n)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), Lemmas.pow2(32n))) -> {Packed.copy.pick(aligned, m, norm(d, src), dst, s, at) == Packed.copy.pick(aligned, m, src, dst, s, at) : Tree.Tree<U32>}:
  match aligned:
    case True{}:
      +p = Lemmas.pow2(d)
      +w = U32.shrn(m, 2n)
      +k = U32.mul(w, 4)
      +mn = U32.to_nat(m)
      +k0 = U32.shrn(s, 2n)
      +k1 = U32.shrn(at, 2n)
      +hm = MNat.lt_of_le_of_lt(mn, Nat.add(U32.to_nat(s), mn), Lemmas.pow2(32n), MNat.le_add_left(mn, U32.to_nat(s)), us)
      +ek = Packed.copied_block_nat(m, Lemmas.pow2(32n), hm, MNat.le_refl(Lemmas.pow2(32n)))
      +hkm : MNat.le(U32.to_nat(k), mn) = (%Equal.sym(Nat, U32.to_nat(k), Nat.mul(U32.to_nat(w), 4n), ek) : MNat.le(_, mn); Packed.copied_words_cover(m))
      +t = Packed.copy.words(U32.to_nat(w), src, dst, k0, k1, Tree.read(U32, src, k0))
      +tn = Packed.copy.words(U32.to_nat(w), norm(d, src), dst, k0, k1, Tree.read(U32, norm(d, src), k0))
      %Equal.sym(Tree.Tree<U32>, tn, t, words_same(U32.to_nat(w), d, src, dst, k0, k1, hd, pow_small(d, hd), words_end(s, m, p, h))) :
        {Packed.copy.bytes(U32.sub(m, k), norm(d, src), _, U32.add(s, k), U32.add(at, k)) == Packed.copy.bytes(U32.sub(m, k), src, t, U32.add(s, k), U32.add(at, k)) : Tree.Tree<U32>}
      rest_same(d, src, t, m, k, s, U32.add(at, k), hd, hkm, h, us)
    case False{}:
      +p = Lemmas.pow2(d)
      +w = U32.shrn(m, 2n)
      +k = U32.mul(w, 4)
      +mn = U32.to_nat(m)
      +wn = U32.to_nat(w)
      +k0 = U32.shrn(s, 2n)
      +k1 = U32.shrn(at, 2n)
      +lo = U32.mul(U32.and(s, 3), 8)
      +r = U32.to_nat(U32.and(s, 3))
      +odd : MNat.lt(0n, r) = MNat.pos_of_ne_zero(r, Equal.trans(Bool, Nat.is_eq(r, 0n), U32.is_eq(U32.and(s, 3), 0), False{}, Equal.sym(Bool, U32.is_eq(U32.and(s, 3), 0), Nat.is_eq(r, 0n), Lemmas.u32_is_eq_nat(U32.and(s, 3), 0)), ea))
      +hw = words_end_odd(s, m, p, h, odd)
      +hm = MNat.lt_of_le_of_lt(mn, Nat.add(U32.to_nat(s), mn), Lemmas.pow2(32n), MNat.le_add_left(mn, U32.to_nat(s)), us)
      +ek = Packed.copied_block_nat(m, Lemmas.pow2(32n), hm, MNat.le_refl(Lemmas.pow2(32n)))
      +hkm : MNat.le(U32.to_nat(k), mn) = (%Equal.sym(Nat, U32.to_nat(k), Nat.mul(wn, 4n), ek) : MNat.le(_, mn); Packed.copied_words_cover(m))
      +t = Packed.copy.shift.at(w, lo, k0, k1, src, dst)
      +et : {Packed.copy.shift.at(w, lo, k0, k1, norm(d, src), dst) == t : Tree.Tree<U32>} = (
        %Equal.sym(U32, Tree.read(U32, norm(d, src), k0), Tree.read(U32, src, k0), norm_word(d, src, k0, hd, head_lt(k0, wn, p, hw))) :
          {Packed.copy.shift(wn, norm(d, src), dst, U32.to_nat(lo), U32.to_nat(U32.sub(32, lo)), _, U32.add(k0, 1), k1, Tree.read(U32, norm(d, src), U32.add(k0, 1))) == t : Tree.Tree<U32>}
        shift_same(wn, d, src, dst, U32.to_nat(lo), U32.to_nat(U32.sub(32, lo)), Tree.read(U32, src, k0), U32.add(k0, 1), k1, hd, pow_small(d, hd), step_fits(k0, wn, p, pow_small(d, hd), hw)))
      %Equal.sym(Tree.Tree<U32>, Packed.copy.shift.at(w, lo, k0, k1, norm(d, src), dst), t, et) :
        {Packed.copy.bytes(U32.sub(m, k), norm(d, src), _, U32.add(s, k), U32.add(at, k)) == Packed.copy.bytes(U32.sub(m, k), src, t, U32.add(s, k), U32.add(at, k)) : Tree.Tree<U32>}
      rest_same(d, src, t, m, k, s, U32.add(at, k), hd, hkm, h, us)

def lead_same(short: Bool, +m: U32, +d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +at: U32, +hd: MNat.lt(d, 31n), +ea: {U32.is_lt(m, 8) == short : Bool}, +h: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(Lemmas.pow2(d), 4n)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), Lemmas.pow2(32n))) -> {Packed.copy.lead(short, m, norm(d, src), dst, s, at) == Packed.copy.lead(short, m, src, dst, s, at) : Tree.Tree<U32>}:
  match short:
    case True{}:
      go_same(U32.to_nat(m), d, src, dst, s, at, hd, Nat.add(U32.to_nat(s), U32.to_nat(m)), h, us, MNat.le_refl(Nat.add(U32.to_nat(s), U32.to_nat(m))))
    case False{}:
      +cap = Nat.mul(Lemmas.pow2(d), 4n)
      +k = U32.sub(4, U32.and(at, 3))
      +sn = U32.to_nat(s)
      +mn = U32.to_nat(m)
      +kn = U32.to_nat(k)
      +hkm = Copy.lead_le(m, at, ea)
      +e = Copy.rest_end(m, k, s, Lemmas.pow2(32n), MNat.le_refl(Lemmas.pow2(32n)), hkm, us)
      +t = Packed.copy.bytes(k, src, dst, s, at)
      %Equal.sym(Tree.Tree<U32>, Packed.copy.bytes(k, norm(d, src), dst, s, at), t, go_same(kn, d, src, dst, s, at, hd, Nat.add(sn, mn), h, us, MNat.add_le_add_left(kn, mn, sn, hkm))) :
        {Packed.copy.pick(U32.is_eq(U32.and(U32.add(s, k), 3), 0), U32.sub(m, k), norm(d, src), _, U32.add(s, k), U32.add(at, k)) == Packed.copy.pick(U32.is_eq(U32.and(U32.add(s, k), 3), 0), U32.sub(m, k), src, t, U32.add(s, k), U32.add(at, k)) : Tree.Tree<U32>}
      pick_same(U32.is_eq(U32.and(U32.add(s, k), 3), 0), U32.sub(m, k), d, src, t, U32.add(s, k), U32.add(at, k), hd, {==}, Copy.rest_fits(m, k, s, cap, e, h), Copy.rest_small(m, k, s, Lemmas.pow2(32n), e, us))

def dst_same(aligned: Bool, +m: U32, +d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +at: U32, +hd: MNat.lt(d, 31n), +h: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(Lemmas.pow2(d), 4n)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), Lemmas.pow2(32n))) -> {Packed.copy.dst(aligned, m, norm(d, src), dst, s, at) == Packed.copy.dst(aligned, m, src, dst, s, at) : Tree.Tree<U32>}:
  match aligned:
    case True{}:
      pick_same(U32.is_eq(U32.and(s, 3), 0), m, d, src, dst, s, at, hd, {==}, h, us)
    case False{}:
      lead_same(U32.is_lt(m, 8), m, d, src, dst, s, at, hd, {==}, h, us)

def copy_same(+m: U32, +d: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +s: U32, +at: U32, +hd: MNat.lt(d, 31n), +h: MNat.le(Nat.add(U32.to_nat(s), U32.to_nat(m)), Nat.mul(Lemmas.pow2(d), 4n)), +lim: Nat, +hl: MNat.le(lim, Lemmas.pow2(32n)), +us: MNat.lt(Nat.add(U32.to_nat(s), U32.to_nat(m)), lim)) -> {Packed.copy(m, norm(d, src), dst, s, at) == Packed.copy(m, src, dst, s, at) : Tree.Tree<U32>}:
  dst_same(U32.is_eq(U32.and(at, 3), 0), m, d, src, dst, s, at, hd, h, MNat.lt_of_lt_of_le(Nat.add(U32.to_nat(s), U32.to_nat(m)), lim, Lemmas.pow2(32n), us, hl))

def drop_pos(k: Nat, s: String, h: MNat.lt(k, String.length(s))) -> MNat.lt(0n, String.length(Lane.drop_s(k, s))):
  match k s:
    case 0n _:
      h
    case 1n+p SNil{}:
      h
    case 1n+p SCon{c, t}:
      drop_pos(p, t, h)

def take_cons(+l: String, +n: Nat, +c: U32, +tail: String, h: MNat.lt(0n, String.length(l)), hc: {Model.byte_at(l, 0n) == c : U32}, ih: {Model.take_s(n, Lane.tail_str(l)) == tail : String}) -> {Model.take_s(1n+n, l) == SCon{Chr{c}, tail} : String}:
  match l:
    case SNil{}:
      Empty.absurd({SNil{} == SCon{Chr{c}, tail} : String}, MBool.false_ne_true()(h))
    case SCon{Chr{+x}, +r}:
      %hc : {SCon{Chr{x}, Model.take_s(n, r)} == SCon{Chr{_}, tail} : String}
      Equal.cong(String, String, z => SCon{Chr{x}, z}, Model.take_s(n, r), tail, ih)

# The octets that a walk reads are the lanes of a well-shaped tree.
def take_reads(+s: String, +d: Nat, +t: Tree.Tree<U32>, +i: U32, +k: Nat, +ek: {U32.to_nat(i) == k : Nat}, +elen: {String.length(Model.bytes_of(t)) == Nat.mul(Lemmas.pow2(d), 4n) : Nat}, hs: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 31n), +hb: MNat.le(Nat.add(String.length(s), k), Nat.mul(Lemmas.pow2(d), 4n)), +lim: Nat, +hlim: MNat.le(lim, Lemmas.pow2(32n)), +hw: MNat.lt(Nat.add(String.length(s), k), lim), r: Packed.Reads(s, t, i)) -> {Model.take_s(String.length(s), Lane.drop_s(k, Model.bytes_of(t))) == s : String}:
  match s:
    case SNil{}:
      {==}
    case SCon{Chr{+c}, +tail}:
      (ha, hr) = hs
      (head, rest) = r
      +cap = Nat.mul(Lemmas.pow2(d), 4n)
      +n = String.length(tail)
      +bb = Model.bytes_of(t)
      +hk : MNat.lt(k, cap) = MNat.lt_of_lt_of_le(k, 1n+Nat.add(n, k), cap, MNat.lt_succ_of_le(k, Nat.add(n, k), Packed.le_add_left(k, n)), hb)
      +hi : MNat.lt(U32.to_nat(i), cap) = (%Equal.sym(Nat, U32.to_nat(i), k, ek) : MNat.lt(_, cap); hk)
      +hs0 : MNat.lt(1n+U32.to_nat(i), lim) = (%Equal.sym(Nat, U32.to_nat(i), k, ek) : MNat.lt(1n+_, lim); MNat.lt_of_le_of_lt(1n+k, 1n+Nat.add(n, k), lim, Packed.le_add_left(k, n), hw))
      +hs1 = MNat.lt_of_lt_of_le(1n+U32.to_nat(i), lim, Lemmas.pow2(32n), hs0, hlim)
      +ek1 : {U32.to_nat(U32.add(i, 1)) == 1n+k : Nat} = Equal.trans(Nat, U32.to_nat(U32.add(i, 1)), 1n+U32.to_nat(i), 1n+k, Packed.add_one_nat(i, hs1), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(i), k, ek))
      +pb = Model.peek_bytes(d, t, i, Nat.is_lt(U32.to_nat(i), Model.half_bytes(d)), {==}, Model.triple(d, t, ha), hd, hi)
      +hh : {Model.byte_at(bb, U32.to_nat(i)) == c : U32} = Equal.trans(U32, Model.byte_at(bb, U32.to_nat(i)), Packed.peek(t, i), c, Equal.sym(U32, Packed.peek(t, i), Model.byte_at(bb, U32.to_nat(i)), pb), head)
      +hh2 : {Model.byte_at(bb, k) == c : U32} = (%ek : {Model.byte_at(bb, _) == c : U32}; hh)
      +ih0 = take_reads(tail, d, t, U32.add(i, 1), 1n+k, ek1, elen, Bound.shape_copy(d, Packed.as_bits(t), hr), hd, (%Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), MNat.add_succ(n, k)) : MNat.le(_, cap); hb), lim, hlim, (%Equal.sym(Nat, Nat.add(n, 1n+k), 1n+Nat.add(n, k), MNat.add_succ(n, k)) : MNat.lt(_, lim); hw), rest)
      +ih : {Model.take_s(n, Lane.tail_str(Lane.drop_s(k, bb))) == tail : String} = (%Model.drop_succ(k, bb) : {Model.take_s(n, _) == tail : String}; ih0)
      take_cons(Lane.drop_s(k, bb), n, c, tail,
        drop_pos(k, bb, (%Equal.sym(Nat, String.length(bb), cap, elen) : MNat.lt(k, _); hk)),
        Equal.trans(U32, Model.byte_at(Lane.drop_s(k, bb), 0n), Model.byte_at(bb, k), c, Equal.sym(U32, Model.byte_at(bb, k), Model.byte_at(Lane.drop_s(k, bb), 0n), Model.byte_at_drop(k, bb)), hh2), ih)

def reads_same(s: String, +d: Nat, +src: Tree.Tree<U32>, +i: U32, +hd: MNat.lt(d, 31n), +top: Nat, +ht: MNat.le(top, Nat.mul(Lemmas.pow2(d), 4n)), +hu: MNat.lt(top, Lemmas.pow2(32n)), +hb: MNat.le(Nat.add(U32.to_nat(i), String.length(s)), top), r: Packed.Reads(s, src, i)) -> Packed.Reads(s, norm(d, src), i):
  match s:
    case SNil{}:
      Unit{}
    case SCon{Chr{+c}, +tail}:
      (head, rest) = r
      +cap = Nat.mul(Lemmas.pow2(d), 4n)
      +n = String.length(tail)
      (Equal.trans(U32, Packed.peek(norm(d, src), i), Packed.peek(src, i), c, norm_peek(d, src, i, hd, MNat.lt_of_lt_of_le(U32.to_nat(i), top, cap, head_lt(i, n, top, hb), ht)), head),
        reads_same(tail, d, src, U32.add(i, 1), hd, top, ht, hu, step_fits(i, n, top, hu, hb), rest))

def reads_all(+s: String, +d: Nat, +t: Tree.Tree<U32>, +m: Nat, +em: {m == String.length(s) : Nat}, +elen: {String.length(Model.bytes_of(t)) == Nat.mul(Lemmas.pow2(d), 4n) : Nat}, sh: Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 31n), +hb: MNat.le(m, Nat.mul(Lemmas.pow2(d), 4n)), +lim: Nat, +hlim: MNat.le(lim, Lemmas.pow2(32n)), +hw: MNat.lt(m, lim), r: Packed.Reads(s, t, 0)) -> {Model.take_s(m, Model.bytes_of(t)) == s : String}:
  +n = String.length(s)
  %Equal.sym(Nat, m, n, em) : {Model.take_s(_, Model.bytes_of(t)) == s : String}
  take_reads(s, d, t, 0, 0n, {==}, elen, Bound.shape_copy(d, Packed.as_bits(t), sh), hd,
    (%Equal.sym(Nat, Nat.add(n, 0n), n, MNat.add_zero(n)) : MNat.le(_, Nat.mul(Lemmas.pow2(d), 4n)); %em : MNat.le(_, Nat.mul(Lemmas.pow2(d), 4n)); hb), lim, hlim,
    (%Equal.sym(Nat, Nat.add(n, 0n), n, MNat.add_zero(n)) : MNat.lt(_, lim); %em : MNat.lt(_, lim); hw), r)

def dup.of(+d: Nat, +t: Tree.Tree<U32>, h: Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t))) -> (Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t))) & (Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t))):
  (a, b) = h
  (Bound.shape_copy(d, Packed.as_bits(t), a), Bound.shape_copy(d, Packed.as_bits(t), b))

def dup(+d: Nat, +t: Tree.Tree<U32>, h: Bound.shape(d, Packed.as_bits(t))) -> (Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t))) & (Bound.shape(d, Packed.as_bits(t)) & Bound.shape(d, Packed.as_bits(t))):
  dup.of(d, t, Bound.shape_copy(d, Packed.as_bits(t), h))

# A tree whose lanes start with s reads as s.
def reads_front(+s: String, +rest: String, +d: Nat, +t: Tree.Tree<U32>, e: {Model.bytes_of(t) == s ++ rest : String}, sh: Bound.shape(d, Packed.as_bits(t)), +hd: MNat.lt(d, 31n), +hb: MNat.le(String.length(s), Nat.mul(Lemmas.pow2(d), 4n)), +lim: Nat, +hlim: MNat.le(lim, Lemmas.pow2(32n)), +hw: MNat.lt(String.length(s), lim)) -> Packed.Reads(s, t, 0):
  +n = String.length(s)
  %Model.take_append_len(s, rest) : Packed.Reads(_, t, 0)
  %e : Packed.Reads(Model.take_s(n, _), t, 0)
  Reverse.reads_from(n, Model.bytes_of(t), d, t, 0, 0n, {==}, {==}, Bound.shape_copy(d, Packed.as_bits(t), sh), hd, 1n+n, MNat.succ_le_succ(n, Nat.mul(Lemmas.pow2(d), 4n), hb), MNat.le_trans(1n+n, lim, Lemmas.pow2(32n), MNat.succ_le_of_lt(n, lim, hw), hlim),
    (%Equal.sym(Nat, Nat.add(n, 0n), n, MNat.add_zero(n)) : MNat.lt(_, 1n+n); MNat.lt_succ_self(n)))

def append.at(+a: String, +b: String, +la: U32, +lb: U32, +g: Tree.Tree<U32>, +right: Tree.Tree<U32>, +d: Nat, hs: (Bound.shape(d, Packed.as_bits(g)) & Bound.shape(d, Packed.as_bits(g))) & (Bound.shape(d, Packed.as_bits(g)) & Bound.shape(d, Packed.as_bits(g))), +hd: MNat.lt(d, 31n), +ea: {U32.to_nat(la) == String.length(a) : Nat}, +eb: {U32.to_nat(lb) == String.length(b) : Nat}, +hc: MNat.le(Nat.add(U32.to_nat(la), U32.to_nat(lb)), Nat.mul(Lemmas.pow2(d), 4n)), +lim: Nat, +hlim: MNat.le(lim, Lemmas.pow2(32n)), +hw: MNat.lt(Nat.add(U32.to_nat(la), U32.to_nat(lb)), lim), ra: Packed.Reads(a, g, 0), rb: Packed.Reads(b, right, 0)) -> Packed.Reads(a ++ b, Packed.copy(lb, right, g, 0, la), 0):
  (h1, h2) = hs
  (s1, s2) = h1
  (s3, s4) = h2
  +cap = Nat.mul(Lemmas.pow2(d), 4n)
  +an = U32.to_nat(la)
  +bn = U32.to_nat(lb)
  +nr = norm(d, right)
  +gg = Model.bytes_of(g)
  +hbc = MNat.le_trans(bn, Nat.add(an, bn), cap, MNat.le_add_left(bn, an), hc)
  +hbw = MNat.lt_of_le_of_lt(bn, Nat.add(an, bn), lim, MNat.le_add_left(bn, an), hw)
  +hac = MNat.le_trans(an, Nat.add(an, bn), cap, MNat.le_add_right(an, bn), hc)
  +haw = MNat.lt_of_le_of_lt(an, Nat.add(an, bn), lim, MNat.le_add_right(an, bn), hw)
  +ta = reads_all(a, d, g, an, ea, Model.len_bytes(d, g, s2), s1, hd, hac, lim, hlim, haw, ra)
  +tb = reads_all(b, d, nr, bn, eb, Model.len_bytes(d, nr, norm_shape(d, right)), norm_shape(d, right), hd, hbc, lim, hlim, hbw,
    reads_same(b, d, right, 0, hd, bn, hbc, MNat.lt_of_lt_of_le(bn, lim, Lemmas.pow2(32n), hbw, hlim), (%eb : MNat.le(_, bn); MNat.le_refl(bn)), rb))
  +out = Packed.copy(lb, nr, g, 0, la)
  +rest = Lane.drop_s(Nat.add(an, String.length(b)), gg)
  +e0 = Copy.copy_model(lb, d, d, nr, g, 0, la, norm_shape(d, right), s3, hd, hd, hbc, hc, lim, hlim, hbw, hw)
  +e1 : {Model.bytes_of(out) == Copy.over(gg, an, b) : String} = (%tb : {Model.bytes_of(out) == Copy.over(gg, an, _) : String}; e0)
  +e2 : {Model.bytes_of(out) == a ++ (b ++ rest) : String} = (%ta : {Model.bytes_of(out) == _ ++ (b ++ rest) : String}; e1)
  +e3 : {Model.bytes_of(out) == (a ++ b) ++ rest : String} = (%Equal.sym(String, (a ++ b) ++ rest, a ++ (b ++ rest), Packed.append_assoc(a, b, rest)) : {Model.bytes_of(out) == _ : String}; e2)
  +el : {Nat.add(an, bn) == String.length(a ++ b) : Nat} = (
    %Equal.sym(Nat, an, String.length(a), ea) : {Nat.add(_, bn) == String.length(a ++ b) : Nat}
    %Equal.sym(Nat, bn, String.length(b), eb) : {Nat.add(String.length(a), _) == String.length(a ++ b) : Nat}
    Equal.sym(Nat, String.length(a ++ b), Nat.add(String.length(a), String.length(b)), Packed.length_append(a, b)))
  %copy_same(lb, d, right, g, 0, la, hd, hbc, lim, hlim, hbw) : Packed.Reads(a ++ b, _, 0)
  reads_front(a ++ b, rest, d, out, e3, Packed.copy_shape(d, lb, nr, g, 0, la, s4), hd, (%el : MNat.le(_, cap); hc), lim, hlim, (%el : MNat.lt(_, lim); hw))

# append reads as the two texts joined, for any right tree.
def append.reads(+a: String, +b: String, +la: U32, +lb: U32, +left: Tree.Tree<U32>, +right: Tree.Tree<U32>, +limit: Nat, shape: Bound.shape(Bytes.depth(Bytes.words(la)), Packed.as_bits(left)), +hd: MNat.le(Bytes.depth(Bytes.words(la)), 30n), +ea: {U32.to_nat(la) == String.length(a) : Nat}, +eb: {U32.to_nat(lb) == String.length(b) : Nat}, +hn: MNat.lt(Nat.add(Nat.add(U32.to_nat(la), U32.to_nat(lb)), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n)), ra: Packed.Reads(a, left, 0), rb: Packed.Reads(b, right, 0)) -> Packed.Reads(a ++ b, Packed.append(la, left, lb, right), 0):
  +n = U32.add(la, lb)
  +sum = Nat.add(U32.to_nat(la), U32.to_nat(lb))
  +hsl = MNat.lt_of_le_of_lt(sum, Nat.add(sum, 3n), limit, MNat.le_add_right(sum, 3n), hn)
  +small = MNat.lt_of_lt_of_le(sum, limit, Lemmas.pow2(32n), MNat.lt_of_le_of_lt(sum, Nat.add(sum, 3n), limit, MNat.le_add_right(sum, 3n), hn), hu)
  +en = Lemmas.u32_add_nat(la, lb, small)
  +hnn : MNat.lt(Nat.add(U32.to_nat(n), 3n), limit) = (
    %Equal.sym(Nat, U32.to_nat(n), sum, en) : MNat.lt(Nat.add(_, 3n), limit)
    hn)
  +hln : MNat.le(U32.to_nat(la), U32.to_nat(n)) = (
    %Equal.sym(Nat, U32.to_nat(n), sum, en) : MNat.le(U32.to_nat(la), _)
    MNat.le_add_right(U32.to_nat(la), U32.to_nat(lb)))
  +fit = Bytes.room(la, n)
  +dn = Bytes.depth(Bytes.words(la))
  +depth = Packed.grow_depth(fit, dn, n)
  +hcap = Pair.fst(MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(depth), 4n)), MNat.le(depth, 30n), Packed.grow.capacity(fit, la, n, limit, hnn, hu, hd, {==}))
  +h30 = Pair.snd(MNat.le(U32.to_nat(n), Nat.mul(Lemmas.pow2(depth), 4n)), MNat.le(depth, 30n), Packed.grow.capacity(fit, la, n, limit, hnn, hu, hd, {==}))
  +hc : MNat.le(sum, Nat.mul(Lemmas.pow2(depth), 4n)) = (%en : MNat.le(_, Nat.mul(Lemmas.pow2(depth), 4n)); hcap)
  append.at(a, b, la, lb, Packed.grow(la, left, n), right, depth, dup(depth, Packed.grow(la, left, n), Packed.grow.if_shape(fit, dn, la, left, n, shape)), MNat.lt_succ_of_le(depth, 30n, h30), ea, eb, hc, limit, hu, hsl,
    Packed.grow.reads(fit, a, la, left, n, limit, hnn, hu, hln, ea, ra), rb)

def take_pos(k: Nat, s: String, j: Nat, h: MNat.lt(j, k), hs: MNat.lt(j, String.length(s))) -> MNat.lt(j, String.length(Model.take_s(k, s))):
  match k s j:
    case 0n _ _:
      h
    case 1n+p SNil{} _:
      hs
    case 1n+p SCon{c, t} 0n:
      {==}
    case 1n+p SCon{c, t} 1n+q:
      take_pos(p, t, q, h, hs)

def copy.before.of(+m: U32, +depth: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +d: U32, +j: U32, +limit: Nat, hs4: (Bound.shape(depth, Packed.as_bits(dst)) & Bound.shape(depth, Packed.as_bits(dst))) & (Bound.shape(depth, Packed.as_bits(dst)) & Bound.shape(depth, Packed.as_bits(dst))), +hd: MNat.lt(depth, 31n), +hl: MNat.le(limit, 1n+Nat.mul(Lemmas.pow2(depth), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)), +hj: MNat.lt(U32.to_nat(j), U32.to_nat(d)), +end: MNat.lt(Nat.add(U32.to_nat(m), U32.to_nat(d)), limit)) -> {Packed.peek(Packed.copy(m, src, dst, 0, d), j) == Packed.peek(dst, j) : U32}:
  (h1, h2) = hs4
  (s1, s3) = h1
  (s4, s6) = h2
  +cap = Nat.mul(Lemmas.pow2(depth), 4n)
  +mn = U32.to_nat(m)
  +dn = U32.to_nat(d)
  +jn = U32.to_nat(j)
  +nr = norm(depth, src)
  +bb = Model.bytes_of(dst)
  +l = Model.take_s(mn, Model.bytes_of(nr))
  +hs : MNat.lt(Nat.add(dn, mn), limit) = (%MNat.add_comm(mn, dn) : MNat.lt(_, limit); end)
  +hc : MNat.le(Nat.add(dn, mn), cap) = MNat.le_of_lt_succ(Nat.add(dn, mn), cap, MNat.lt_of_lt_of_le(Nat.add(dn, mn), limit, 1n+cap, hs, hl))
  +hmc = MNat.le_trans(mn, Nat.add(dn, mn), cap, MNat.le_add_left(mn, dn), hc)
  +hml = MNat.lt_of_le_of_lt(mn, Nat.add(dn, mn), limit, MNat.le_add_left(mn, dn), hs)
  +hjc = MNat.lt_of_lt_of_le(jn, dn, cap, hj, MNat.le_trans(dn, Nat.add(dn, mn), cap, MNat.le_add_right(dn, mn), hc))
  +out = Packed.copy(m, nr, dst, 0, d)
  +e0 = Copy.copy_model(m, depth, depth, nr, dst, 0, d, norm_shape(depth, src), s1, hd, hd, hmc, hc, limit, hu, hml, hs)
  +hlen : MNat.lt(jn, String.length(bb)) = (%Equal.sym(Nat, String.length(bb), cap, Model.len_bytes(depth, dst, s3)) : MNat.lt(jn, _); hjc)
  +hd1 = Nat.is_lt(jn, Model.half_bytes(depth))
  +po = Model.peek_bytes(depth, out, j, hd1, {==}, Model.triple(depth, out, Packed.copy_shape(depth, m, nr, dst, 0, d, s4)), hd, hjc)
  +pd = Model.peek_bytes(depth, dst, j, hd1, {==}, Model.triple(depth, dst, s6), hd, hjc)
  +e1 : {Packed.peek(out, j) == Model.byte_at(Copy.over(bb, dn, l), jn) : U32} = (%e0 : {Packed.peek(out, j) == Model.byte_at(_, jn) : U32}; po)
  +e2 = Model.byte_at_left(Model.take_s(dn, bb), l ++ Lane.drop_s(Nat.add(dn, String.length(l)), bb), jn, take_pos(dn, bb, jn, hj, hlen))
  +e3 = Model.byte_at_take(dn, bb, jn, hj)
  %copy_same(m, depth, src, dst, 0, d, hd, hmc, limit, hu, hml) : {Packed.peek(_, j) == Packed.peek(dst, j) : U32}
  Equal.trans(U32, Packed.peek(out, j), Model.byte_at(Copy.over(bb, dn, l), jn), Packed.peek(dst, j), e1,
    Equal.trans(U32, Model.byte_at(Copy.over(bb, dn, l), jn), Model.byte_at(Model.take_s(dn, bb), jn), Packed.peek(dst, j), e2,
      Equal.trans(U32, Model.byte_at(Model.take_s(dn, bb), jn), Model.byte_at(bb, jn), Packed.peek(dst, j), e3, Equal.sym(U32, Packed.peek(dst, j), Model.byte_at(bb, jn), pd))))

# A copy leaves the octets before its target.
def copy.before(+m: U32, +depth: Nat, +src: Tree.Tree<U32>, +dst: Tree.Tree<U32>, +d: U32, +j: U32, +limit: Nat, sh: Bound.shape(depth, Packed.as_bits(dst)), +hd: MNat.lt(depth, 31n), +hl: MNat.le(limit, 1n+Nat.mul(Lemmas.pow2(depth), 4n)), +hu: MNat.le(limit, Lemmas.pow2(32n)), +hj: MNat.lt(U32.to_nat(j), U32.to_nat(d)), +end: MNat.lt(Nat.add(U32.to_nat(m), U32.to_nat(d)), limit)) -> {Packed.peek(Packed.copy(m, src, dst, 0, d), j) == Packed.peek(dst, j) : U32}:
  copy.before.of(m, depth, src, dst, d, j, limit, dup(depth, dst, sh), hd, hl, hu, hj, end)
