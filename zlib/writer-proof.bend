# Bits.Writer on the tree model: an LSB-first write appends the field's bits to the stream.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ../lemmas/array.bend as Tree
import ../bytes/append-proof.bend as Packed
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ../bits/capacity-proof.bend as Cap
import ../bits/position-proof.bend as Pos
import ../bytes/lane-proof.bend as Lane
import ../bytes/canonical-model.bend as BM

# ---- the code, word for word, on the tree model

def m.or(some: Bool, +t: Tree.Tree<U32>, +k: U32, +x: U32) -> Tree.Tree<U32>:
  match some:
    case True{}:
      Packed.set(t, k, U32.or(Tree.read(U32, t, k), x))
    case False{}:
      t

def m.put(+t: Tree.Tree<U32>, +k: U32, +x0: U32, +x1: U32) -> Tree.Tree<U32>:
  m.or(U32.is_ne(x1, 0), m.or(U32.is_ne(x0, 0), t, k, x0), (k + 1 : U32), x1)

def m.room(full: Bool, +t: Tree.Tree<U32>, +dep: U32) -> Tree.Tree<U32>:
  match full:
    case True{}:
      Tree.Node{t, Packed.fresh(U32.to_nat(dep))}
    case False{}:
      t

def m.rdep(full: Bool, +dep: U32) -> U32:
  Bool.pick(U32, full, (dep + 1 : U32), dep)

def full(+dep: U32, +pos: Nat, +n: U32) -> Bool:
  U32.is_lt(U32.shln(1, U32.to_nat(dep)), Bits.pos.words(Nat.add(pos, U32.to_nat(n))))

def mval(+n: U32, +v: U32) -> U32:
  U32.and(v, Bits.mask(n))

def x0(+pos: Nat, +n: U32, +v: U32) -> U32:
  U32.shln(mval(n, v), U32.to_nat(Bits.pos.offset(pos)))

def x1(+pos: Nat, +n: U32, +v: U32) -> U32:
  U32.shrn(mval(n, v), U32.to_nat((32 - Bits.pos.offset(pos) : U32)))

def wtree(+t: Tree.Tree<U32>, +dep: U32, +pos: Nat, +n: U32, +v: U32) -> Tree.Tree<U32>:
  m.put(m.room(full(dep, pos, n), t, dep), Bits.pos.index(pos), x0(pos, n, v), x1(pos, n, v))

def wdep(+dep: U32, +pos: Nat, +n: U32) -> U32:
  m.rdep(full(dep, pos, n), dep)

def or_bridge(some: Bool, +t: Tree.Tree<U32>, +k: U32, +x: U32) -> {Bits.or.if(some, Tree.reify(U32, t), k, x) == Tree.reify(U32, m.or(some, t, k, x)) : Array<U32>}:
  match some:
    case True{}:
      %Tree.tree_get(U32, t, k) : {Bits.or.of(k, x, _) == Tree.reify(U32, Packed.set(t, k, U32.or(Tree.read(U32, t, k), x))) : Array<U32>}
      %Packed.set_bridge(t, k, U32.or(Tree.read(U32, t, k), x)) : {_ == Tree.reify(U32, Packed.set(t, k, U32.or(Tree.read(U32, t, k), x))) : Array<U32>}
      {==}
    case False{}:
      {==}

def put_bridge(+t: Tree.Tree<U32>, +k: U32, +a: U32, +b: U32) -> {Bits.write.put(k, (a, b), Tree.reify(U32, t)) == Tree.reify(U32, m.put(t, k, a, b)) : Array<U32>}:
  +inner = m.or(U32.is_ne(a, 0), t, k, a)
  %Equal.sym(Array<U32>, Bits.or.if(U32.is_ne(a, 0), Tree.reify(U32, t), k, a), Tree.reify(U32, inner), or_bridge(U32.is_ne(a, 0), t, k, a)) : {Bits.or.if(U32.is_ne(b, 0), _, (k + 1 : U32), b) == Tree.reify(U32, m.put(t, k, a, b)) : Array<U32>}
  or_bridge(U32.is_ne(b, 0), inner, (k + 1 : U32), b)

def room_bridge(f: Bool, +t: Tree.Tree<U32>, +dep: U32, +pos: Nat) -> {Bits.room(f, Bits.Writer{Tree.reify(U32, t), dep, pos, False{}}) == Bits.Writer{Tree.reify(U32, m.room(f, t, dep)), m.rdep(f, dep), pos, False{}} : Bits.Writer}:
  match f:
    case True{}:
      %Packed.fresh_bridge(U32.to_nat(dep)) : {Bits.Writer{ANode{Tree.reify(U32, t), _}, (dep + 1 : U32), pos, False{}} == Bits.Writer{ANode{Tree.reify(U32, t), Tree.reify(U32, Packed.fresh(U32.to_nat(dep)))}, (dep + 1 : U32), pos, False{}} : Bits.Writer}
      {==}
    case False{}:
      {==}

def min_32.go(c: Bool, +n: U32, +ec: {U32.is_lt(n, 32) == c : Bool}, +h: MNat.le(U32.to_nat(n), 32n)) -> {Bool.pick(U32, c, n, 32) == n : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      +ge : MNat.le(32n, U32.to_nat(n)) = MNat.le_of_not_lt(U32.to_nat(n), 32n, (%Lemmas.u32_is_lt_nat(n, 32) : {_ == False{} : Bool}; ec))
      Equal.sym(U32, n, 32, Lemmas.u32_to_nat_inj(n, 32, MNat.le_antisymm(U32.to_nat(n), 32n, h, ge)))

def min_32(+n: U32, +h: MNat.le(U32.to_nat(n), 32n)) -> {U32.min(n, 32) == n : U32}:
  match n:
    case U32{+x}:
      min_32.go(U32.is_lt(U32{x}, 32), U32{x}, {==}, h)

# Writer.lsb on a writer in LSB order, as the tree model.
def lsb_bridge(+t: Tree.Tree<U32>, +dep: U32, +pos: Nat, +n: U32, +v: U32, +hn: MNat.le(U32.to_nat(n), 32n)) -> {Bits.Writer.lsb(Bits.Writer{Tree.reify(U32, t), dep, pos, False{}}, n, v) == Bits.Writer{Tree.reify(U32, wtree(t, dep, pos, n, v)), wdep(dep, pos, n), Nat.add(pos, U32.to_nat(n)), False{}} : Bits.Writer}:
  +f = full(dep, pos, n)
  +t1 = m.room(f, t, dep)
  +d1 = m.rdep(f, dep)
  +k = Bits.pos.index(pos)
  -rhs : Bits.Writer = Bits.Writer{Tree.reify(U32, wtree(t, dep, pos, n, v)), wdep(dep, pos, n), Nat.add(pos, U32.to_nat(n)), False{}}
  %Equal.sym(U32, U32.min(n, 32), n, min_32(n, hn)) : {Bits.write.at(False{}, Bits.room(U32.is_lt(U32.shln(1, U32.to_nat(dep)), Bits.pos.words(Nat.add(pos, U32.to_nat(_)))), Bits.Writer{Tree.reify(U32, t), dep, pos, False{}}), _, v) == rhs : Bits.Writer}
  %Equal.sym(Bits.Writer, Bits.room(f, Bits.Writer{Tree.reify(U32, t), dep, pos, False{}}), Bits.Writer{Tree.reify(U32, t1), d1, pos, False{}}, room_bridge(f, t, dep, pos)) : {Bits.write.at(False{}, _, n, v) == rhs : Bits.Writer}
  %Equal.sym(Array<U32>, Bits.write.put(k, (x0(pos, n, v), x1(pos, n, v)), Tree.reify(U32, t1)), Tree.reify(U32, m.put(t1, k, x0(pos, n, v), x1(pos, n, v))), put_bridge(t1, k, x0(pos, n, v), x1(pos, n, v))) : {Bits.Writer{_, d1, Nat.add(pos, U32.to_nat(n)), False{}} == rhs : Bits.Writer}
  {==}

# ---- the stream: a balanced tree holds the bits written so far, then zeros

type WInv<-t: Tree.Tree<U32>, -dep: U32, -s: List<&2, Bool>> is Data:
  WInv{b: TB.Bal(U32.to_nat(dep), t), d: MNat.lt(U32.to_nat(dep), 31n), l: MNat.le(B.len(s), TB.cap(U32.to_nat(dep))), e: {TB.tb(t) == B.pad(TB.cap(U32.to_nat(dep)), s) : List<&2, Bool>}}

def not_false(b: Bool, e: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, MNat.internal_false_ne_true(Equal.sym(Bool, True{}, False{}, e)))

def zero_of_ne(+x: U32, e: {U32.is_ne(x, 0) == False{} : Bool}) -> {x == 0 : U32}:
  Lane.is_eq_true(x, 0, not_false(U32.is_eq(x, 0), e))

def lor_zs_r(+xs: List<&2, Bool>) -> {B.lor(xs, B.zs(B.len(xs))) == xs : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(Bool, Bool.or(x, False{}), x, B.or_false(x)) : {Con{_, B.lor(t, B.zs(B.len(t)))} == Con{x, t} : List<&2, Bool>}
      %lor_zs_r(t) : {Con{x, B.lor(t, B.zs(B.len(t)))} == Con{x, _} : List<&2, Bool>}
      {==}

def shln_zero(k: Nat) -> {U32.shln(0, k) == 0 : U32}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      %shln_zero(p) : {U32.shl(U32.shln(0, p)) == U32.shl(_) : U32}
      {==}

def sub_le_of_le_add(a: Nat, b: Nat, +c: Nat, h: MNat.le(a, Nat.add(b, c))) -> MNat.le(Nat.sub(a, b), c):
  match a b:
    case 0n _:
      MNat.zero_le(c)
    case 1n+i 0n:
      h
    case 1n+i 1n+j:
      sub_le_of_le_add(i, j, c, h)

# ORing x into word k: the word's bits ORed with x's, in place.
def word_or_tb.go(+d: Nat, +t: Tree.Tree<U32>, +k: U32, +x: U32, c: Bool, +ec: {U32.is_ne(x, 0) == c : Bool}, +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> {TB.tb(m.or(c, t, k, x)) == B.orw(TB.tb(t), Nat.mul(U32.to_nat(k), 32n), B.ub(x)) : List<&2, Bool>}:
  match c:
    case True{}:
      +bb = TB.tb(t)
      +kk = U32.to_nat(k)
      +mk = Nat.mul(kk, 32n)
      +r = Tree.read(U32, t, k)
      +rest = B.dp(Nat.mul(1n+kk, 32n), bb)
      +er : {B.dp(mk, bb) == B.app(B.ub(r), rest) : List<&2, Bool>} = TB.read_tb(d, t, k, TB.bal_sh(d, t, hb), hd, hk)
      +eadd : {Nat.add(mk, 32n) == Nat.mul(1n+kk, 32n) : Nat} = MNat.add_comm(mk, 32n)
      %Equal.sym(Nat, Nat.add(mk, 32n), Nat.mul(1n+kk, 32n), eadd) : {TB.tb(Packed.set(t, k, U32.or(r, x))) == B.app(B.tk(mk, bb), B.app(B.lor(B.tk(32n, B.dp(mk, bb)), B.ub(x)), B.dp(_, bb))) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.dp(mk, bb), B.app(B.ub(r), rest), er) : {TB.tb(Packed.set(t, k, U32.or(r, x))) == B.app(B.tk(mk, bb), B.app(B.lor(B.tk(32n, _), B.ub(x)), rest)) : List<&2, Bool>}
      %B.len_ub(r) : {TB.tb(Packed.set(t, k, U32.or(r, x))) == B.app(B.tk(mk, bb), B.app(B.lor(B.tk(_, B.app(B.ub(r), rest)), B.ub(x)), rest)) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.tk(B.len(B.ub(r)), B.app(B.ub(r), rest)), B.ub(r), B.tk_len(B.ub(r), rest)) : {TB.tb(Packed.set(t, k, U32.or(r, x))) == B.app(B.tk(mk, bb), B.app(B.lor(_, B.ub(x)), rest)) : List<&2, Bool>}
      %B.ub_or(r, x) : {TB.tb(Packed.set(t, k, U32.or(r, x))) == B.app(B.tk(mk, bb), B.app(_, rest)) : List<&2, Bool>}
      TB.set_tb(d, t, k, U32.or(r, x), hb, hd, hk)
    case False{}:
      +bb = TB.tb(t)
      +kk = U32.to_nat(k)
      +mk = Nat.mul(kk, 32n)
      +r = Tree.read(U32, t, k)
      +rest = B.dp(Nat.mul(1n+kk, 32n), bb)
      +er : {B.dp(mk, bb) == B.app(B.ub(r), rest) : List<&2, Bool>} = TB.read_tb(d, t, k, TB.bal_sh(d, t, hb), hd, hk)
      +eadd : {Nat.add(mk, 32n) == Nat.mul(1n+kk, 32n) : Nat} = MNat.add_comm(mk, 32n)
      +ez : {x == 0 : U32} = zero_of_ne(x, ec)
      %Equal.sym(Nat, Nat.add(mk, 32n), Nat.mul(1n+kk, 32n), eadd) : {bb == B.app(B.tk(mk, bb), B.app(B.lor(B.tk(32n, B.dp(mk, bb)), B.ub(x)), B.dp(_, bb))) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.dp(mk, bb), B.app(B.ub(r), rest), er) : {bb == B.app(B.tk(mk, bb), B.app(B.lor(B.tk(32n, _), B.ub(x)), rest)) : List<&2, Bool>}
      %B.len_ub(r) : {bb == B.app(B.tk(mk, bb), B.app(B.lor(B.tk(_, B.app(B.ub(r), rest)), B.ub(x)), rest)) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.tk(B.len(B.ub(r)), B.app(B.ub(r), rest)), B.ub(r), B.tk_len(B.ub(r), rest)) : {bb == B.app(B.tk(mk, bb), B.app(B.lor(_, B.ub(x)), rest)) : List<&2, Bool>}
      %Equal.sym(U32, x, 0, ez) : {bb == B.app(B.tk(mk, bb), B.app(B.lor(B.ub(r), B.ub(_)), rest)) : List<&2, Bool>}
      %B.len_ub(r) : {bb == B.app(B.tk(mk, bb), B.app(B.lor(B.ub(r), B.zs(_)), rest)) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.lor(B.ub(r), B.zs(B.len(B.ub(r)))), B.ub(r), lor_zs_r(B.ub(r))) : {bb == B.app(B.tk(mk, bb), B.app(_, rest)) : List<&2, Bool>}
      %er : {bb == B.app(B.tk(mk, bb), _) : List<&2, Bool>}
      Equal.sym(List<&2, Bool>, B.app(B.tk(mk, bb), B.dp(mk, bb)), bb, B.take_drop(mk, bb))

def word_or_tb(+d: Nat, +t: Tree.Tree<U32>, +k: U32, +x: U32, +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +hk: MNat.lt(U32.to_nat(k), Lemmas.pow2(d))) -> {TB.tb(m.or(U32.is_ne(x, 0), t, k, x)) == B.orw(TB.tb(t), Nat.mul(U32.to_nat(k), 32n), B.ub(x)) : List<&2, Bool>}:
  word_or_tb.go(d, t, k, x, U32.is_ne(x, 0), {==}, hb, hd, hk)

def bal_or(+d: Nat, some: Bool, +t: Tree.Tree<U32>, +k: U32, +x: U32, +hb: TB.Bal(d, t)) -> TB.Bal(d, m.or(some, t, k, x)):
  match some:
    case True{}:
      TB.bal_set(d, t, k, U32.or(Tree.read(U32, t, k), x), hb)
    case False{}:
      hb

def ub_x0(+pos: Nat, +n: U32, +v: U32) -> {B.ub(x0(pos, n, v)) == B.pad(32n, B.app(B.zs(U32.to_nat(Bits.pos.offset(pos))), B.tk(U32.to_nat(n), B.ub(v)))) : List<&2, Bool>}:
  +r = U32.to_nat(Bits.pos.offset(pos))
  +tt = B.tk(U32.to_nat(n), B.ub(v))
  +hr : MNat.le(r, 32n) = MNat.le_trans(r, 31n, 32n, Pos.offset_bound(pos), {==})
  +e32 : {Nat.add(r, Nat.sub(32n, r)) == 32n : Nat} = MNat.add_sub_of_le(r, 32n, hr)
  %e32 : {B.ub(x0(pos, n, v)) == B.pad(_, B.app(B.zs(r), tt)) : List<&2, Bool>}
  %B.len_zs(r) : {B.ub(x0(pos, n, v)) == B.pad(Nat.add(_, Nat.sub(32n, r)), B.app(B.zs(r), tt)) : List<&2, Bool>}
  %B.app_pad(B.zs(r), Nat.sub(32n, r), tt) : {B.ub(x0(pos, n, v)) == _ : List<&2, Bool>}
  %B.tk_pad(Nat.sub(32n, r), 32n, tt, B.sub_le32(r)) : {B.ub(x0(pos, n, v)) == B.app(B.zs(r), _) : List<&2, Bool>}
  %B.ub_mval(n, v) : {B.ub(x0(pos, n, v)) == B.app(B.zs(r), B.tk(Nat.sub(32n, r), _)) : List<&2, Bool>}
  B.ub_shln(mval(n, v), r, hr)

def len_field(+n: U32, +v: U32, +hn: MNat.le(U32.to_nat(n), 32n)) -> {B.len(B.tk(U32.to_nat(n), B.ub(v))) == U32.to_nat(n) : Nat}:
  B.len_tk(U32.to_nat(n), B.ub(v), (%Equal.sym(Nat, B.len(B.ub(v)), 32n, B.len_ub(v)) : MNat.le(U32.to_nat(n), _); hn))

def ub_x1(+pos: Nat, +n: U32, +v: U32, +hn: MNat.le(U32.to_nat(n), 32n)) -> {B.ub(x1(pos, n, v)) == B.pad(32n, B.dp(Nat.sub(32n, U32.to_nat(Bits.pos.offset(pos))), B.tk(U32.to_nat(n), B.ub(v)))) : List<&2, Bool>}:
  +off = Bits.pos.offset(pos)
  +r = U32.to_nat(off)
  +nn = U32.to_nat(n)
  +tt = B.tk(nn, B.ub(v))
  +sr = Nat.sub(32n, r)
  +xx = B.dp(sr, tt)
  +hr : MNat.le(r, 32n) = MNat.le_trans(r, 31n, 32n, Pos.offset_bound(pos), {==})
  +e32 : {Nat.add(r, sr) == 32n : Nat} = MNat.add_sub_of_le(r, 32n, hr)
  +es : {U32.to_nat((32 - off : U32)) == sr : Nat} = Lemmas.u32_sub_nat(32, off, hr)
  +hx : MNat.le(B.len(xx), r) = (
    %Equal.sym(Nat, B.len(xx), Nat.sub(B.len(tt), sr), B.len_dp(sr, tt)) : MNat.le(_, r)
    %Equal.sym(Nat, B.len(tt), nn, len_field(n, v, hn)) : MNat.le(Nat.sub(_, sr), r)
    sub_le_of_le_add(nn, sr, r, (
      %Equal.sym(Nat, Nat.add(sr, r), Nat.add(r, sr), MNat.add_comm(sr, r)) : MNat.le(nn, _)
      %Equal.sym(Nat, Nat.add(r, sr), 32n, e32) : MNat.le(nn, _)
      hn)))
  %Equal.sym(Nat, U32.to_nat((32 - off : U32)), sr, es) : {B.ub(U32.shrn(mval(n, v), _)) == B.pad(32n, xx) : List<&2, Bool>}
  %B.pad_pad_short(32n, r, xx, hx) : {B.ub(U32.shrn(mval(n, v), sr)) == _ : List<&2, Bool>}
  %e32 : {B.ub(U32.shrn(mval(n, v), sr)) == B.pad(_, B.pad(r, xx)) : List<&2, Bool>}
  %B.len_pad(r, xx) : {B.ub(U32.shrn(mval(n, v), sr)) == B.pad(Nat.add(_, sr), B.pad(r, xx)) : List<&2, Bool>}
  %B.app_zs_pad(B.pad(r, xx), sr) : {B.ub(U32.shrn(mval(n, v), sr)) == _ : List<&2, Bool>}
  %B.sub_sub(r, 32n, hr) : {B.ub(U32.shrn(mval(n, v), sr)) == B.app(B.pad(_, xx), B.zs(sr)) : List<&2, Bool>}
  %B.dp_pad(sr, 32n, tt, B.sub_le32(r)) : {B.ub(U32.shrn(mval(n, v), sr)) == B.app(_, B.zs(sr)) : List<&2, Bool>}
  %B.ub_mval(n, v) : {B.ub(U32.shrn(mval(n, v), sr)) == B.app(B.dp(sr, _), B.zs(sr)) : List<&2, Bool>}
  B.ub_shrn(mval(n, v), sr, B.sub_le32(r))

# A field that ends inside its first word leaves nothing for the next.
def x1_zero(+pos: Nat, +n: U32, +v: U32, +hn: MNat.le(U32.to_nat(n), 32n), +hnc: MNat.le(Nat.add(U32.to_nat(Bits.pos.offset(pos)), U32.to_nat(n)), 32n)) -> {x1(pos, n, v) == 0 : U32}:
  +r = U32.to_nat(Bits.pos.offset(pos))
  +tt = B.tk(U32.to_nat(n), B.ub(v))
  +ht : MNat.le(B.len(tt), Nat.sub(32n, r)) = (
    %Equal.sym(Nat, B.len(tt), U32.to_nat(n), len_field(n, v, hn)) : MNat.le(_, Nat.sub(32n, r))
    B.le_sub_of_add_le(r, U32.to_nat(n), 32n, hnc))
  B.ub_inj(x1(pos, n, v), 0, (
    %B.dp_past(Nat.sub(32n, r), tt, ht) : {B.ub(x1(pos, n, v)) == B.pad(32n, _) : List<&2, Bool>}
    ub_x1(pos, n, v, hn)))

def mval_zero(+n: U32, +v: U32, +e0: {U32.to_nat(n) == 0n : Nat}) -> {mval(n, v) == 0 : U32}:
  B.ub_inj(mval(n, v), 0, (
    %e0 : {B.ub(mval(n, v)) == B.pad(32n, B.tk(_, B.ub(v))) : List<&2, Bool>}
    B.ub_mval(n, v)))

def x0_zero(+pos: Nat, +n: U32, +v: U32, +e0: {U32.to_nat(n) == 0n : Nat}) -> {x0(pos, n, v) == 0 : U32}:
  %Equal.sym(U32, mval(n, v), 0, mval_zero(n, v, e0)) : {U32.shln(_, U32.to_nat(Bits.pos.offset(pos))) == 0 : U32}
  shln_zero(U32.to_nat(Bits.pos.offset(pos)))

def x1_zero0(+pos: Nat, +n: U32, +v: U32, +e0: {U32.to_nat(n) == 0n : Nat}) -> {x1(pos, n, v) == 0 : U32}:
  %Equal.sym(U32, mval(n, v), 0, mval_zero(n, v, e0)) : {U32.shrn(_, U32.to_nat((32 - Bits.pos.offset(pos) : U32))) == 0 : U32}
  Packed.zero_shr(U32.to_nat((32 - Bits.pos.offset(pos) : U32)))

# Doubling the buffer keeps the stream and adds zero words.
def room_inv(f: Bool, +t: Tree.Tree<U32>, +dep: U32, +s: List<&2, Bool>, +n: U32, +ef: {f == Nat.is_lt(TB.cap(U32.to_nat(dep)), Nat.add(B.len(s), U32.to_nat(n))) : Bool}, inv: WInv<t, dep, s>, +hroom: MNat.lt(Nat.add(Nat.add(B.len(s), U32.to_nat(n)), 31n), Lemmas.pow2(35n))) -> WInv<m.room(f, t, dep), m.rdep(f, dep), s>:
  match f:
    case False{}:
      inv
    case True{}:
      match inv:
        case WInv{+hb, +hd, +hl, +he}:
          +dd = U32.to_nat(dep)
          +cd = TB.cap(dd)
          +e1 : {U32.to_nat((dep + 1 : U32)) == 1n+dd : Nat} = Cap.runtime_depth(True{}, dep, hd)
          +hd1 : MNat.lt(1n+dd, 31n) = Cap.depth_bound(True{}, dd, B.len(s), U32.to_nat(n), ef, hd, hroom)
          +b1 : TB.Bal(U32.to_nat((dep + 1 : U32)), Tree.Node{t, Packed.fresh(dd)}) = (
            %Equal.sym(Nat, U32.to_nat((dep + 1 : U32)), 1n+dd, e1) : TB.Bal(_, Tree.Node{t, Packed.fresh(dd)})
            BM.and_true(TB.bal(dd, t), TB.bal(dd, Packed.fresh(dd)), hb, TB.bal_fresh(dd)))
          +d1 : MNat.lt(U32.to_nat((dep + 1 : U32)), 31n) = (
            %Equal.sym(Nat, U32.to_nat((dep + 1 : U32)), 1n+dd, e1) : MNat.lt(_, 31n)
            hd1)
          +l1 : MNat.le(B.len(s), TB.cap(U32.to_nat((dep + 1 : U32)))) = (
            %Equal.sym(Nat, U32.to_nat((dep + 1 : U32)), 1n+dd, e1) : MNat.le(B.len(s), TB.cap(_))
            %TB.cap_succ(dd) : MNat.le(B.len(s), _)
            MNat.le_trans(B.len(s), cd, Nat.add(cd, cd), hl, MNat.le_add_right(cd, cd)))
          +x1e : {TB.tb(Tree.Node{t, Packed.fresh(dd)}) == B.pad(TB.cap(U32.to_nat((dep + 1 : U32))), s) : List<&2, Bool>} = (
            %Equal.sym(Nat, U32.to_nat((dep + 1 : U32)), 1n+dd, e1) : {TB.tb(Tree.Node{t, Packed.fresh(dd)}) == B.pad(TB.cap(_), s) : List<&2, Bool>}
            %TB.cap_succ(dd) : {TB.tb(Tree.Node{t, Packed.fresh(dd)}) == B.pad(_, s) : List<&2, Bool>}
            %Equal.sym(List<&2, Bool>, B.pad(Nat.add(cd, cd), s), B.app(B.pad(cd, s), B.pad(cd, B.dp(cd, s))), B.pad_add(cd, cd, s)) : {TB.tb(Tree.Node{t, Packed.fresh(dd)}) == _ : List<&2, Bool>}
            %Equal.sym(List<&2, Bool>, B.dp(cd, s), Nil{}, B.dp_past(cd, s, hl)) : {TB.tb(Tree.Node{t, Packed.fresh(dd)}) == B.app(B.pad(cd, s), B.pad(cd, _)) : List<&2, Bool>}
            %he : {TB.tb(Tree.Node{t, Packed.fresh(dd)}) == B.app(_, B.pad(cd, Nil{})) : List<&2, Bool>}
            %TB.tb_fresh(dd) : {TB.tb(Tree.Node{t, Packed.fresh(dd)}) == B.app(TB.tb(t), _) : List<&2, Bool>}
            {==})
          WInv{b1, d1, l1, x1e}
