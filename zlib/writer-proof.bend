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

# ---- every write appends its n bits

# Word k ends inside the buffer when k is below 2^d.
def word_room(+k: Nat, +d: Nat, h: MNat.lt(k, Lemmas.pow2(d))) -> MNat.le(Nat.add(Nat.mul(k, 32n), 32n), TB.cap(d)):
  %MNat.succ_mul(k, 32n) : MNat.le(_, TB.cap(d))
  MNat.mul_le_mul_right(1n+k, Lemmas.pow2(d), 32n, TB.lt_le_succ(k, Lemmas.pow2(d), h))

# ORing x0 into word k appends what fits in that word.
def first_word(+d: Nat, +t: Tree.Tree<U32>, +s: List<&2, Bool>, +n: U32, +v: U32, +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +he: {TB.tb(t) == B.pad(TB.cap(d), s) : List<&2, Bool>}, +hp37: MNat.lt(B.len(s), Lemmas.pow2(37n)), +hk: MNat.lt(U32.to_nat(Bits.pos.index(B.len(s))), Lemmas.pow2(d))) -> {TB.tb(m.or(U32.is_ne(x0(B.len(s), n, v), 0), t, Bits.pos.index(B.len(s)), x0(B.len(s), n, v))) == B.pad(TB.cap(d), B.app(s, B.tk(Nat.sub(32n, U32.to_nat(Bits.pos.offset(B.len(s)))), B.tk(U32.to_nat(n), B.ub(v))))) : List<&2, Bool>}:
  +p = B.len(s)
  +k = Bits.pos.index(p)
  +r = U32.to_nat(Bits.pos.offset(p))
  +j = Nat.mul(U32.to_nat(k), 32n)
  +f = B.tk(U32.to_nat(n), B.ub(v))
  +c = TB.cap(d)
  +es : {B.len(s) == Nat.add(j, r) : Nat} = Equal.sym(Nat, Nat.add(j, r), p, Pos.position_split(p, hp37))
  +hr : MNat.le(r, 32n) = MNat.le_trans(r, 31n, 32n, Pos.offset_bound(p), {==})
  +hc : MNat.le(Nat.add(j, 32n), c) = word_room(U32.to_nat(k), d, hk)
  Equal.trans(List<&2, Bool>, TB.tb(m.or(U32.is_ne(x0(p, n, v), 0), t, k, x0(p, n, v))), B.orw(TB.tb(t), j, B.ub(x0(p, n, v))), B.pad(c, B.app(s, B.tk(Nat.sub(32n, r), f))),
    word_or_tb(d, t, k, x0(p, n, v), hb, hd, hk),
    (%Equal.sym(List<&2, Bool>, TB.tb(t), B.pad(c, s), he) : {B.orw(_, j, B.ub(x0(p, n, v))) == B.pad(c, B.app(s, B.tk(Nat.sub(32n, r), f))) : List<&2, Bool>}
     %Equal.sym(List<&2, Bool>, B.ub(x0(p, n, v)), B.pad(32n, B.app(B.zs(r), f)), ub_x0(p, n, v)) : {B.orw(B.pad(c, s), j, _) == B.pad(c, B.app(s, B.tk(Nat.sub(32n, r), f))) : List<&2, Bool>}
     B.orw_pad(s, f, j, r, c, es, hr, hc)))

# A field that ends inside its first word.
def put_one(+d: Nat, +t: Tree.Tree<U32>, +s: List<&2, Bool>, +n: U32, +v: U32, +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +he: {TB.tb(t) == B.pad(TB.cap(d), s) : List<&2, Bool>}, +hn: MNat.le(U32.to_nat(n), 32n), +hp37: MNat.lt(B.len(s), Lemmas.pow2(37n)), +hk: MNat.lt(U32.to_nat(Bits.pos.index(B.len(s))), Lemmas.pow2(d)), +hnc: MNat.le(Nat.add(U32.to_nat(Bits.pos.offset(B.len(s))), U32.to_nat(n)), 32n)) -> {TB.tb(m.put(t, Bits.pos.index(B.len(s)), x0(B.len(s), n, v), x1(B.len(s), n, v))) == B.pad(TB.cap(d), B.app(s, B.tk(U32.to_nat(n), B.ub(v)))) : List<&2, Bool>}:
  +p = B.len(s)
  +k = Bits.pos.index(p)
  +r = U32.to_nat(Bits.pos.offset(p))
  +nn = U32.to_nat(n)
  +f = B.tk(nn, B.ub(v))
  +hlen : MNat.le(B.len(f), Nat.sub(32n, r)) = (
    %Equal.sym(Nat, B.len(f), nn, len_field(n, v, hn)) : MNat.le(_, Nat.sub(32n, r))
    B.le_sub_of_add_le(r, nn, 32n, hnc))
  %Equal.sym(U32, x1(p, n, v), 0, x1_zero(p, n, v, hn, hnc)) : {TB.tb(m.put(t, k, x0(p, n, v), _)) == B.pad(TB.cap(d), B.app(s, f)) : List<&2, Bool>}
  %B.tk_past(Nat.sub(32n, r), f, hlen) : {TB.tb(m.put(t, k, x0(p, n, v), 0)) == B.pad(TB.cap(d), B.app(s, _)) : List<&2, Bool>}
  first_word(d, t, s, n, v, hb, hd, he, hp37, hk)

# A field that runs into the next word.
def put_two(+d: Nat, +t: Tree.Tree<U32>, +s: List<&2, Bool>, +n: U32, +v: U32, +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +he: {TB.tb(t) == B.pad(TB.cap(d), s) : List<&2, Bool>}, +hn: MNat.le(U32.to_nat(n), 32n), +hp37: MNat.lt(B.len(s), Lemmas.pow2(37n)), +hk: MNat.lt(U32.to_nat(Bits.pos.index(B.len(s))), Lemmas.pow2(d)), +hc: MNat.le(Nat.add(B.len(s), U32.to_nat(n)), TB.cap(d)), +hcr: MNat.lt(32n, Nat.add(U32.to_nat(Bits.pos.offset(B.len(s))), U32.to_nat(n)))) -> {TB.tb(m.put(t, Bits.pos.index(B.len(s)), x0(B.len(s), n, v), x1(B.len(s), n, v))) == B.pad(TB.cap(d), B.app(s, B.tk(U32.to_nat(n), B.ub(v)))) : List<&2, Bool>}:
  +p = B.len(s)
  +k = Bits.pos.index(p)
  +kk = U32.to_nat(k)
  +k1 = (k + 1 : U32)
  +r = U32.to_nat(Bits.pos.offset(p))
  +sr = Nat.sub(32n, r)
  +nn = U32.to_nat(n)
  +f = B.tk(nn, B.ub(v))
  +c = TB.cap(d)
  +j = Nat.mul(kk, 32n)
  +j1 = Nat.mul(1n+kk, 32n)
  +s1 = B.app(s, B.tk(sr, f))
  +y = B.dp(sr, f)
  +xa = x0(p, n, v)
  +xb = x1(p, n, v)
  +inner = m.or(U32.is_ne(xa, 0), t, k, xa)
  +hp : MNat.le(p, TB.cap(d)) = MNat.le_trans(p, Nat.add(p, nn), c, MNat.le_add_right(p, nn), hc)
  +e1 : {TB.tb(inner) == B.pad(c, s1) : List<&2, Bool>} = first_word(d, t, s, n, v, hb, hd, he, hp37, hk)
  +hb1 : TB.Bal(d, inner) = bal_or(d, U32.is_ne(xa, 0), t, k, xa, hb)
  +ek1 : {U32.to_nat(k1) == 1n+kk : Nat} = Cap.next_index_nat(d, p, hd, hp)
  +hk1 : MNat.lt(U32.to_nat(k1), Lemmas.pow2(d)) = Cap.cross_next_index_lt(d, p, n, hd, hc, hcr)
  +hr : MNat.le(r, 32n) = MNat.le_trans(r, 31n, 32n, Pos.offset_bound(p), {==})
  +hlt : MNat.le(sr, nn) = sub_le_of_le_add(32n, r, nn, MNat.le_of_lt(32n, Nat.add(r, nn), hcr))
  +hle : MNat.le(sr, B.len(f)) = (%Equal.sym(Nat, B.len(f), nn, len_field(n, v, hn)) : MNat.le(sr, _); hlt)
  +es : {B.len(s) == Nat.add(j, r) : Nat} = Equal.sym(Nat, Nat.add(j, r), p, Pos.position_split(p, hp37))
  +es1 : {B.len(s1) == Nat.add(j1, 0n) : Nat} = (
    %Equal.sym(Nat, Nat.add(j1, 0n), j1, MNat.add_zero(j1)) : {B.len(s1) == _ : Nat}
    %Equal.sym(Nat, j1, Nat.add(j, 32n), MNat.succ_mul(kk, 32n)) : {B.len(s1) == _ : Nat}
    %Equal.sym(Nat, B.len(s1), Nat.add(B.len(s), B.len(B.tk(sr, f))), B.len_app(s, B.tk(sr, f))) : {_ == Nat.add(j, 32n) : Nat}
    %Equal.sym(Nat, B.len(B.tk(sr, f)), sr, B.len_tk(sr, f, hle)) : {Nat.add(B.len(s), _) == Nat.add(j, 32n) : Nat}
    %Equal.sym(Nat, B.len(s), Nat.add(j, r), es) : {Nat.add(_, sr) == Nat.add(j, 32n) : Nat}
    %Equal.sym(Nat, Nat.add(Nat.add(j, r), sr), Nat.add(j, Nat.add(r, sr)), MNat.add_assoc(j, r, sr)) : {_ == Nat.add(j, 32n) : Nat}
    %Equal.sym(Nat, Nat.add(r, sr), 32n, MNat.add_sub_of_le(r, 32n, hr)) : {Nat.add(j, _) == Nat.add(j, 32n) : Nat}
    {==})
  +hc1 : MNat.le(Nat.add(j1, 32n), c) = word_room(1n+kk, d, (%ek1 : MNat.lt(_, Lemmas.pow2(d)); hk1))
  +hy : MNat.le(B.len(y), 32n) = (
    %Equal.sym(Nat, B.len(y), Nat.sub(B.len(f), sr), B.len_dp(sr, f)) : MNat.le(_, 32n)
    MNat.le_trans(Nat.sub(B.len(f), sr), B.len(f), 32n, MNat.sub_le(B.len(f), sr), (%Equal.sym(Nat, B.len(f), nn, len_field(n, v, hn)) : MNat.le(_, 32n); hn)))
  Equal.trans(List<&2, Bool>, TB.tb(m.or(U32.is_ne(xb, 0), inner, k1, xb)), B.orw(TB.tb(inner), Nat.mul(U32.to_nat(k1), 32n), B.ub(xb)), B.pad(c, B.app(s, f)),
    word_or_tb(d, inner, k1, xb, hb1, hd, hk1),
    (%Equal.sym(List<&2, Bool>, TB.tb(inner), B.pad(c, s1), e1) : {B.orw(_, Nat.mul(U32.to_nat(k1), 32n), B.ub(xb)) == B.pad(c, B.app(s, f)) : List<&2, Bool>}
     %Equal.sym(Nat, U32.to_nat(k1), 1n+kk, ek1) : {B.orw(B.pad(c, s1), Nat.mul(_, 32n), B.ub(xb)) == B.pad(c, B.app(s, f)) : List<&2, Bool>}
     %Equal.sym(List<&2, Bool>, B.ub(xb), B.pad(32n, y), ub_x1(p, n, v, hn)) : {B.orw(B.pad(c, s1), j1, _) == B.pad(c, B.app(s, f)) : List<&2, Bool>}
     Equal.trans(List<&2, Bool>, B.orw(B.pad(c, s1), j1, B.pad(32n, y)), B.pad(c, B.app(s1, B.tk(32n, y))), B.pad(c, B.app(s, f)),
       B.orw_pad(s1, y, j1, 0n, c, es1, MNat.zero_le(32n), hc1),
       (%Equal.sym(List<&2, Bool>, B.tk(32n, y), y, B.tk_past(32n, y, hy)) : {B.pad(c, B.app(s1, _)) == B.pad(c, B.app(s, f)) : List<&2, Bool>}
        %Equal.sym(List<&2, Bool>, B.app(s1, y), B.app(s, B.app(B.tk(sr, f), y)), B.app_assoc(s, B.tk(sr, f), y)) : {B.pad(c, _) == B.pad(c, B.app(s, f)) : List<&2, Bool>}
        %B.take_drop(sr, f) : {B.pad(c, B.app(s, B.app(B.tk(sr, f), y))) == B.pad(c, B.app(s, _)) : List<&2, Bool>}
        {==}))))

def put_tb.go(nn: Nat, cr: Bool, +d: Nat, +t: Tree.Tree<U32>, +s: List<&2, Bool>, +n: U32, +v: U32, +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +he: {TB.tb(t) == B.pad(TB.cap(d), s) : List<&2, Bool>}, +hn: MNat.le(U32.to_nat(n), 32n), +hc: MNat.le(Nat.add(B.len(s), U32.to_nat(n)), TB.cap(d)), +hp37: MNat.lt(B.len(s), Lemmas.pow2(37n)), +e0: {U32.to_nat(n) == nn : Nat}, +ecr: {Nat.is_lt(32n, Nat.add(U32.to_nat(Bits.pos.offset(B.len(s))), U32.to_nat(n))) == cr : Bool}) -> {TB.tb(m.put(t, Bits.pos.index(B.len(s)), x0(B.len(s), n, v), x1(B.len(s), n, v))) == B.pad(TB.cap(d), B.app(s, B.tk(U32.to_nat(n), B.ub(v)))) : List<&2, Bool>}:
  match nn cr:
    case 0n _:
      +p = B.len(s)
      %Equal.sym(Nat, U32.to_nat(n), 0n, e0) : {TB.tb(m.put(t, Bits.pos.index(p), x0(p, n, v), x1(p, n, v))) == B.pad(TB.cap(d), B.app(s, B.tk(_, B.ub(v)))) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.app(s, Nil{}), s, B.app_nil(s)) : {TB.tb(m.put(t, Bits.pos.index(p), x0(p, n, v), x1(p, n, v))) == B.pad(TB.cap(d), _) : List<&2, Bool>}
      %Equal.sym(U32, x0(p, n, v), 0, x0_zero(p, n, v, e0)) : {TB.tb(m.put(t, Bits.pos.index(p), _, x1(p, n, v))) == B.pad(TB.cap(d), s) : List<&2, Bool>}
      %Equal.sym(U32, x1(p, n, v), 0, x1_zero0(p, n, v, e0)) : {TB.tb(m.put(t, Bits.pos.index(p), 0, _)) == B.pad(TB.cap(d), s) : List<&2, Bool>}
      he
    case 1n+q True{}:
      +p = B.len(s)
      +hpc : MNat.lt(p, TB.cap(d)) = MNat.lt_of_lt_of_le(p, Nat.add(p, 1n+q), TB.cap(d), MNat.lt_add_of_pos_right(p, q), (%e0 : MNat.le(Nat.add(p, _), TB.cap(d)); hc))
      put_two(d, t, s, n, v, hb, hd, he, hn, hp37, Cap.index_lt(d, p, hd, hpc), hc, ecr)
    case 1n+q False{}:
      +p = B.len(s)
      +hpc : MNat.lt(p, TB.cap(d)) = MNat.lt_of_lt_of_le(p, Nat.add(p, 1n+q), TB.cap(d), MNat.lt_add_of_pos_right(p, q), (%e0 : MNat.le(Nat.add(p, _), TB.cap(d)); hc))
      put_one(d, t, s, n, v, hb, hd, he, hn, hp37, Cap.index_lt(d, p, hd, hpc), MNat.le_of_not_lt(32n, Nat.add(U32.to_nat(Bits.pos.offset(p)), U32.to_nat(n)), ecr))

# The put keeps the invariant and appends the field.
def put_at(+t: Tree.Tree<U32>, +dep: U32, +s: List<&2, Bool>, +n: U32, +v: U32, inv: WInv<t, dep, s>, +hn: MNat.le(U32.to_nat(n), 32n), +hc: MNat.le(Nat.add(B.len(s), U32.to_nat(n)), TB.cap(U32.to_nat(dep))), +hp37: MNat.lt(B.len(s), Lemmas.pow2(37n))) -> WInv<m.put(t, Bits.pos.index(B.len(s)), x0(B.len(s), n, v), x1(B.len(s), n, v)), dep, B.app(s, B.tk(U32.to_nat(n), B.ub(v)))>:
  match inv:
    case WInv{+hb, +hd, +hl, +he}:
      +d = U32.to_nat(dep)
      +p = B.len(s)
      +nn = U32.to_nat(n)
      +f = B.tk(nn, B.ub(v))
      +xa = x0(p, n, v)
      +xb = x1(p, n, v)
      +k = Bits.pos.index(p)
      +b2 : TB.Bal(d, m.put(t, k, xa, xb)) = bal_or(d, U32.is_ne(xb, 0), m.or(U32.is_ne(xa, 0), t, k, xa), (k + 1 : U32), xb, bal_or(d, U32.is_ne(xa, 0), t, k, xa, hb))
      +l2 : MNat.le(B.len(B.app(s, f)), TB.cap(d)) = (
        %Equal.sym(Nat, B.len(B.app(s, f)), Nat.add(p, B.len(f)), B.len_app(s, f)) : MNat.le(_, TB.cap(d))
        %Equal.sym(Nat, B.len(f), nn, len_field(n, v, hn)) : MNat.le(Nat.add(p, _), TB.cap(d))
        hc)
      WInv{b2, hd, l2, put_tb.go(nn, Nat.is_lt(32n, Nat.add(U32.to_nat(Bits.pos.offset(p)), nn)), d, t, s, n, v, hb, hd, he, hn, hc, hp37, {==}, {==})}

def lt35_37(+p: Nat, +nn: Nat, h: MNat.lt(Nat.add(Nat.add(p, nn), 31n), Lemmas.pow2(35n))) -> MNat.lt(p, Lemmas.pow2(37n)):
  Pos.index_room(p, MNat.lt_of_le_of_lt(p, Nat.add(Nat.add(p, nn), 31n), Lemmas.pow2(35n), MNat.le_trans(p, Nat.add(p, nn), Nat.add(Nat.add(p, nn), 31n), MNat.le_add_right(p, nn), MNat.le_add_right(Nat.add(p, nn), 31n)), h))

# Writer.lsb's tree keeps the invariant: the stream gains the field's n bits.
def put_inv(+t: Tree.Tree<U32>, +dep: U32, +s: List<&2, Bool>, +n: U32, +v: U32, inv: WInv<t, dep, s>, +hn: MNat.le(U32.to_nat(n), 32n), +hroom: MNat.lt(Nat.add(Nat.add(B.len(s), U32.to_nat(n)), 31n), Lemmas.pow2(35n))) -> WInv<wtree(t, dep, B.len(s), n, v), wdep(dep, B.len(s), n), B.app(s, B.tk(U32.to_nat(n), B.ub(v)))>:
  match inv:
    case WInv{+hb, +hd, +hl, +he}:
      +p = B.len(s)
      +f = full(dep, p, n)
      +hd32 : MNat.lt(U32.to_nat(dep), 32n) = MNat.lt_trans(U32.to_nat(dep), 31n, 32n, hd, {==})
      +ef : {f == Nat.is_lt(TB.cap(U32.to_nat(dep)), Nat.add(p, U32.to_nat(n))) : Bool} = Cap.runtime_comparison(dep, p, n, hd32, hroom)
      +hc : MNat.le(Nat.add(p, U32.to_nat(n)), TB.cap(U32.to_nat(m.rdep(f, dep)))) = Cap.runtime_covers(f, dep, p, n, ef, hd, hl, hn)
      put_at(m.room(f, t, dep), m.rdep(f, dep), s, n, v, room_inv(f, t, dep, s, n, ef, WInv{hb, hd, hl, he}, hroom), hn, hc, lt35_37(p, U32.to_nat(n), hroom))

# ---- a writer in LSB order whose bits so far are s

def WS(-w: Bits.Writer, -s: List<&2, Bool>) -> Type:
  &t: Tree.Tree<U32> -> &dep: U32 -> {w == Bits.Writer{Tree.reify(U32, t), dep, B.len(s), False{}} : Bits.Writer} & WInv<t, dep, s>

def ws_new() -> WS(Bits.Writer.new(), Nil{}):
  (Tree.Leaf{0}, 0, {==}, WInv{{==}, {==}, {==}, {==}})

# Writer.lsb appends the low n bits of v.
def wput(-w: Bits.Writer, +s: List<&2, Bool>, +n: U32, +v: U32, h: WS(w, s), +hn: MNat.le(U32.to_nat(n), 32n), +hroom: MNat.lt(Nat.add(Nat.add(B.len(s), U32.to_nat(n)), 31n), Lemmas.pow2(35n))) -> WS(Bits.Writer.lsb(w, n, v), B.app(s, B.tk(U32.to_nat(n), B.ub(v)))):
  match h:
    case Tuple{+t, Tuple{+dep, Tuple{ew, inv}}}:
      +p = B.len(s)
      +nn = U32.to_nat(n)
      +f = B.tk(nn, B.ub(v))
      +wt = wtree(t, dep, p, n, v)
      +wd = wdep(dep, p, n)
      %Equal.sym(Bits.Writer, w, Bits.Writer{Tree.reify(U32, t), dep, p, False{}}, ew) : WS(Bits.Writer.lsb(_, n, v), B.app(s, f))
      %Equal.sym(Bits.Writer, Bits.Writer.lsb(Bits.Writer{Tree.reify(U32, t), dep, p, False{}}, n, v), Bits.Writer{Tree.reify(U32, wt), wd, Nat.add(p, nn), False{}}, lsb_bridge(t, dep, p, n, v, hn)) : WS(_, B.app(s, f))
      +eq : {Bits.Writer{Tree.reify(U32, wt), wd, Nat.add(p, nn), False{}} == Bits.Writer{Tree.reify(U32, wt), wd, B.len(B.app(s, f)), False{}} : Bits.Writer} = (
        %Equal.sym(Nat, B.len(B.app(s, f)), Nat.add(p, B.len(f)), B.len_app(s, f)) : {Bits.Writer{Tree.reify(U32, wt), wd, Nat.add(p, nn), False{}} == Bits.Writer{Tree.reify(U32, wt), wd, _, False{}} : Bits.Writer}
        %Equal.sym(Nat, B.len(f), nn, len_field(n, v, hn)) : {Bits.Writer{Tree.reify(U32, wt), wd, Nat.add(p, nn), False{}} == Bits.Writer{Tree.reify(U32, wt), wd, Nat.add(p, _), False{}} : Bits.Writer}
        {==})
      (wt, wd, eq, put_inv(t, dep, s, n, v, inv, hn, hroom))
