# Bits.Reader on the tree model: an LSB-first read takes the next bits of the stream.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./zlib.bend as Z
import ../lemmas/array.bend as Tree
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ../bits/capacity-proof.bend as Cap
import ../bits/position-proof.bend as Pos

def dp_add(a: Nat, +b: Nat, +xs: List<&2, Bool>) -> {B.dp(Nat.add(a, b), xs) == B.dp(b, B.dp(a, xs)) : List<&2, Bool>}:
  match a xs:
    case 0n _:
      {==}
    case 1n+p Nil{}:
      %Equal.sym(List<&2, Bool>, B.dp(b, Nil{}), Nil{}, B.dp_nil(b)) : {B.dp(Nat.add(1n+p, b), Nil{}) == _ : List<&2, Bool>}
      {==}
    case 1n+p Con{h, t}:
      dp_add(p, b, t)

def sub_le_of_le_add(a: Nat, b: Nat, +c: Nat, h: MNat.le(a, Nat.add(b, c))) -> MNat.le(Nat.sub(a, b), c):
  match a b:
    case 0n _:
      MNat.zero_le(c)
    case 1n+i 0n:
      h
    case 1n+i 1n+j:
      sub_le_of_le_add(i, j, c, h)

def absurd_lt_self(+p: Nat, h: MNat.lt(p, p)) -> Empty:
  MNat.lt_irrefl(p)(h)

# The 32-bit window at stream bit p: word p/32 from bit p%32 on, then the next word.
def wv(+t: Tree.Tree<U32>, +p: Nat) -> U32:
  +k = Bits.pos.index(p)
  +s = Bits.pos.offset(p)
  U32.or(U32.shrn(Tree.read(U32, t, k), U32.to_nat(s)), U32.shln(Tree.read(U32, t, (k + 1 : U32)), U32.to_nat((32 - s : U32))))

def win_eq(+t: Tree.Tree<U32>, +p: Nat) -> {Bits.win(False{}, Tree.reify(U32, t), p) == (Tree.reify(U32, t), wv(t, p)) : Array<U32> & U32}:
  +k = Bits.pos.index(p)
  +s = Bits.pos.offset(p)
  %Tree.tree_get(U32, t, k) : {Bits.win.lsb.at(k, s, _) == (Tree.reify(U32, t), wv(t, p)) : Array<U32> & U32}
  %Tree.tree_get(U32, t, (k + 1 : U32)) : {Bits.win.lsb.join(s, Tree.read(U32, t, k), _) == (Tree.reify(U32, t), wv(t, p)) : Array<U32> & U32}
  {==}

# The window's pieces: the rest of word p/32 from bit p%32, the start of the next word, and the stream after word p/32.
def wa(+t: Tree.Tree<U32>, +p: Nat) -> List<&2, Bool>:
  B.dp(U32.to_nat(Bits.pos.offset(p)), B.ub(Tree.read(U32, t, Bits.pos.index(p))))

def wh(+t: Tree.Tree<U32>, +p: Nat) -> List<&2, Bool>:
  B.tk(U32.to_nat(Bits.pos.offset(p)), B.ub(Tree.read(U32, t, (Bits.pos.index(p) + 1 : U32))))

def wr(+t: Tree.Tree<U32>, +p: Nat) -> List<&2, Bool>:
  B.dp(Nat.mul(1n+U32.to_nat(Bits.pos.index(p)), 32n), TB.tb(t))

def len_wa(+t: Tree.Tree<U32>, +p: Nat) -> {B.len(wa(t, p)) == Nat.sub(32n, U32.to_nat(Bits.pos.offset(p))) : Nat}:
  +lo = Tree.read(U32, t, Bits.pos.index(p))
  +s = U32.to_nat(Bits.pos.offset(p))
  %Equal.sym(Nat, B.len(wa(t, p)), Nat.sub(B.len(B.ub(lo)), s), B.len_dp(s, B.ub(lo))) : {_ == Nat.sub(32n, s) : Nat}
  %Equal.sym(Nat, B.len(B.ub(lo)), 32n, B.len_ub(lo)) : {Nat.sub(_, s) == Nat.sub(32n, s) : Nat}
  {==}

def win_glue(+d: Nat, +t: Tree.Tree<U32>, +p: Nat, +n: U32, +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +hp: MNat.lt(p, TB.cap(d)), core: {B.tk(U32.to_nat(n), B.app(wa(t, p), wh(t, p))) == B.tk(U32.to_nat(n), B.app(wa(t, p), wr(t, p))) : List<&2, Bool>}) -> {B.tk(U32.to_nat(n), B.ub(wv(t, p))) == B.tk(U32.to_nat(n), B.dp(p, TB.tb(t))) : List<&2, Bool>}:
  +k = Bits.pos.index(p)
  +kk = U32.to_nat(k)
  +off = Bits.pos.offset(p)
  +s = U32.to_nat(off)
  +nn = U32.to_nat(n)
  +lo = Tree.read(U32, t, k)
  +hi = Tree.read(U32, t, (k + 1 : U32))
  +a = wa(t, p)
  +hh = wh(t, p)
  +tbt = TB.tb(t)
  +mk = Nat.mul(kk, 32n)
  +rest = wr(t, p)
  +hs : MNat.le(s, 32n) = MNat.le_trans(s, 31n, 32n, Pos.offset_bound(p), {==})
  +hp37 : MNat.lt(p, Lemmas.pow2(37n)) = Cap.position_bound(d, p, hd, MNat.le_of_lt(p, TB.cap(d), hp))
  +hk : MNat.lt(kk, Lemmas.pow2(d)) = Cap.index_lt(d, p, hd, hp)
  +ew : {B.ub(wv(t, p)) == B.app(a, hh) : List<&2, Bool>} = (
    %Equal.sym(Nat, U32.to_nat((32 - off : U32)), Nat.sub(32n, s), Lemmas.u32_sub_nat(32, off, hs)) : {B.ub(U32.or(U32.shrn(lo, s), U32.shln(hi, _))) == B.app(a, hh) : List<&2, Bool>}
    B.window(lo, hi, s, hs))
  +edp : {B.dp(p, tbt) == B.app(a, rest) : List<&2, Bool>} = (
    %Pos.position_split(p, hp37) : {B.dp(_, tbt) == B.app(a, rest) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.dp(Nat.add(mk, s), tbt), B.dp(s, B.dp(mk, tbt)), dp_add(mk, s, tbt)) : {_ == B.app(a, rest) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.dp(mk, tbt), B.app(B.ub(lo), rest), TB.read_tb(d, t, k, TB.bal_sh(d, t, hb), hd, hk)) : {B.dp(s, _) == B.app(a, rest) : List<&2, Bool>}
    B.dp_app(s, B.ub(lo), rest, (%Equal.sym(Nat, B.len(B.ub(lo)), 32n, B.len_ub(lo)) : MNat.le(s, _); hs)))
  %Equal.sym(List<&2, Bool>, B.ub(wv(t, p)), B.app(a, hh), ew) : {B.tk(nn, _) == B.tk(nn, B.dp(p, tbt)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.dp(p, tbt), B.app(a, rest), edp) : {B.tk(nn, B.app(a, hh)) == B.tk(nn, _) : List<&2, Bool>}
  core

# The read ends in word p/32.
def win_lo(+t: Tree.Tree<U32>, +p: Nat, +n: U32, +h: MNat.le(Nat.add(U32.to_nat(Bits.pos.offset(p)), U32.to_nat(n)), 32n)) -> {B.tk(U32.to_nat(n), B.app(wa(t, p), wh(t, p))) == B.tk(U32.to_nat(n), B.app(wa(t, p), wr(t, p))) : List<&2, Bool>}:
  +nn = U32.to_nat(n)
  +a = wa(t, p)
  +hla : MNat.le(nn, B.len(a)) = (
    %Equal.sym(Nat, B.len(a), Nat.sub(32n, U32.to_nat(Bits.pos.offset(p))), len_wa(t, p)) : MNat.le(nn, _)
    B.le_sub_of_add_le(U32.to_nat(Bits.pos.offset(p)), nn, 32n, h))
  Equal.trans(List<&2, Bool>, B.tk(nn, B.app(a, wh(t, p))), B.tk(nn, a), B.tk(nn, B.app(a, wr(t, p))),
    TB.tk_app_le(nn, a, wh(t, p), hla),
    Equal.sym(List<&2, Bool>, B.tk(nn, B.app(a, wr(t, p))), B.tk(nn, a), TB.tk_app_le(nn, a, wr(t, p), hla)))

# The read runs into word p/32 + 1, which the buffer holds.
def win_hi(+d: Nat, +t: Tree.Tree<U32>, +p: Nat, +n: U32, +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +hn: MNat.le(U32.to_nat(n), 32n), +hpn: MNat.le(Nat.add(p, U32.to_nat(n)), TB.cap(d)), +hp: MNat.lt(p, TB.cap(d)), +hc: MNat.lt(32n, Nat.add(U32.to_nat(Bits.pos.offset(p)), U32.to_nat(n)))) -> {B.tk(U32.to_nat(n), B.app(wa(t, p), wh(t, p))) == B.tk(U32.to_nat(n), B.app(wa(t, p), wr(t, p))) : List<&2, Bool>}:
  +k = Bits.pos.index(p)
  +kk = U32.to_nat(k)
  +s = U32.to_nat(Bits.pos.offset(p))
  +nn = U32.to_nat(n)
  +a = wa(t, p)
  +hh = wh(t, p)
  +rest = wr(t, p)
  +tbt = TB.tb(t)
  +hi = Tree.read(U32, t, (k + 1 : U32))
  +la = B.len(a)
  +m = Nat.sub(nn, la)
  +k1 = (k + 1 : U32)
  +hs : MNat.le(s, 32n) = MNat.le_trans(s, 31n, 32n, Pos.offset_bound(p), {==})
  +hp1 : MNat.le(p, TB.cap(d)) = MNat.le_of_lt(p, TB.cap(d), hp)
  +ek1 : {U32.to_nat(k1) == 1n+kk : Nat} = Cap.next_index_nat(d, p, hd, hp1)
  +hk1 : MNat.lt(U32.to_nat(k1), Lemmas.pow2(d)) = Cap.cross_next_index_lt(d, p, n, hd, hpn, hc)
  +hla : MNat.le(la, nn) = (
    %Equal.sym(Nat, la, Nat.sub(32n, s), len_wa(t, p)) : MNat.le(_, nn)
    sub_le_of_le_add(32n, s, nn, MNat.le_of_lt(32n, Nat.add(s, nn), hc)))
  +hms : MNat.le(m, s) = (
    %Equal.sym(Nat, la, Nat.sub(32n, s), len_wa(t, p)) : MNat.le(Nat.sub(nn, _), s)
    sub_le_of_le_add(nn, Nat.sub(32n, s), s, (%Equal.sym(Nat, Nat.add(Nat.sub(32n, s), s), 32n, MNat.sub_add_cancel(32n, s, hs)) : MNat.le(nn, _); hn)))
  +hm32 : MNat.le(m, 32n) = MNat.le_trans(m, s, 32n, hms, hs)
  +r2 = B.dp(Nat.mul(1n+U32.to_nat(k1), 32n), tbt)
  +erest : {rest == B.app(B.ub(hi), r2) : List<&2, Bool>} = (
    %ek1 : {B.dp(Nat.mul(_, 32n), tbt) == B.app(B.ub(hi), r2) : List<&2, Bool>}
    TB.read_tb(d, t, k1, TB.bal_sh(d, t, hb), hd, hk1))
  %MNat.add_sub_of_le(la, nn, hla) : {B.tk(_, B.app(a, hh)) == B.tk(_, B.app(a, rest)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.tk(Nat.add(la, m), B.app(a, hh)), B.app(a, B.tk(m, hh)), TB.tk_add_app(a, m, hh)) : {_ == B.tk(Nat.add(la, m), B.app(a, rest)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.tk(Nat.add(la, m), B.app(a, rest)), B.app(a, B.tk(m, rest)), TB.tk_add_app(a, m, rest)) : {B.app(a, B.tk(m, hh)) == _ : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.tk(m, hh), B.tk(m, B.ub(hi)), B.tk_tk(m, s, B.ub(hi), hms)) : {B.app(a, _) == B.app(a, B.tk(m, rest)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, rest, B.app(B.ub(hi), r2), erest) : {B.app(a, B.tk(m, B.ub(hi))) == B.app(a, B.tk(m, _)) : List<&2, Bool>}
  %Equal.sym(List<&2, Bool>, B.tk(m, B.app(B.ub(hi), r2)), B.tk(m, B.ub(hi)), TB.tk_app_le(m, B.ub(hi), r2, (%Equal.sym(Nat, B.len(B.ub(hi)), 32n, B.len_ub(hi)) : MNat.le(m, _); hm32))) : {B.app(a, B.tk(m, B.ub(hi))) == B.app(a, _) : List<&2, Bool>}
  {==}

def win_bits.go(c: Bool, +d: Nat, +t: Tree.Tree<U32>, +p: Nat, +n: U32, +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +hn: MNat.le(U32.to_nat(n), 32n), +hpn: MNat.le(Nat.add(p, U32.to_nat(n)), TB.cap(d)), +hp: MNat.lt(p, TB.cap(d)), +ec: {Nat.is_lt(32n, Nat.add(U32.to_nat(Bits.pos.offset(p)), U32.to_nat(n))) == c : Bool}) -> {B.tk(U32.to_nat(n), B.ub(wv(t, p))) == B.tk(U32.to_nat(n), B.dp(p, TB.tb(t))) : List<&2, Bool>}:
  match c:
    case False{}:
      win_glue(d, t, p, n, hb, hd, hp, win_lo(t, p, n, MNat.le_of_not_lt(32n, Nat.add(U32.to_nat(Bits.pos.offset(p)), U32.to_nat(n)), ec)))
    case True{}:
      win_glue(d, t, p, n, hb, hd, hp, win_hi(d, t, p, n, hb, hd, hn, hpn, hp, ec))

def win_bits.zero(nn: Nat, +d: Nat, +t: Tree.Tree<U32>, +p: Nat, +n: U32, +hpn: MNat.le(Nat.add(p, U32.to_nat(n)), TB.cap(d)), +hge: MNat.le(TB.cap(d), p), +e: {U32.to_nat(n) == nn : Nat}) -> {B.tk(U32.to_nat(n), B.ub(wv(t, p))) == B.tk(U32.to_nat(n), B.dp(p, TB.tb(t))) : List<&2, Bool>}:
  match nn:
    case 0n:
      %Equal.sym(Nat, U32.to_nat(n), 0n, e) : {B.tk(_, B.ub(wv(t, p))) == B.tk(_, B.dp(p, TB.tb(t))) : List<&2, Bool>}
      {==}
    case 1n+ +q:
      Empty.absurd({B.tk(U32.to_nat(n), B.ub(wv(t, p))) == B.tk(U32.to_nat(n), B.dp(p, TB.tb(t))) : List<&2, Bool>}, absurd_lt_self(p,
        MNat.lt_of_lt_of_le(p, Nat.add(p, 1n+q), p, MNat.lt_add_of_pos_right(p, q),
          MNat.le_trans(Nat.add(p, 1n+q), TB.cap(d), p, (%e : MNat.le(Nat.add(p, _), TB.cap(d)); hpn), hge))))

def win_bits.at(lt: Bool, +d: Nat, +t: Tree.Tree<U32>, +p: Nat, +n: U32, +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +hn: MNat.le(U32.to_nat(n), 32n), +hpn: MNat.le(Nat.add(p, U32.to_nat(n)), TB.cap(d)), +el: {Nat.is_lt(p, TB.cap(d)) == lt : Bool}) -> {B.tk(U32.to_nat(n), B.ub(wv(t, p))) == B.tk(U32.to_nat(n), B.dp(p, TB.tb(t))) : List<&2, Bool>}:
  match lt:
    case True{}:
      win_bits.go(Nat.is_lt(32n, Nat.add(U32.to_nat(Bits.pos.offset(p)), U32.to_nat(n))), d, t, p, n, hb, hd, hn, hpn, el, {==})
    case False{}:
      win_bits.zero(U32.to_nat(n), d, t, p, n, hpn, MNat.le_of_not_lt(p, TB.cap(d), el), {==})

def win_bits(+d: Nat, +t: Tree.Tree<U32>, +p: Nat, +n: U32, +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +hn: MNat.le(U32.to_nat(n), 32n), +hpn: MNat.le(Nat.add(p, U32.to_nat(n)), TB.cap(d))) -> {B.tk(U32.to_nat(n), B.ub(wv(t, p))) == B.tk(U32.to_nat(n), B.dp(p, TB.tb(t))) : List<&2, Bool>}:
  win_bits.at(Nat.is_lt(p, TB.cap(d)), d, t, p, n, hb, hd, hn, hpn, {==})

# ---- reads

# The order of the last read: none yet, or LSB-first.
def LsbLast(l: Maybe<&2, Bool>) -> Type:
  match l:
    case None{}:
      Unit
    case Some{b}:
      match b:
        case True{}:
          Empty
        case False{}:
          Unit

def left_lsb(last: Maybe<&2, Bool>, +left: Nat, hl: LsbLast(last)) -> {Bits.read.left(last, False{}, left) == left : Nat}:
  match last:
    case None{}:
      {==}
    case Some{b}:
      match b:
        case False{}:
          {==}
        case True{}:
          match hl:

def rd(+t: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>) -> Bits.Reader:
  Bits.Reader{Tree.reify(U32, t), total, Nat.sub(total, p), last}

def bits_at(+t: Tree.Tree<U32>, +p: Nat, +n: U32) -> U32:
  B.u32of(B.tk(U32.to_nat(n), B.dp(p, TB.tb(t))))

# An LSB read of n bits at p, inside the stream, answers those bits.
def rd_lsb(+d: Nat, +t: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +n: U32, hl: LsbLast(last), +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +hn: MNat.le(U32.to_nat(n), 32n), +hpn: MNat.le(Nat.add(p, U32.to_nat(n)), total), +htc: MNat.le(total, TB.cap(d))) -> {Bits.Reader.lsb(rd(t, total, p, last), n) == (rd(t, total, Nat.add(p, U32.to_nat(n)), Some{False{}}), Some{bits_at(t, p, n)}) : Bits.Reader & Maybe<&2, U32>}:
  +nn = U32.to_nat(n)
  +left = Nat.sub(total, p)
  -a = Tree.reify(U32, t)
  +w = wv(t, p)
  +hp : MNat.le(p, total) = MNat.le_trans(p, Nat.add(p, nn), total, MNat.le_add_right(p, nn), hpn)
  +hleft : MNat.le(nn, left) = B.le_sub_of_add_le(p, nn, total, hpn)
  +hpc : MNat.le(Nat.add(p, nn), TB.cap(d)) = MNat.le_trans(Nat.add(p, nn), total, TB.cap(d), hpn, htc)
  -rhs : Bits.Reader & Maybe<&2, U32> = (Bits.Reader{a, total, Nat.sub(total, Nat.add(p, nn)), Some{False{}}}, Some{bits_at(t, p, n)})
  %Equal.sym(Nat, Bits.read.left(last, False{}, left), left, left_lsb(last, left, hl)) : {Bits.read.if(Nat.is_le(nn, Nat.min(32n, _)), False{}, a, total, _, n, left, last) == rhs : Bits.Reader & Maybe<&2, U32>}
  %Equal.sym(Bool, Nat.is_le(nn, Nat.min(32n, left)), True{}, MNat.le_min_of_le_of_le(nn, 32n, left, hn, hleft)) : {Bits.read.if(_, False{}, a, total, left, n, left, last) == rhs : Bits.Reader & Maybe<&2, U32>}
  %Equal.sym(Nat, Nat.sub(total, left), p, MNat.sub_sub_self(total, p, hp)) : {Bits.read.got(False{}, total, left, n, Bits.win(False{}, a, _)) == rhs : Bits.Reader & Maybe<&2, U32>}
  %Equal.sym(Array<U32> & U32, Bits.win(False{}, a, p), (a, w), win_eq(t, p)) : {Bits.read.got(False{}, total, left, n, _) == rhs : Bits.Reader & Maybe<&2, U32>}
  %MNat.sub_sub(total, p, nn) : {(Bits.Reader{a, total, Nat.sub(left, nn), Some{False{}}}, Some{Bits.field(False{}, n, w)}) == (Bits.Reader{a, total, _, Some{False{}}}, Some{bits_at(t, p, n)}) : Bits.Reader & Maybe<&2, U32>}
  %Equal.sym(U32, Bits.field(False{}, n, w), B.u32of(B.tk(nn, B.ub(w))), B.field(n, w)) : {(Bits.Reader{a, total, Nat.sub(left, nn), Some{False{}}}, Some{_}) == (Bits.Reader{a, total, Nat.sub(left, nn), Some{False{}}}, Some{bits_at(t, p, n)}) : Bits.Reader & Maybe<&2, U32>}
  %Equal.sym(List<&2, Bool>, B.tk(nn, B.ub(w)), B.tk(nn, B.dp(p, TB.tb(t))), win_bits(d, t, p, n, hb, hd, hn, hpc)) : {(Bits.Reader{a, total, Nat.sub(left, nn), Some{False{}}}, Some{B.u32of(_)}) == (Bits.Reader{a, total, Nat.sub(left, nn), Some{False{}}}, Some{bits_at(t, p, n)}) : Bits.Reader & Maybe<&2, U32>}
  {==}

def br(+t: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>) -> Z.Br:
  Z.Br{rd(t, total, p, last), False{}}

# br.take of n bits inside the stream.
def br_take(+d: Nat, +t: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +n: U32, hl: LsbLast(last), +hb: TB.Bal(d, t), +hd: MNat.lt(d, 31n), +hn: MNat.le(U32.to_nat(n), 32n), +hpn: MNat.le(Nat.add(p, U32.to_nat(n)), total), +htc: MNat.le(total, TB.cap(d))) -> {Z.br.take(br(t, total, p, last), n) == (br(t, total, Nat.add(p, U32.to_nat(n)), Some{False{}}), bits_at(t, p, n)) : Z.Br & U32}:
  %Equal.sym(Bits.Reader & Maybe<&2, U32>, Bits.Reader.lsb(rd(t, total, p, last), n), (rd(t, total, Nat.add(p, U32.to_nat(n)), Some{False{}}), Some{bits_at(t, p, n)}), rd_lsb(d, t, total, p, last, n, hl, hb, hd, hn, hpn, htc)) : {Z.br.got(False{}, _) == (br(t, total, Nat.add(p, U32.to_nat(n)), Some{False{}}), bits_at(t, p, n)) : Z.Br & U32}
  {==}
