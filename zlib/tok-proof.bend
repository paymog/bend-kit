# inflate's symbol loop on the bit stream: each token's bits decode to the token.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./reader-proof.bend as R
import ./huff-proof.bend as H
import ./sym-proof.bend as S
import ./zlib.bend as Z
import ../lemmas/array.bend as Tree
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- the stream ahead of the reader

# At bit p the stream starts with xs, and xs ends inside the input.
def View(+tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +xs: List<&2, Bool>) -> Data:
  +Sigma<+Sigma<List<&2, Bool>, rest => {B.dp(p, TB.tb(tb)) == B.app(xs, rest) : List<&2, Bool>}>, _ => MNat.le(Nat.add(p, B.len(xs)), total)>

def len_field(+n: U32, +v: U32, +hn: MNat.le(U32.to_nat(n), 32n)) -> {B.len(B.tk(U32.to_nat(n), B.ub(v))) == U32.to_nat(n) : Nat}:
  B.len_tk(U32.to_nat(n), B.ub(v), (%Equal.sym(Nat, B.len(B.ub(v)), 32n, B.len_ub(v)) : MNat.le(U32.to_nat(n), _); hn))

# The first k bits ahead, where xs starts with a k-bit piece f.
def view_head(+tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +f: List<&2, Bool>, +xs: List<&2, Bool>, +k: Nat, +ek: {B.len(f) == k : Nat}, v: View(tb, total, p, B.app(f, xs))) -> {B.tk(k, B.dp(p, TB.tb(tb))) == f : List<&2, Bool>}:
  match v:
    case Tuple{Tuple{+rest, +e}, h}:
      %Equal.sym(List<&2, Bool>, B.dp(p, TB.tb(tb)), B.app(B.app(f, xs), rest), e) : {B.tk(k, _) == f : List<&2, Bool>}
      %ek : {B.tk(_, B.app(B.app(f, xs), rest)) == f : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.app(B.app(f, xs), rest), B.app(f, B.app(xs, rest)), B.app_assoc(f, xs, rest)) : {B.tk(B.len(f), _) == f : List<&2, Bool>}
      B.tk_len(f, B.app(xs, rest))

# Past a k-bit piece f the stream holds the rest.
def view_skip(+tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +f: List<&2, Bool>, +xs: List<&2, Bool>, +k: Nat, +ek: {B.len(f) == k : Nat}, v: View(tb, total, p, B.app(f, xs))) -> View(tb, total, Nat.add(p, k), xs):
  match v:
    case Tuple{Tuple{+rest, +e}, h}:
      +X = TB.tb(tb)
      +e2 : {B.dp(Nat.add(p, k), X) == B.app(xs, rest) : List<&2, Bool>} = (
        %Equal.sym(List<&2, Bool>, B.dp(Nat.add(p, k), X), B.dp(k, B.dp(p, X)), R.dp_add(p, k, X)) : {_ == B.app(xs, rest) : List<&2, Bool>}
        %Equal.sym(List<&2, Bool>, B.dp(p, X), B.app(B.app(f, xs), rest), e) : {B.dp(k, _) == B.app(xs, rest) : List<&2, Bool>}
        %ek : {B.dp(_, B.app(B.app(f, xs), rest)) == B.app(xs, rest) : List<&2, Bool>}
        %Equal.sym(List<&2, Bool>, B.app(B.app(f, xs), rest), B.app(f, B.app(xs, rest)), B.app_assoc(f, xs, rest)) : {B.dp(B.len(f), _) == B.app(xs, rest) : List<&2, Bool>}
        B.dp_len(f, B.app(xs, rest)))
      +h2 : MNat.le(Nat.add(Nat.add(p, k), B.len(xs)), total) = (
        %Equal.sym(Nat, Nat.add(Nat.add(p, k), B.len(xs)), Nat.add(p, Nat.add(k, B.len(xs))), MNat.add_assoc(p, k, B.len(xs))) : MNat.le(_, total)
        %ek : MNat.le(Nat.add(p, Nat.add(_, B.len(xs))), total)
        %B.len_app(f, xs) : MNat.le(Nat.add(p, _), total)
        h)
      ((rest, e2), h2)

def view_bound(+tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +xs: List<&2, Bool>, v: View(tb, total, p, xs)) -> MNat.le(Nat.add(p, B.len(xs)), total):
  match v:
    case Tuple{r, h}:
      h

# ---- reads through the view

def field(+n: U32, +v: U32) -> List<&2, Bool>:
  B.tk(U32.to_nat(n), B.ub(v))

def code(+ta: Tree.Tree<U32>, +s: U32) -> List<&2, Bool>:
  field(H.code_l(Tree.read(U32, ta, s)), H.code_c(Tree.read(U32, ta, s)))

def le_app_left(+f: List<&2, Bool>, +xs: List<&2, Bool>, +k: Nat, +ek: {B.len(f) == k : Nat}, +p: Nat, +total: Nat, h: MNat.le(Nat.add(p, B.len(B.app(f, xs))), total)) -> MNat.le(Nat.add(p, k), total):
  %ek : MNat.le(Nat.add(p, _), total)
  MNat.le_trans(Nat.add(p, B.len(f)), Nat.add(p, B.len(B.app(f, xs))), total, MNat.add_le_add_left(B.len(f), B.len(B.app(f, xs)), p, (%Equal.sym(Nat, B.len(B.app(f, xs)), Nat.add(B.len(f), B.len(xs)), B.len_app(f, xs)) : MNat.le(B.len(f), _); MNat.le_add_right(B.len(f), B.len(xs)))), h)

# br.take of an n-bit field v ahead.
def take_v(+d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +n: U32, +v: U32, +xs: List<&2, Bool>, hl: R.LsbLast(last), +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +hn: MNat.le(U32.to_nat(n), 32n), +htc: MNat.le(total, TB.cap(d)), +vw: View(tb, total, p, B.app(field(n, v), xs))) -> {Z.br.take(R.br(tb, total, p, last), n) == (R.br(tb, total, Nat.add(p, U32.to_nat(n)), Some{False{}}), B.u32of(field(n, v))) : Z.Br & U32}:
  +en = len_field(n, v, hn)
  +hpn = le_app_left(field(n, v), xs, U32.to_nat(n), en, p, total, view_bound(tb, total, p, B.app(field(n, v), xs), vw))
  %Equal.sym(Z.Br & U32, Z.br.take(R.br(tb, total, p, last), n), (R.br(tb, total, Nat.add(p, U32.to_nat(n)), Some{False{}}), R.bits_at(tb, p, n)), R.br_take(d, tb, total, p, last, n, hl, hb, hd, hn, hpn, htc)) : {_ == (R.br(tb, total, Nat.add(p, U32.to_nat(n)), Some{False{}}), B.u32of(field(n, v))) : Z.Br & U32}
  %Equal.sym(List<&2, Bool>, B.tk(U32.to_nat(n), B.dp(p, TB.tb(tb))), field(n, v), view_head(tb, total, p, field(n, v), xs, U32.to_nat(n), en, vw)) : {(R.br(tb, total, Nat.add(p, U32.to_nat(n)), Some{False{}}), B.u32of(_)) == (R.br(tb, total, Nat.add(p, U32.to_nat(n)), Some{False{}}), B.u32of(field(n, v))) : Z.Br & U32}
  {==}

# br.sym of symbol s's code ahead, on a checked table.
def sym_v(+d: Nat, +max: U32, +tt: Tree.Tree<U32>, +ts: Tree.Tree<U32>, +ta: Tree.Tree<U32>, +count: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +s: U32, +xs: List<&2, Bool>, hl: R.LsbLast(last), +htab: {H.tab_b(count, U32.is_le(max, 16), tt, ts, max, ta, 0) == True{} : Bool}, +hs: MNat.lt(U32.to_nat(s), count), +hnz: {U32.is_ne(H.code_l(Tree.read(U32, ta, s)), 0) == True{} : Bool}, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: View(tb, total, p, B.app(code(ta, s), xs))) -> {Z.br.sym(H.hf(max, tt, ts), R.br(tb, total, p, last)) == (H.hf(max, tt, ts), R.br(tb, total, Nat.add(p, U32.to_nat(H.code_l(Tree.read(U32, ta, s)))), Some{False{}}), s) : Bits.Huff & Z.Br & U32}:
  +l = H.code_l(Tree.read(U32, ta, s))
  +en = len_field(l, H.code_c(Tree.read(U32, ta, s)), S.code_l_le(Tree.read(U32, ta, s)))
  S.br_sym(d, max, tt, ts, ta, count, tb, total, p, last, s, hl, htab, hs, hnz, hb, hd, view_head(tb, total, p, code(ta, s), xs, U32.to_nat(l), en, vw), le_app_left(code(ta, s), xs, U32.to_nat(l), en, p, total, view_bound(tb, total, p, B.app(code(ta, s), xs), vw)), htc)

# ---- one symbol of the loop

def lit_step(+f: Nat, +d: Nat, +maxL: U32, +ttL: Tree.Tree<U32>, +tsL: Tree.Tree<U32>, +taL: Tree.Tree<U32>, -HD: Bits.Huff, -x: Z.Out, +lb: Bool, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +s: U32, +xs: List<&2, Bool>, hl: R.LsbLast(last), +htab: {H.tab_b(286n, U32.is_le(maxL, 16), ttL, tsL, maxL, taL, 0) == True{} : Bool}, +hs: MNat.lt(U32.to_nat(s), 286n), +hnz: {U32.is_ne(H.code_l(Tree.read(U32, taL, s)), 0) == True{} : Bool}, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: View(tb, total, p, B.app(code(taL, s), xs)), +elit: {U32.is_lt(s, 256) == True{} : Bool}) -> {Z.inf.go(1n+f, Z.Is{R.br(tb, total, p, last), x, Z.MoCodes{H.hf(maxL, ttL, tsL), HD}, lb}) == Z.inf.go(f, Z.Is{R.br(tb, total, Nat.add(p, U32.to_nat(H.code_l(Tree.read(U32, taL, s)))), Some{False{}}), Z.out.put(Z.out.room(x, 1), s), Z.MoCodes{H.hf(maxL, ttL, tsL), HD}, lb}) : Z.Is}:
  +p1 = Nat.add(p, U32.to_nat(H.code_l(Tree.read(U32, taL, s))))
  -rhs : Z.Is = Z.inf.go(f, Z.Is{R.br(tb, total, p1, Some{False{}}), Z.out.put(Z.out.room(x, 1), s), Z.MoCodes{H.hf(maxL, ttL, tsL), HD}, lb})
  %Equal.sym(Bits.Huff & Z.Br & U32, Z.br.sym(H.hf(maxL, ttL, tsL), R.br(tb, total, p, last)), (H.hf(maxL, ttL, tsL), R.br(tb, total, p1, Some{False{}}), s), sym_v(d, maxL, ttL, tsL, taL, 286n, tb, total, p, last, s, xs, hl, htab, hs, hnz, hb, hd, htc, vw)) : {Z.inf.go(f, Z.inf.sym(_, HD, x, lb)) == rhs : Z.Is}
  %Equal.sym(Bool, U32.is_lt(s, 256), True{}, elit) : {Z.inf.go(f, Z.inf.lit(_, H.hf(maxL, ttL, tsL), HD, R.br(tb, total, p1, Some{False{}}), s, x, lb)) == rhs : Z.Is}
  {==}

# End of block: the next block, or done.
def eob_step(+f: Nat, +d: Nat, +maxL: U32, +ttL: Tree.Tree<U32>, +tsL: Tree.Tree<U32>, +taL: Tree.Tree<U32>, -HD: Bits.Huff, -x: Z.Out, +lb: Bool, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +xs: List<&2, Bool>, hl: R.LsbLast(last), +htab: {H.tab_b(286n, U32.is_le(maxL, 16), ttL, tsL, maxL, taL, 0) == True{} : Bool}, +hnz: {U32.is_ne(H.code_l(Tree.read(U32, taL, 256)), 0) == True{} : Bool}, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: View(tb, total, p, B.app(code(taL, 256), xs))) -> {Z.inf.go(1n+f, Z.Is{R.br(tb, total, p, last), x, Z.MoCodes{H.hf(maxL, ttL, tsL), HD}, lb}) == Z.inf.go(f, Z.Is{R.br(tb, total, Nat.add(p, U32.to_nat(H.code_l(Tree.read(U32, taL, 256)))), Some{False{}}), x, Z.inf.next(lb), lb}) : Z.Is}:
  +p1 = Nat.add(p, U32.to_nat(H.code_l(Tree.read(U32, taL, 256))))
  -rhs : Z.Is = Z.inf.go(f, Z.Is{R.br(tb, total, p1, Some{False{}}), x, Z.inf.next(lb), lb})
  %Equal.sym(Bits.Huff & Z.Br & U32, Z.br.sym(H.hf(maxL, ttL, tsL), R.br(tb, total, p, last)), (H.hf(maxL, ttL, tsL), R.br(tb, total, p1, Some{False{}}), 256), sym_v(d, maxL, ttL, tsL, taL, 286n, tb, total, p, last, 256, xs, hl, htab, {==}, hnz, hb, hd, htc, vw)) : {Z.inf.go(f, Z.inf.sym(_, HD, x, lb)) == rhs : Z.Is}
  {==}

# A length/distance pair: the length code, its extra bits, the distance code, its extra bits.
def cbits(+taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +ls: U32, +le: U32, +lv: U32, +ds: U32, +de: U32, +dv: U32, +xs: List<&2, Bool>) -> List<&2, Bool>:
  B.app(code(taL, ls), B.app(field(le, lv), B.app(code(taD, ds), B.app(field(de, dv), xs))))

def copy_step(+f: Nat, +d: Nat, +maxL: U32, +ttL: Tree.Tree<U32>, +tsL: Tree.Tree<U32>, +taL: Tree.Tree<U32>, +maxD: U32, +ttD: Tree.Tree<U32>, +tsD: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +t: Tree.Tree<U32>, +dep: U32, +n: U32, +lb: Bool, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +ls: U32, +le: U32, +lv: U32, +ds: U32, +de: U32, +dv: U32, +xs: List<&2, Bool>, hl: R.LsbLast(last), +htabL: {H.tab_b(286n, U32.is_le(maxL, 16), ttL, tsL, maxL, taL, 0) == True{} : Bool}, +htabD: {H.tab_b(30n, U32.is_le(maxD, 16), ttD, tsD, maxD, taD, 0) == True{} : Bool}, +hls: MNat.lt(U32.to_nat(ls), 286n), +hds: MNat.lt(U32.to_nat(ds), 30n), +hnzL: {U32.is_ne(H.code_l(Tree.read(U32, taL, ls)), 0) == True{} : Bool}, +hnzD: {U32.is_ne(H.code_l(Tree.read(U32, taD, ds)), 0) == True{} : Bool}, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: View(tb, total, p, cbits(taL, taD, ls, le, lv, ds, de, dv, xs)), +e1: {U32.is_lt(ls, 256) == False{} : Bool}, +e2: {U32.is_eq(ls, 256) == False{} : Bool}, +e3: {U32.is_le(ls, 285) == True{} : Bool}, +ele: {Z.nth(Z.len.extra(), (ls - 257 : U32)) == le : U32}, +hle: MNat.le(U32.to_nat(le), 32n), +elv: {B.u32of(field(le, lv)) == lv : U32}, +e4: {U32.is_lt(ds, 30) == True{} : Bool}, +ede: {Z.nth(Z.dist.extra(), ds) == de : U32}, +hde: MNat.le(U32.to_nat(de), 32n), +edv: {B.u32of(field(de, dv)) == dv : U32}, +efar: {U32.is_le((Z.nth(Z.dist.base(), ds) + dv : U32), n) == True{} : Bool}) -> {Z.inf.go(1n+f, Z.Is{R.br(tb, total, p, last), Z.Out{Tree.reify(U32, t), dep, n}, Z.MoCodes{H.hf(maxL, ttL, tsL), H.hf(maxD, ttD, tsD)}, lb}) == Z.inf.go(f, Z.Is{R.br(tb, total, Nat.add(Nat.add(Nat.add(Nat.add(p, U32.to_nat(H.code_l(Tree.read(U32, taL, ls)))), U32.to_nat(le)), U32.to_nat(H.code_l(Tree.read(U32, taD, ds)))), U32.to_nat(de)), Some{False{}}), Z.cp.match(U32.is_le((Z.nth(Z.len.base(), (ls - 257 : U32)) + lv : U32), (Z.nth(Z.dist.base(), ds) + dv : U32)), (Z.nth(Z.len.base(), (ls - 257 : U32)) + lv : U32), (Z.nth(Z.dist.base(), ds) + dv : U32), Z.out.room(Z.Out{Tree.reify(U32, t), dep, n}, (Z.nth(Z.len.base(), (ls - 257 : U32)) + lv : U32))), Z.MoCodes{H.hf(maxL, ttL, tsL), H.hf(maxD, ttD, tsD)}, lb}) : Z.Is}:
  +i = (ls - 257 : U32)
  +LEN = (Z.nth(Z.len.base(), i) + lv : U32)
  +DIST = (Z.nth(Z.dist.base(), ds) + dv : U32)
  +lL = U32.to_nat(H.code_l(Tree.read(U32, taL, ls)))
  +lD = U32.to_nat(H.code_l(Tree.read(U32, taD, ds)))
  +p1 = Nat.add(p, lL)
  +p2 = Nat.add(p1, U32.to_nat(le))
  +p3 = Nat.add(p2, lD)
  +p4 = Nat.add(p3, U32.to_nat(de))
  -F : Z.Out = Z.Out{Tree.reify(U32, t), dep, n}
  -HL : Bits.Huff = H.hf(maxL, ttL, tsL)
  -HD : Bits.Huff = H.hf(maxD, ttD, tsD)
  +r1 = B.app(field(le, lv), B.app(code(taD, ds), B.app(field(de, dv), xs)))
  +r2 = B.app(code(taD, ds), B.app(field(de, dv), xs))
  +r3 = B.app(field(de, dv), xs)
  +enL = len_field(H.code_l(Tree.read(U32, taL, ls)), H.code_c(Tree.read(U32, taL, ls)), S.code_l_le(Tree.read(U32, taL, ls)))
  +enD = len_field(H.code_l(Tree.read(U32, taD, ds)), H.code_c(Tree.read(U32, taD, ds)), S.code_l_le(Tree.read(U32, taD, ds)))
  +v1 = view_skip(tb, total, p, code(taL, ls), r1, lL, enL, vw)
  +v2 = view_skip(tb, total, p1, field(le, lv), r2, U32.to_nat(le), len_field(le, lv, hle), v1)
  +v3 = view_skip(tb, total, p2, code(taD, ds), r3, lD, enD, v2)
  -rhs : Z.Is = Z.inf.go(f, Z.Is{R.br(tb, total, p4, Some{False{}}), Z.cp.match(U32.is_le(LEN, DIST), LEN, DIST, Z.out.room(F, LEN)), Z.MoCodes{HL, HD}, lb})
  %Equal.sym(Bits.Huff & Z.Br & U32, Z.br.sym(HL, R.br(tb, total, p, last)), (HL, R.br(tb, total, p1, Some{False{}}), ls), sym_v(d, maxL, ttL, tsL, taL, 286n, tb, total, p, last, ls, r1, hl, htabL, hls, hnzL, hb, hd, htc, vw)) : {Z.inf.go(f, Z.inf.sym(_, HD, F, lb)) == rhs : Z.Is}
  %Equal.sym(Bool, U32.is_lt(ls, 256), False{}, e1) : {Z.inf.go(f, Z.inf.lit(_, HL, HD, R.br(tb, total, p1, Some{False{}}), ls, F, lb)) == rhs : Z.Is}
  %Equal.sym(Bool, U32.is_eq(ls, 256), False{}, e2) : {Z.inf.go(f, Z.inf.end(_, HL, HD, R.br(tb, total, p1, Some{False{}}), ls, F, lb)) == rhs : Z.Is}
  %Equal.sym(Bool, U32.is_le(ls, 285), True{}, e3) : {Z.inf.go(f, Z.inf.ls(_, HL, HD, R.br(tb, total, p1, Some{False{}}), ls, F, lb)) == rhs : Z.Is}
  %Equal.sym(U32, Z.nth(Z.len.extra(), i), le, ele) : {Z.inf.go(f, Z.inf.lx(Z.br.take(R.br(tb, total, p1, Some{False{}}), _), Z.nth(Z.len.base(), i), HL, HD, F, lb)) == rhs : Z.Is}
  %Equal.sym(Z.Br & U32, Z.br.take(R.br(tb, total, p1, Some{False{}}), le), (R.br(tb, total, p2, Some{False{}}), B.u32of(field(le, lv))), take_v(d, tb, total, p1, Some{False{}}, le, lv, r2, Unit{}, hb, hd, hle, htc, v1)) : {Z.inf.go(f, Z.inf.lx(_, Z.nth(Z.len.base(), i), HL, HD, F, lb)) == rhs : Z.Is}
  %Equal.sym(U32, B.u32of(field(le, lv)), lv, elv) : {Z.inf.go(f, Z.inf.lx((R.br(tb, total, p2, Some{False{}}), _), Z.nth(Z.len.base(), i), HL, HD, F, lb)) == rhs : Z.Is}
  %Equal.sym(Bits.Huff & Z.Br & U32, Z.br.sym(HD, R.br(tb, total, p2, Some{False{}})), (HD, R.br(tb, total, p3, Some{False{}}), ds), sym_v(d, maxD, ttD, tsD, taD, 30n, tb, total, p2, Some{False{}}, ds, r3, Unit{}, htabD, hds, hnzD, hb, hd, htc, v2)) : {Z.inf.go(f, Z.inf.d(_, LEN, HL, F, lb)) == rhs : Z.Is}
  %Equal.sym(Bool, U32.is_lt(ds, 30), True{}, e4) : {Z.inf.go(f, Z.inf.ds(_, HL, HD, R.br(tb, total, p3, Some{False{}}), ds, LEN, F, lb)) == rhs : Z.Is}
  %Equal.sym(U32, Z.nth(Z.dist.extra(), ds), de, ede) : {Z.inf.go(f, Z.inf.dx(Z.br.take(R.br(tb, total, p3, Some{False{}}), _), Z.nth(Z.dist.base(), ds), LEN, HL, HD, F, lb)) == rhs : Z.Is}
  %Equal.sym(Z.Br & U32, Z.br.take(R.br(tb, total, p3, Some{False{}}), de), (R.br(tb, total, p4, Some{False{}}), B.u32of(field(de, dv))), take_v(d, tb, total, p3, Some{False{}}, de, dv, xs, Unit{}, hb, hd, hde, htc, v3)) : {Z.inf.go(f, Z.inf.dx(_, Z.nth(Z.dist.base(), ds), LEN, HL, HD, F, lb)) == rhs : Z.Is}
  %Equal.sym(U32, B.u32of(field(de, dv)), dv, edv) : {Z.inf.go(f, Z.inf.dx((R.br(tb, total, p4, Some{False{}}), _), Z.nth(Z.dist.base(), ds), LEN, HL, HD, F, lb)) == rhs : Z.Is}
  %Equal.sym(Bool, U32.is_le(DIST, n), True{}, efar) : {Z.inf.go(f, Z.inf.far(_, HL, HD, R.br(tb, total, p4, Some{False{}}), LEN, DIST, F, lb)) == rhs : Z.Is}
  {==}

def copy_view(+tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +ls: U32, +le: U32, +lv: U32, +ds: U32, +de: U32, +dv: U32, +xs: List<&2, Bool>, +hle: MNat.le(U32.to_nat(le), 32n), +hde: MNat.le(U32.to_nat(de), 32n), +vw: View(tb, total, p, cbits(taL, taD, ls, le, lv, ds, de, dv, xs))) -> View(tb, total, Nat.add(Nat.add(Nat.add(Nat.add(p, U32.to_nat(H.code_l(Tree.read(U32, taL, ls)))), U32.to_nat(le)), U32.to_nat(H.code_l(Tree.read(U32, taD, ds)))), U32.to_nat(de)), xs):
  +lL = U32.to_nat(H.code_l(Tree.read(U32, taL, ls)))
  +lD = U32.to_nat(H.code_l(Tree.read(U32, taD, ds)))
  +p1 = Nat.add(p, lL)
  +p2 = Nat.add(p1, U32.to_nat(le))
  +p3 = Nat.add(p2, lD)
  +enL = len_field(H.code_l(Tree.read(U32, taL, ls)), H.code_c(Tree.read(U32, taL, ls)), S.code_l_le(Tree.read(U32, taL, ls)))
  +enD = len_field(H.code_l(Tree.read(U32, taD, ds)), H.code_c(Tree.read(U32, taD, ds)), S.code_l_le(Tree.read(U32, taD, ds)))
  +v1 = view_skip(tb, total, p, code(taL, ls), B.app(field(le, lv), B.app(code(taD, ds), B.app(field(de, dv), xs))), lL, enL, vw)
  +v2 = view_skip(tb, total, p1, field(le, lv), B.app(code(taD, ds), B.app(field(de, dv), xs)), U32.to_nat(le), len_field(le, lv, hle), v1)
  +v3 = view_skip(tb, total, p2, code(taD, ds), B.app(field(de, dv), xs), lD, enD, v2)
  view_skip(tb, total, p3, field(de, dv), xs, U32.to_nat(de), len_field(de, dv, hde), v3)
