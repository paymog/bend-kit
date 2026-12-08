# A dynamic block's header on the bit stream: inflate reads back the code lengths deflate's check simulated.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./reader-proof.bend as R
import ./huff-proof.bend as H
import ./sym-proof.bend as S
import ./tok-proof.bend as T
import ./loop-proof.bend as L
import ./zlib.bend as Z
import ./encode.bend as Encode
import ../lemmas/array.bend as Tree
import ../bytes/canonical-model.bend as BM
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-mathlib@0.8.0.0/list.bend as MList

# ---- the header's bits

# The code-length code lengths, three bits each, in the order the stream sends them; then r.
def obits(xs: List<&2, U32>, +r: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      r
    case Con{+o, t}:
      B.app(T.field(3, o), obits(t, r))

def opos(xs: List<&2, U32>, +p: Nat) -> Nat:
  match xs:
    case Nil{}:
      p
    case Con{o, t}:
      opos(t, Nat.add(p, 3n))

# Each run: its symbol's code, then its extra bits; then r.
def rbits(rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +r: List<&2, Bool>) -> List<&2, Bool>:
  match rs:
    case Nil{}:
      r
    case Con{Encode.Run{+s, +b, +v}, t}:
      B.app(T.code(taC, s), B.app(T.field(b, v), rbits(t, taC, r)))

# ---- the code-length code lengths

def mask3_eq(+o: U32) -> {B.u32of(T.field(3, o)) == (o .&. Bits.mask(3) : U32) : U32}:
  Equal.sym(U32, Bits.field(False{}, 3, o), B.u32of(T.field(3, o)), B.field(3, o))

# cl.read takes one three-bit field per entry and pushes it.
def cl_read(xs: List<&2, U32>, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +acc: List<&2, U32>, +rest: List<&2, Bool>, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, obits(xs, rest))) -> {Z.cl.read(List.length(&2, U32, xs), (R.br(tb, total, p, Some{False{}}), acc)) == (R.br(tb, total, opos(xs, p), Some{False{}}), List.reverse.go(&2, U32, Z.dc.mask3(xs), acc)) : Z.Br & List<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+o, +t}:
      +f = T.field(3, o)
      +v1 = T.view_skip(tb, total, p, f, obits(t, rest), 3n, T.len_field(3, o, {==}), vw)
      +p1 = Nat.add(p, 3n)
      +ih = cl_read(t, d, tb, total, p1, Con{(o .&. Bits.mask(3) : U32), acc}, rest, hb, hd, htc, v1)
      %Equal.sym(Z.Br & U32, Z.br.take(R.br(tb, total, p, Some{False{}}), 3), (R.br(tb, total, p1, Some{False{}}), B.u32of(f)), T.take_v(d, tb, total, p, Some{False{}}, 3, o, obits(t, rest), Unit{}, hb, hd, {==}, htc, vw)) : {Z.cl.read(List.length(&2, U32, t), Z.cl.push(_, acc)) == (R.br(tb, total, opos(t, p1), Some{False{}}), List.reverse.go(&2, U32, Z.dc.mask3(t), Con{(o .&. Bits.mask(3) : U32), acc})) : Z.Br & List<&2, U32>}
      %Equal.sym(U32, B.u32of(f), (o .&. Bits.mask(3) : U32), mask3_eq(o)) : {Z.cl.read(List.length(&2, U32, t), (R.br(tb, total, p1, Some{False{}}), Con{_, acc})) == (R.br(tb, total, opos(t, p1), Some{False{}}), List.reverse.go(&2, U32, Z.dc.mask3(t), Con{(o .&. Bits.mask(3) : U32), acc})) : Z.Br & List<&2, U32>}
      ih

# ---- one run of code lengths: cd.step against deflate's simulation rm

def some_rm(m: Maybe<&2, Z.Rm>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{r}:
      True{}

# The decoder state rm stands for: the same lengths, count, and last length, or a failure.
def cd_of(hh: Bits.Huff, b: Z.Br, m: Maybe<&2, Z.Rm>) -> Z.Cd:
  match m:
    case None{}:
      Z.Cd{hh, b, Nil{}, 0, 0, True{}}
    case Some{Z.Rm{acc, n, prev}}:
      Z.Cd{hh, b, acc, n, prev, False{}}

def no_rm(-T: Type, e: {some_rm(None{}) == True{} : Bool}) -> T:
  Empty.absurd(T, H.false_true(e))

def u32_eq_of(+a: U32, +b: U32, e: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  H.u32_eq(a, b, (%Lemmas.u32_is_eq_nat(a, b) : {_ == True{} : Bool}; e))

def fill_c(c: Bool, -hh: Bits.Huff, -b: Z.Br, +acc: List<&2, U32>, +n: U32, +v: U32, +cnt: U32, hs: {some_rm(Z.rm.fill(c, acc, n, v, cnt)) == True{} : Bool}) -> {Z.cd.fill(c, hh, b, acc, n, v, cnt) == cd_of(hh, b, Z.rm.fill(c, acc, n, v, cnt)) : Z.Cd}:
  match c:
    case True{}:
      no_rm({Z.cd.fill(True{}, hh, b, acc, n, v, cnt) == cd_of(hh, b, Z.rm.fill(True{}, acc, n, v, cnt)) : Z.Cd}, hs)
    case False{}:
      {==}

# A repeat run: kk extra bits, then base plus their value copies of v.
def rep_k(-hh: Bits.Huff, +kk: U32, +base: U32, +v: U32, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p1: Nat, +value: U32, +acc: List<&2, U32>, +n: U32, +tot: U32, +rest: List<&2, Bool>, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +hk: MNat.le(U32.to_nat(kk), 32n), +vw: T.View(tb, total, p1, B.app(T.field(kk, value), rest)), hs: {some_rm(Z.rm.rep(True{}, (value .&. Bits.mask(kk) : U32), v, base, acc, n, tot)) == True{} : Bool}) -> {Z.cd.rep(hh, Z.br.take(R.br(tb, total, p1, Some{False{}}), kk), v, base, acc, n, tot) == cd_of(hh, R.br(tb, total, Nat.add(p1, U32.to_nat(kk)), Some{False{}}), Z.rm.rep(True{}, (value .&. Bits.mask(kk) : U32), v, base, acc, n, tot)) : Z.Cd}:
  +e = (value .&. Bits.mask(kk) : U32)
  -b2 : Z.Br = R.br(tb, total, Nat.add(p1, U32.to_nat(kk)), Some{False{}})
  -rhs : Z.Cd = cd_of(hh, b2, Z.rm.rep(True{}, e, v, base, acc, n, tot))
  %Equal.sym(Z.Br & U32, Z.br.take(R.br(tb, total, p1, Some{False{}}), kk), (b2, B.u32of(T.field(kk, value))), T.take_v(d, tb, total, p1, Some{False{}}, kk, value, rest, Unit{}, hb, hd, hk, htc, vw)) : {Z.cd.rep(hh, _, v, base, acc, n, tot) == rhs : Z.Cd}
  %B.field(kk, value) : {Z.cd.rep(hh, (b2, _), v, base, acc, n, tot) == rhs : Z.Cd}
  fill_c(U32.is_lt(tot, (n + (base + e : U32) : U32)), hh, b2, acc, n, v, (base + e : U32), hs)

def rep_c(c: Bool, -hh: Bits.Huff, +kk: U32, +base: U32, +v: U32, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p1: Nat, +bits: U32, +value: U32, +acc: List<&2, U32>, +n: U32, +tot: U32, +rest: List<&2, Bool>, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +hk: MNat.le(U32.to_nat(kk), 32n), +ec: {U32.is_eq(bits, kk) == c : Bool}, +vw: T.View(tb, total, p1, B.app(T.field(bits, value), rest)), hs: {some_rm(Z.rm.rep(c, (value .&. Bits.mask(kk) : U32), v, base, acc, n, tot)) == True{} : Bool}) -> {Z.cd.rep(hh, Z.br.take(R.br(tb, total, p1, Some{False{}}), kk), v, base, acc, n, tot) == cd_of(hh, R.br(tb, total, Nat.add(p1, U32.to_nat(bits)), Some{False{}}), Z.rm.rep(c, (value .&. Bits.mask(kk) : U32), v, base, acc, n, tot)) : Z.Cd}:
  match c:
    case False{}:
      no_rm({Z.cd.rep(hh, Z.br.take(R.br(tb, total, p1, Some{False{}}), kk), v, base, acc, n, tot) == cd_of(hh, R.br(tb, total, Nat.add(p1, U32.to_nat(bits)), Some{False{}}), Z.rm.rep(False{}, (value .&. Bits.mask(kk) : U32), v, base, acc, n, tot)) : Z.Cd}, hs)
    case True{}:
      +eb : {bits == kk : U32} = u32_eq_of(bits, kk, ec)
      %Equal.sym(U32, bits, kk, eb) : {Z.cd.rep(hh, Z.br.take(R.br(tb, total, p1, Some{False{}}), kk), v, base, acc, n, tot) == cd_of(hh, R.br(tb, total, Nat.add(p1, U32.to_nat(_)), Some{False{}}), Z.rm.rep(True{}, (value .&. Bits.mask(kk) : U32), v, base, acc, n, tot)) : Z.Cd}
      rep_k(hh, kk, base, v, d, tb, total, p1, value, acc, n, tot, rest, hb, hd, htc, hk, (%eb : T.View(tb, total, p1, B.app(T.field(_, value), rest)); vw), hs)

def brf(+tb: Tree.Tree<U32>, +total: Nat, +p: Nat) -> Z.Br:
  R.br(tb, total, p, Some{False{}})

def pe(+p: Nat, +bits: U32) -> Nat:
  Nat.add(p, U32.to_nat(bits))

def z18_c(c: Bool, -hh: Bits.Huff, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p1: Nat, +bits: U32, +value: U32, +acc: List<&2, U32>, +n: U32, +tot: U32, +rest: List<&2, Bool>, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p1, B.app(T.field(bits, value), rest)), hs: {some_rm(Z.rm.z18(c, bits, value, acc, n, tot)) == True{} : Bool}) -> {Z.cd.z18(c, hh, brf(tb, total, p1), acc, n, tot) == cd_of(hh, brf(tb, total, pe(p1, bits)), Z.rm.z18(c, bits, value, acc, n, tot)) : Z.Cd}:
  match c:
    case True{}:
      rep_c(U32.is_eq(bits, 7), hh, 7, 11, 0, d, tb, total, p1, bits, value, acc, n, tot, rest, hb, hd, htc, {==}, {==}, vw, hs)
    case False{}:
      no_rm({Z.cd.z18(False{}, hh, brf(tb, total, p1), acc, n, tot) == cd_of(hh, brf(tb, total, pe(p1, bits)), Z.rm.z18(False{}, bits, value, acc, n, tot)) : Z.Cd}, hs)

def z17_c(c: Bool, -hh: Bits.Huff, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p1: Nat, +s: U32, +bits: U32, +value: U32, +acc: List<&2, U32>, +n: U32, +tot: U32, +rest: List<&2, Bool>, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p1, B.app(T.field(bits, value), rest)), hs: {some_rm(Z.rm.z17(c, s, bits, value, acc, n, tot)) == True{} : Bool}) -> {Z.cd.z17(c, hh, brf(tb, total, p1), acc, n, s, tot) == cd_of(hh, brf(tb, total, pe(p1, bits)), Z.rm.z17(c, s, bits, value, acc, n, tot)) : Z.Cd}:
  match c:
    case True{}:
      rep_c(U32.is_eq(bits, 3), hh, 3, 3, 0, d, tb, total, p1, bits, value, acc, n, tot, rest, hb, hd, htc, {==}, {==}, vw, hs)
    case False{}:
      z18_c(U32.is_eq(s, 18), hh, d, tb, total, p1, bits, value, acc, n, tot, rest, hb, hd, htc, vw, hs)

def prev_c(c: Bool, -hh: Bits.Huff, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p1: Nat, +bits: U32, +value: U32, +acc: List<&2, U32>, +n: U32, +prev: U32, +tot: U32, +rest: List<&2, Bool>, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p1, B.app(T.field(bits, value), rest)), hs: {some_rm(Z.rm.rep(Bool.and(c, U32.is_eq(bits, 2)), (value .&. Bits.mask(2) : U32), prev, 3, acc, n, tot)) == True{} : Bool}) -> {Z.cd.prev(c, hh, brf(tb, total, p1), acc, n, prev, tot) == cd_of(hh, brf(tb, total, pe(p1, bits)), Z.rm.rep(Bool.and(c, U32.is_eq(bits, 2)), (value .&. Bits.mask(2) : U32), prev, 3, acc, n, tot)) : Z.Cd}:
  match c:
    case True{}:
      rep_c(U32.is_eq(bits, 2), hh, 2, 3, prev, d, tb, total, p1, bits, value, acc, n, tot, rest, hb, hd, htc, {==}, {==}, vw, hs)
    case False{}:
      no_rm({Z.cd.prev(False{}, hh, brf(tb, total, p1), acc, n, prev, tot) == cd_of(hh, brf(tb, total, pe(p1, bits)), Z.rm.rep(False{}, (value .&. Bits.mask(2) : U32), prev, 3, acc, n, tot)) : Z.Cd}, hs)

def c16_c(c: Bool, -hh: Bits.Huff, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p1: Nat, +s: U32, +bits: U32, +value: U32, +acc: List<&2, U32>, +n: U32, +prev: U32, +tot: U32, +rest: List<&2, Bool>, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p1, B.app(T.field(bits, value), rest)), hs: {some_rm(Z.rm.c16(c, s, bits, value, acc, n, prev, tot)) == True{} : Bool}) -> {Z.cd.c16(c, hh, brf(tb, total, p1), acc, n, prev, s, tot) == cd_of(hh, brf(tb, total, pe(p1, bits)), Z.rm.c16(c, s, bits, value, acc, n, prev, tot)) : Z.Cd}:
  match c:
    case True{}:
      prev_c(U32.is_lt(0, n), hh, d, tb, total, p1, bits, value, acc, n, prev, tot, rest, hb, hd, htc, vw, hs)
    case False{}:
      z17_c(U32.is_eq(s, 17), hh, d, tb, total, p1, s, bits, value, acc, n, tot, rest, hb, hd, htc, vw, hs)

def keep_c(c: Bool, -hh: Bits.Huff, +tb: Tree.Tree<U32>, +total: Nat, +p1: Nat, +s: U32, +bits: U32, +acc: List<&2, U32>, +n: U32, +ec: {U32.is_eq(bits, 0) == c : Bool}, hs: {some_rm(Z.keep.rm(c, Z.Rm{Con{s, acc}, (n + 1 : U32), s})) == True{} : Bool}) -> {Z.Cd{hh, brf(tb, total, p1), Con{s, acc}, (n + 1 : U32), s, False{}} == cd_of(hh, brf(tb, total, pe(p1, bits)), Z.keep.rm(c, Z.Rm{Con{s, acc}, (n + 1 : U32), s})) : Z.Cd}:
  match c:
    case True{}:
      +eb : {bits == 0 : U32} = u32_eq_of(bits, 0, ec)
      %Equal.sym(U32, bits, 0, eb) : {Z.Cd{hh, brf(tb, total, p1), Con{s, acc}, (n + 1 : U32), s, False{}} == cd_of(hh, brf(tb, total, pe(p1, _)), Z.keep.rm(True{}, Z.Rm{Con{s, acc}, (n + 1 : U32), s})) : Z.Cd}
      %Equal.sym(Nat, Nat.add(p1, 0n), p1, MNat.add_zero(p1)) : {Z.Cd{hh, brf(tb, total, p1), Con{s, acc}, (n + 1 : U32), s, False{}} == Z.Cd{hh, brf(tb, total, _), Con{s, acc}, (n + 1 : U32), s, False{}} : Z.Cd}
      {==}
    case False{}:
      no_rm({Z.Cd{hh, brf(tb, total, p1), Con{s, acc}, (n + 1 : U32), s, False{}} == cd_of(hh, brf(tb, total, pe(p1, bits)), Z.keep.rm(False{}, Z.Rm{Con{s, acc}, (n + 1 : U32), s})) : Z.Cd}, hs)

def lit_c(c: Bool, -hh: Bits.Huff, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p1: Nat, +s: U32, +bits: U32, +value: U32, +acc: List<&2, U32>, +n: U32, +prev: U32, +tot: U32, +rest: List<&2, Bool>, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p1, B.app(T.field(bits, value), rest)), hs: {some_rm(Z.rm.lit(c, s, bits, value, acc, n, prev, tot)) == True{} : Bool}) -> {Z.cd.lit(c, hh, brf(tb, total, p1), acc, n, prev, s, tot) == cd_of(hh, brf(tb, total, pe(p1, bits)), Z.rm.lit(c, s, bits, value, acc, n, prev, tot)) : Z.Cd}:
  match c:
    case True{}:
      keep_c(U32.is_eq(bits, 0), hh, tb, total, p1, s, bits, acc, n, {==}, hs)
    case False{}:
      c16_c(U32.is_eq(s, 16), hh, d, tb, total, p1, s, bits, value, acc, n, prev, tot, rest, hb, hd, htc, vw, hs)

def cl(+ta: Tree.Tree<U32>, +s: U32) -> Nat:
  U32.to_nat(H.code_l(Tree.read(U32, ta, s)))

# One run: the decoder reads its symbol and extra bits and lands where rm does.
def run_eq(+d: Nat, +maxC: U32, +ttC: Tree.Tree<U32>, +tsC: Tree.Tree<U32>, +taC: Tree.Tree<U32>, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +s: U32, +bits: U32, +value: U32, +acc: List<&2, U32>, +n: U32, +prev: U32, +tot: U32, +rest: List<&2, Bool>, +htab: {H.tab_b(19n, U32.is_le(maxC, 16), ttC, tsC, maxC, taC, 0) == True{} : Bool}, +hs19: MNat.lt(U32.to_nat(s), 19n), +hnz: {U32.is_ne(H.code_l(Tree.read(U32, taC, s)), 0) == True{} : Bool}, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, B.app(T.code(taC, s), B.app(T.field(bits, value), rest))), hs: {some_rm(Z.rm.lit(U32.is_lt(s, 16), s, bits, value, acc, n, prev, tot)) == True{} : Bool}) -> {Z.cd.step(False{}, H.hf(maxC, ttC, tsC), brf(tb, total, p), acc, n, prev, False{}, tot) == cd_of(H.hf(maxC, ttC, tsC), brf(tb, total, pe(Nat.add(p, cl(taC, s)), bits)), Z.rm.lit(U32.is_lt(s, 16), s, bits, value, acc, n, prev, tot)) : Z.Cd}:
  -HC : Bits.Huff = H.hf(maxC, ttC, tsC)
  +p1 = Nat.add(p, cl(taC, s))
  +en = T.len_field(H.code_l(Tree.read(U32, taC, s)), H.code_c(Tree.read(U32, taC, s)), S.code_l_le(Tree.read(U32, taC, s)))
  +v1 = T.view_skip(tb, total, p, T.code(taC, s), B.app(T.field(bits, value), rest), cl(taC, s), en, vw)
  -rhs : Z.Cd = cd_of(HC, brf(tb, total, pe(p1, bits)), Z.rm.lit(U32.is_lt(s, 16), s, bits, value, acc, n, prev, tot))
  %Equal.sym(Bits.Huff & Z.Br & U32, Z.br.sym(HC, brf(tb, total, p)), (HC, brf(tb, total, p1), s), T.sym_v(d, maxC, ttC, tsC, taC, 19n, tb, total, p, Some{False{}}, s, B.app(T.field(bits, value), rest), Unit{}, htab, hs19, hnz, hb, hd, htc, vw)) : {Z.cd.sym(_, acc, n, prev, tot) == rhs : Z.Cd}
  lit_c(U32.is_lt(s, 16), HC, d, tb, total, p1, s, bits, value, acc, n, prev, tot, rest, hb, hd, htc, v1, hs)

# What the check tells about each run.
def RunsOk(rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Encode.Run{+s, +bits, v}, t}:
      L.And({U32.is_lt(s, 19) == True{} : Bool}, L.And({U32.is_le(bits, 32) == True{} : Bool}, L.And({U32.is_ne(H.code_l(Tree.read(U32, taC, s)), 0) == True{} : Bool}, RunsOk(t, taC))))

def rpos(rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +p: Nat) -> Nat:
  match rs:
    case Nil{}:
      p
    case Con{Encode.Run{+s, +bits, v}, t}:
      rpos(t, taC, pe(Nat.add(p, cl(taC, s)), bits))

def rm_none(rs: List<&2, Encode.Run>, +tot: U32) -> {Z.rm.go(rs, None{}, tot) == None{} : Maybe<&2, Z.Rm>}:
  match rs:
    case Nil{}:
      {==}
    case Con{r, t}:
      rm_none(t, tot)

def some_go(rs: List<&2, Encode.Run>, m: Maybe<&2, Z.Rm>, +tot: U32, hs: {some_rm(Z.rm.go(rs, m, tot)) == True{} : Bool}) -> {some_rm(m) == True{} : Bool}:
  match m:
    case None{}:
      %rm_none(rs, tot) : {some_rm(_) == True{} : Bool}
      hs
    case Some{r}:
      {==}

def lt_u(+a: U32, +b: U32, e: {U32.is_lt(a, b) == True{} : Bool}) -> MNat.lt(U32.to_nat(a), U32.to_nat(b)):
  %Lemmas.u32_is_lt_nat(a, b) : {_ == True{} : Bool}
  e

def le_u(+a: U32, +b: U32, e: {U32.is_le(a, b) == True{} : Bool}) -> MNat.le(U32.to_nat(a), U32.to_nat(b)):
  %Lemmas.u32_is_le_nat(a, b) : {_ == True{} : Bool}
  e

def stop_c(c: Bool, +d: Nat, +maxC: U32, +ttC: Tree.Tree<U32>, +tsC: Tree.Tree<U32>, +taC: Tree.Tree<U32>, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +s: U32, +bits: U32, +value: U32, +acc: List<&2, U32>, +n: U32, +prev: U32, +tot: U32, +rest: List<&2, Bool>, +htab: {H.tab_b(19n, U32.is_le(maxC, 16), ttC, tsC, maxC, taC, 0) == True{} : Bool}, +hs19: MNat.lt(U32.to_nat(s), 19n), +hnz: {U32.is_ne(H.code_l(Tree.read(U32, taC, s)), 0) == True{} : Bool}, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, B.app(T.code(taC, s), B.app(T.field(bits, value), rest))), hs: {some_rm(Z.rm.at(c, s, bits, value, acc, n, prev, tot)) == True{} : Bool}) -> {Z.cd.step(c, H.hf(maxC, ttC, tsC), brf(tb, total, p), acc, n, prev, False{}, tot) == cd_of(H.hf(maxC, ttC, tsC), brf(tb, total, pe(Nat.add(p, cl(taC, s)), bits)), Z.rm.at(c, s, bits, value, acc, n, prev, tot)) : Z.Cd}:
  match c:
    case True{}:
      no_rm({Z.cd.step(True{}, H.hf(maxC, ttC, tsC), brf(tb, total, p), acc, n, prev, False{}, tot) == cd_of(H.hf(maxC, ttC, tsC), brf(tb, total, pe(Nat.add(p, cl(taC, s)), bits)), Z.rm.at(True{}, s, bits, value, acc, n, prev, tot)) : Z.Cd}, hs)
    case False{}:
      run_eq(d, maxC, ttC, tsC, taC, tb, total, p, s, bits, value, acc, n, prev, tot, rest, htab, hs19, hnz, hb, hd, htc, vw, hs)

# The runs: the decoder takes one loop step per run and ends with the lengths rm computed.
def runs_eq(rs: List<&2, Encode.Run>, m: Maybe<&2, Z.Rm>, +f: Nat, +d: Nat, +maxC: U32, +ttC: Tree.Tree<U32>, +tsC: Tree.Tree<U32>, +taC: Tree.Tree<U32>, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +tot: U32, +rest: List<&2, Bool>, +htab: {H.tab_b(19n, U32.is_le(maxC, 16), ttC, tsC, maxC, taC, 0) == True{} : Bool}, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +hrs: RunsOk(rs, taC), +vw: T.View(tb, total, p, rbits(rs, taC, rest)), +hs: {some_rm(Z.rm.go(rs, m, tot)) == True{} : Bool}) -> {Z.cd.go(Nat.add(List.length(&2, Encode.Run, rs), f), tot, cd_of(H.hf(maxC, ttC, tsC), brf(tb, total, p), m)) == Z.cd.go(f, tot, cd_of(H.hf(maxC, ttC, tsC), brf(tb, total, rpos(rs, taC, p)), Z.rm.go(rs, m, tot))) : Z.Cd}:
  match rs m:
    case Nil{} _:
      {==}
    case Con{r, t} None{}:
      no_rm({Z.cd.go(Nat.add(List.length(&2, Encode.Run, Con{r, t}), f), tot, cd_of(H.hf(maxC, ttC, tsC), brf(tb, total, p), None{})) == Z.cd.go(f, tot, cd_of(H.hf(maxC, ttC, tsC), brf(tb, total, rpos(Con{r, t}, taC, p)), Z.rm.go(Con{r, t}, None{}, tot))) : Z.Cd}, (%rm_none(t, tot) : {some_rm(_) == True{} : Bool}; hs))
    case Con{Encode.Run{+s, +bits, +value}, +t} Some{Z.Rm{+acc, +n, +prev}}:
      match hrs:
        case Tuple{+e19, Tuple{+e32, Tuple{+hnz, +hrt}}}:
          -HC : Bits.Huff = H.hf(maxC, ttC, tsC)
          +m1 = Z.rm.at(U32.is_le(tot, n), s, bits, value, acc, n, prev, tot)
          +p1 = Nat.add(p, cl(taC, s))
          +p2 = pe(p1, bits)
          +en = T.len_field(H.code_l(Tree.read(U32, taC, s)), H.code_c(Tree.read(U32, taC, s)), S.code_l_le(Tree.read(U32, taC, s)))
          +v1 = T.view_skip(tb, total, p, T.code(taC, s), B.app(T.field(bits, value), rbits(t, taC, rest)), cl(taC, s), en, vw)
          +v2 = T.view_skip(tb, total, p1, T.field(bits, value), rbits(t, taC, rest), U32.to_nat(bits), T.len_field(bits, value, le_u(bits, 32, e32)), v1)
          +step = stop_c(U32.is_le(tot, n), d, maxC, ttC, tsC, taC, tb, total, p, s, bits, value, acc, n, prev, tot, rbits(t, taC, rest), htab, lt_u(s, 19, e19), hnz, hb, hd, htc, vw, some_go(t, m1, tot, hs))
          %Equal.sym(Z.Cd, Z.cd.step(U32.is_le(tot, n), HC, brf(tb, total, p), acc, n, prev, False{}, tot), cd_of(HC, brf(tb, total, p2), m1), step) : {Z.cd.go(Nat.add(List.length(&2, Encode.Run, t), f), tot, _) == Z.cd.go(f, tot, cd_of(HC, brf(tb, total, rpos(t, taC, p2)), Z.rm.go(t, m1, tot))) : Z.Cd}
          runs_eq(t, m1, f, d, maxC, ttC, tsC, taC, tb, total, p2, tot, rest, htab, hb, hd, htc, hrt, v2, hs)

# Once all lengths are in, the loop stands still.
def cd_idle(k: Nat, +tot: U32, -hh: Bits.Huff, -b: Z.Br, +acc: List<&2, U32>, +n: U32, +prev: U32, +e: {U32.is_le(tot, n) == True{} : Bool}) -> {Z.cd.go(k, tot, Z.Cd{hh, b, acc, n, prev, False{}}) == Z.Cd{hh, b, acc, n, prev, False{}} : Z.Cd}:
  match k:
    case 0n:
      {==}
    case 1n+f:
      %Equal.sym(Bool, U32.is_le(tot, n), True{}, e) : {Z.cd.go(f, tot, Z.cd.step(Bool.or(False{}, _), hh, b, acc, n, prev, False{}, tot)) == Z.Cd{hh, b, acc, n, prev, False{}} : Z.Cd}
      cd_idle(f, tot, hh, b, acc, n, prev, e)

def le_self(+a: U32) -> {U32.is_le(a, a) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(a, a), Nat.is_le(U32.to_nat(a), U32.to_nat(a)), Lemmas.u32_is_le_nat(a, a)) : {_ == True{} : Bool}
  MNat.le_refl(U32.to_nat(a))

# ---- the whole header

def hbits(+nl: U32, +nd: U32, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +r: List<&2, Bool>) -> List<&2, Bool>:
  B.app(T.field(5, (nl - 257 : U32)), B.app(T.field(5, (nd - 1 : U32)), B.app(T.field(4, (U32.from_nat(List.length(&2, U32, order)) - 4 : U32)), obits(order, rbits(rs, taC, r)))))

def HLIT(+nl: U32) -> U32:
  (((nl - 257 : U32) .&. Bits.mask(5) : U32) + 257 : U32)

def HDIST(+nd: U32) -> U32:
  (((nd - 1 : U32) .&. Bits.mask(5) : U32) + 1 : U32)

def HCLEN(+order: List<&2, U32>) -> U32:
  (((U32.from_nat(List.length(&2, U32, order)) - 4 : U32) .&. Bits.mask(4) : U32) + 4 : U32)

def hpos(+p: Nat) -> Nat:
  Nat.add(Nat.add(Nat.add(p, U32.to_nat(5)), U32.to_nat(5)), U32.to_nat(4))

def ord_view(xs: List<&2, U32>, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +rest: List<&2, Bool>, +vw: T.View(tb, total, p, obits(xs, rest))) -> T.View(tb, total, opos(xs, p), rest):
  match xs:
    case Nil{}:
      vw
    case Con{+o, +t}:
      ord_view(t, tb, total, Nat.add(p, 3n), rest, T.view_skip(tb, total, p, T.field(3, o), obits(t, rest), 3n, T.len_field(3, o, {==}), vw))


# dyn.read on a header the check passed: it lands after the runs with both tables.
def dyn_read(+d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +nl: U32, +nd: U32, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, +rest: List<&2, Bool>, +maxC: U32, +ttC: Tree.Tree<U32>, +tsC: Tree.Tree<U32>, +taC: Tree.Tree<U32>, +maxL: U32, +ttL: Tree.Tree<U32>, +tsL: Tree.Tree<U32>, +maxD: U32, +ttD: Tree.Tree<U32>, +tsD: Tree.Tree<U32>, +accF: List<&2, U32>, +nF: U32, +prevF: U32, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, hbits(nl, nd, order, rs, taC, rest)), +f1: {Nat.is_eq(Z.bits(HCLEN(order)), List.length(&2, U32, order)) == True{} : Bool}, +f2e: {Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), Z.dc.mask3(order))) == Some{H.hf(maxC, ttC, tsC)} : Maybe<&1, Bits.Huff>}, +f2t: {H.tab_b(19n, U32.is_le(maxC, 16), ttC, tsC, maxC, taC, 0) == True{} : Bool}, +f3: RunsOk(rs, taC), +f4: {Nat.is_le(List.length(&2, Encode.Run, rs), Z.bits((HLIT(nl) + HDIST(nd) : U32))) == True{} : Bool}, +f5: {Z.rm.go(rs, Some{Z.Rm{Nil{}, 0, 0}}, (HLIT(nl) + HDIST(nd) : U32)) == Some{Z.Rm{accF, nF, prevF}} : Maybe<&2, Z.Rm>}, +f5n: {U32.is_eq(nF, (HLIT(nl) + HDIST(nd) : U32)) == True{} : Bool}, +f6l: {Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(HLIT(nl)), List.reverse(&2, U32, accF))) == Some{H.hf(maxL, ttL, tsL)} : Maybe<&1, Bits.Huff>}, +f6d: {Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(HLIT(nl)), List.reverse(&2, U32, accF))) == Some{H.hf(maxD, ttD, tsD)} : Maybe<&1, Bits.Huff>}) -> {Z.dyn.read(brf(tb, total, p)) == (brf(tb, total, rpos(rs, taC, opos(order, hpos(p)))), Z.MoCodes{H.hf(maxL, ttL, tsL), H.hf(maxD, ttD, tsD)}) : Z.Br & Z.Mo}:
  -HC : Bits.Huff = H.hf(maxC, ttC, tsC)
  -HL : Bits.Huff = H.hf(maxL, ttL, tsL)
  -HD : Bits.Huff = H.hf(maxD, ttD, tsD)
  +hl = HLIT(nl)
  +hdd = HDIST(nd)
  +tot = (hl + hdd : U32)
  +vl = (nl - 257 : U32)
  +vd = (nd - 1 : U32)
  +vc = (U32.from_nat(List.length(&2, U32, order)) - 4 : U32)
  +xs3 = obits(order, rbits(rs, taC, rest))
  +xs2 = B.app(T.field(4, vc), xs3)
  +xs1 = B.app(T.field(5, vd), xs2)
  +p5 = Nat.add(p, U32.to_nat(5))
  +p10 = Nat.add(p5, U32.to_nat(5))
  +p14 = Nat.add(p10, U32.to_nat(4))
  +v1 = T.view_skip(tb, total, p, T.field(5, vl), xs1, U32.to_nat(5), T.len_field(5, vl, {==}), vw)
  +v2 = T.view_skip(tb, total, p5, T.field(5, vd), xs2, U32.to_nat(5), T.len_field(5, vd, {==}), v1)
  +v3 = T.view_skip(tb, total, p10, T.field(4, vc), xs3, U32.to_nat(4), T.len_field(4, vc, {==}), v2)
  +po = opos(order, p14)
  +v4 = ord_view(order, tb, total, p14, rbits(rs, taC, rest), v3)
  +pr = rpos(rs, taC, po)
  +lens = List.reverse(&2, U32, accF)
  +m3 = Z.dc.mask3(order)
  +n = List.length(&2, Encode.Run, rs)
  +T = Z.bits(tot)
  +f = Nat.sub(T, n)
  +efuel : {Nat.add(n, f) == T : Nat} = Equal.trans(Nat, Nat.add(n, f), Nat.add(f, n), T, MNat.add_comm(n, f), MNat.sub_add_cancel(T, n, f4))
  +elen : {Z.bits(HCLEN(order)) == List.length(&2, U32, order) : Nat} = MNat.eq_of_is_eq(Z.bits(HCLEN(order)), List.length(&2, U32, order), f1)
  +enf : {nF == tot : U32} = u32_eq_of(nF, tot, f5n)
  +hidle : {U32.is_le(tot, nF) == True{} : Bool} = (%Equal.sym(U32, nF, tot, enf) : {U32.is_le(tot, _) == True{} : Bool}; le_self(tot))
  -RHS : Z.Br & Z.Mo = (brf(tb, total, pr), Z.MoCodes{HL, HD})
  %Equal.sym(Z.Br & U32, Z.br.take(brf(tb, total, p), 5), (brf(tb, total, p5), B.u32of(T.field(5, vl))), T.take_v(d, tb, total, p, Some{False{}}, 5, vl, xs1, Unit{}, hb, hd, {==}, htc, vw)) : {Z.dyn.hlit(_) == RHS : Z.Br & Z.Mo}
  %B.field(5, vl) : {Z.dyn.hlit((brf(tb, total, p5), _)) == RHS : Z.Br & Z.Mo}
  %Equal.sym(Z.Br & U32, Z.br.take(brf(tb, total, p5), 5), (brf(tb, total, p10), B.u32of(T.field(5, vd))), T.take_v(d, tb, total, p5, Some{False{}}, 5, vd, xs2, Unit{}, hb, hd, {==}, htc, v1)) : {Z.dyn.hdist(_, hl) == RHS : Z.Br & Z.Mo}
  %B.field(5, vd) : {Z.dyn.hdist((brf(tb, total, p10), _), hl) == RHS : Z.Br & Z.Mo}
  %Equal.sym(Z.Br & U32, Z.br.take(brf(tb, total, p10), 4), (brf(tb, total, p14), B.u32of(T.field(4, vc))), T.take_v(d, tb, total, p10, Some{False{}}, 4, vc, xs3, Unit{}, hb, hd, {==}, htc, v2)) : {Z.dyn.clen(_, hl, hdd) == RHS : Z.Br & Z.Mo}
  %B.field(4, vc) : {Z.dyn.clen((brf(tb, total, p14), _), hl, hdd) == RHS : Z.Br & Z.Mo}
  %Equal.sym(Nat, Z.bits(HCLEN(order)), List.length(&2, U32, order), elen) : {Z.dyn.lens(Z.cl.read(_, (brf(tb, total, p14), Nil{})), hl, hdd) == RHS : Z.Br & Z.Mo}
  %Equal.sym(Z.Br & List<&2, U32>, Z.cl.read(List.length(&2, U32, order), (brf(tb, total, p14), Nil{})), (brf(tb, total, po), List.reverse.go(&2, U32, m3, Nil{})), cl_read(order, d, tb, total, p14, Nil{}, rbits(rs, taC, rest), hb, hd, htc, v3)) : {Z.dyn.lens(_, hl, hdd) == RHS : Z.Br & Z.Mo}
  %Equal.sym(List<&2, U32>, List.reverse(&2, U32, List.reverse(&2, U32, m3)), m3, MList.reverse_reverse(&2, U32, m3)) : {Z.dyn.cl(Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), _)), brf(tb, total, po), hl, tot) == RHS : Z.Br & Z.Mo}
  %Equal.sym(Maybe<&1, Bits.Huff>, Bits.Huff.from_lens(False{}, Z.cl.place(Z.cl.slot(), m3)), Some{HC}, f2e) : {Z.dyn.cl(_, brf(tb, total, po), hl, tot) == RHS : Z.Br & Z.Mo}
  %efuel : {Z.dyn.done(Z.cd.go(_, tot, Z.Cd{HC, brf(tb, total, po), Nil{}, 0, 0, False{}}), hl, tot) == RHS : Z.Br & Z.Mo}
  %Equal.sym(Z.Cd, Z.cd.go(Nat.add(n, f), tot, cd_of(HC, brf(tb, total, po), Some{Z.Rm{Nil{}, 0, 0}})), Z.cd.go(f, tot, cd_of(HC, brf(tb, total, pr), Z.rm.go(rs, Some{Z.Rm{Nil{}, 0, 0}}, tot))), runs_eq(rs, Some{Z.Rm{Nil{}, 0, 0}}, f, d, maxC, ttC, tsC, taC, tb, total, po, tot, rest, f2t, hb, hd, htc, f3, v4, (%Equal.sym(Maybe<&2, Z.Rm>, Z.rm.go(rs, Some{Z.Rm{Nil{}, 0, 0}}, tot), Some{Z.Rm{accF, nF, prevF}}, f5) : {some_rm(_) == True{} : Bool}; {==}))) : {Z.dyn.done(_, hl, tot) == RHS : Z.Br & Z.Mo}
  %Equal.sym(Maybe<&2, Z.Rm>, Z.rm.go(rs, Some{Z.Rm{Nil{}, 0, 0}}, tot), Some{Z.Rm{accF, nF, prevF}}, f5) : {Z.dyn.done(Z.cd.go(f, tot, cd_of(HC, brf(tb, total, pr), _)), hl, tot) == RHS : Z.Br & Z.Mo}
  %Equal.sym(Z.Cd, Z.cd.go(f, tot, Z.Cd{HC, brf(tb, total, pr), accF, nF, prevF, False{}}), Z.Cd{HC, brf(tb, total, pr), accF, nF, prevF, False{}}, cd_idle(f, tot, HC, brf(tb, total, pr), accF, nF, prevF, hidle)) : {Z.dyn.done(_, hl, tot) == RHS : Z.Br & Z.Mo}
  %Equal.sym(Bool, U32.is_eq(nF, tot), True{}, f5n) : {Z.dyn.tables(Bool.or(False{}, Bool.not(_)), brf(tb, total, pr), lens, hl) == RHS : Z.Br & Z.Mo}
  %Equal.sym(Maybe<&1, Bits.Huff>, Bits.Huff.from_lens(False{}, Z.take.n(Z.bits(hl), lens)), Some{HL}, f6l) : {(brf(tb, total, pr), Z.dyn.mo(_, Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(hl), lens)))) == RHS : Z.Br & Z.Mo}
  %Equal.sym(Maybe<&1, Bits.Huff>, Bits.Huff.from_lens(False{}, Z.drop.n(Z.bits(hl), lens)), Some{HD}, f6d) : {(brf(tb, total, pr), Z.dyn.mo(Some{HL}, _)) == RHS : Z.Br & Z.Mo}
  {==}
