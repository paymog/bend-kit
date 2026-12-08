# inflate's symbol loop over a block's token bits: the output grows by each token's bytes.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./reader-proof.bend as R
import ./huff-proof.bend as H
import ./sym-proof.bend as S
import ./tok-proof.bend as T
import ./out-proof.bend as O
import ./copy-proof.bend as C
import ./zlib.bend as Z
import ./encode.bend as Encode
import ../lemmas/array.bend as Tree
import ../bytes/lane-proof.bend as Lane
import ../bytes/canonical-model.bend as BM
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- tokens

def LEN(+ls: U32, +lv: U32) -> U32:
  (Z.nth(Z.len.base(), (ls - 257 : U32)) + lv : U32)

def DIST(+ds: U32, +dv: U32) -> U32:
  (Z.nth(Z.dist.base(), ds) + dv : U32)

def cl(+ta: Tree.Tree<U32>, +s: U32) -> Nat:
  U32.to_nat(H.code_l(Tree.read(U32, ta, s)))

# The bits of the tokens, then end-of-block, then r.
def tbs(xs: List<&2, Encode.Token>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +r: List<&2, Bool>) -> List<&2, Bool>:
  match xs:
    case Nil{}:
      B.app(T.code(taL, 256), r)
    case Con{Encode.Lit{+s}, t}:
      B.app(T.code(taL, s), tbs(t, taL, taD, r))
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, t}:
      T.cbits(taL, taD, ls, le, lv, ds, de, dv, tbs(t, taL, taD, r))

# The stream position after the tokens and end-of-block.
def pos(xs: List<&2, Encode.Token>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +p: Nat) -> Nat:
  match xs:
    case Nil{}:
      Nat.add(p, cl(taL, 256))
    case Con{Encode.Lit{+s}, t}:
      pos(t, taL, taD, Nat.add(p, cl(taL, s)))
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, t}:
      pos(t, taL, taD, Nat.add(Nat.add(Nat.add(Nat.add(p, cl(taL, ls)), U32.to_nat(le)), cl(taD, ds)), U32.to_nat(de)))

# The decoder's output after the tokens.
def run(xs: List<&2, Encode.Token>, x: Z.Out) -> Z.Out:
  match xs:
    case Nil{}:
      x
    case Con{Encode.Lit{+s}, t}:
      run(t, Z.out.put(Z.out.room(x, 1), s))
    case Con{Encode.Copy{+ls, le, +lv, +ds, de, +dv}, t}:
      run(t, Z.cp.match(U32.is_le(LEN(ls, lv), DIST(ds, dv)), LEN(ls, lv), DIST(ds, dv), Z.out.room(x, LEN(ls, lv))))

# The bytes the tokens stand for, after o.
def expand(xs: List<&2, Encode.Token>, +o: String) -> String:
  match xs:
    case Nil{}:
      o
    case Con{Encode.Lit{+s}, t}:
      expand(t, O.snoc(o, Bytes.b8(s)))
    case Con{Encode.Copy{+ls, le, +lv, +ds, de, +dv}, t}:
      expand(t, O.cpy(U32.to_nat(LEN(ls, lv)), U32.to_nat(DIST(ds, dv)), o))

def tlen(t: Encode.Token) -> Nat:
  match t:
    case Encode.Lit{s}:
      1n
    case Encode.Copy{+ls, le, +lv, ds, de, dv}:
      U32.to_nat(LEN(ls, lv))

# A pair of facts, copyable.
def And(A: Data, B: Data) -> Data:
  +Sigma<A, _ => B>

# What the decoder needs of a token after olen bytes of output.
def TokOk(t: Encode.Token, +olen: Nat, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>) -> Data:
  match t:
    case Encode.Lit{+s}:
      And({U32.is_lt(s, 256) == True{} : Bool}, And(MNat.lt(U32.to_nat(s), 286n), {U32.is_ne(H.code_l(Tree.read(U32, taL, s)), 0) == True{} : Bool}))
    case Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}:
      And(And({U32.is_lt(ls, 256) == False{} : Bool}, And({U32.is_eq(ls, 256) == False{} : Bool}, And({U32.is_le(ls, 285) == True{} : Bool}, And(MNat.lt(U32.to_nat(ls), 286n), {U32.is_ne(H.code_l(Tree.read(U32, taL, ls)), 0) == True{} : Bool})))), And(And({Z.nth(Z.len.extra(), (ls - 257 : U32)) == le : U32}, And(MNat.le(U32.to_nat(le), 32n), {B.u32of(T.field(le, lv)) == lv : U32})), And(And({U32.is_lt(ds, 30) == True{} : Bool}, And(MNat.lt(U32.to_nat(ds), 30n), {U32.is_ne(H.code_l(Tree.read(U32, taD, ds)), 0) == True{} : Bool})), And(And({Z.nth(Z.dist.extra(), ds) == de : U32}, And(MNat.le(U32.to_nat(de), 32n), {B.u32of(T.field(de, dv)) == dv : U32})), And(MNat.lt(0n, U32.to_nat(DIST(ds, dv))), MNat.le(U32.to_nat(DIST(ds, dv)), olen))))))

def ToksOk(xs: List<&2, Encode.Token>, +olen: Nat, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>) -> Data:
  match xs:
    case Nil{}:
      {U32.is_ne(H.code_l(Tree.read(U32, taL, 256)), 0) == True{} : Bool}
    case Con{+t, r}:
      And(TokOk(t, olen, taL, taD), ToksOk(r, Nat.add(olen, tlen(t)), taL, taD))

# ---- the output through one token

def wk_nat(+want: U32, +k: U32, +o: String, +ew: {U32.to_nat(want) == String.length(o) : Nat}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(String.length(o), U32.to_nat(k)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> {U32.to_nat((want + k : U32)) == Nat.add(String.length(o), U32.to_nat(k)) : Nat}:
  +L = Nat.add(String.length(o), U32.to_nat(k))
  +hL : MNat.lt(L, Lemmas.pow2(n32)) = MNat.lt_of_le_of_lt(L, Nat.add(L, 3n), Lemmas.pow2(n32), MNat.le_add_right(L, 3n), MNat.lt_of_lt_of_le(Nat.add(L, 3n), limit, Lemmas.pow2(n32), hn, hu))
  +h : MNat.lt(Nat.add(U32.to_nat(want), U32.to_nat(k)), Lemmas.pow2(n32)) = (%Equal.sym(Nat, U32.to_nat(want), String.length(o), ew) : MNat.lt(Nat.add(_, U32.to_nat(k)), Lemmas.pow2(n32)); hL)
  %ew : {U32.to_nat((want + k : U32)) == Nat.add(_, U32.to_nat(k)) : Nat}
  Lemmas.u32_add_nat(want, k, (%e32 : MNat.lt(Nat.add(U32.to_nat(want), U32.to_nat(k)), Lemmas.pow2(_)); h))

# After the token, the output holds want + k bytes: Pre keeps up, given room below the limit.
def pre_k(-x: Z.Out, +o: String, +want: U32, +k: U32, h: O.Pre(x, o, want), +ew: {U32.to_nat(want) == String.length(o) : Nat}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(String.length(o), U32.to_nat(k)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> O.Pre(Z.out.room(x, k), o, (want + k : U32)):
  +w1 = (want + k : U32)
  +e1 : {U32.to_nat(w1) == Nat.add(String.length(o), U32.to_nat(k)) : Nat} = wk_nat(want, k, o, ew, limit, hn, n32, e32, hu)
  +h01 : MNat.le(U32.to_nat(want), U32.to_nat(w1)) = (
    %Equal.sym(Nat, U32.to_nat(w1), Nat.add(String.length(o), U32.to_nat(k)), e1) : MNat.le(U32.to_nat(want), _)
    %Equal.sym(Nat, U32.to_nat(want), String.length(o), ew) : MNat.le(_, Nat.add(String.length(o), U32.to_nat(k)))
    MNat.le_add_right(String.length(o), U32.to_nat(k)))
  +hn1 : MNat.lt(Nat.add(U32.to_nat(w1), 3n), limit) = (%Equal.sym(Nat, U32.to_nat(w1), Nat.add(String.length(o), U32.to_nat(k)), e1) : MNat.lt(Nat.add(_, 3n), limit); hn)
  O.pre_room(x, o, want, k, w1, h, e1, h01, limit, hn1, (%e32 : MNat.le(limit, Lemmas.pow2(_)); hu))

def pre_lit(-x: Z.Out, +o: String, +want: U32, +s: U32, h: O.Pre(x, o, want), +ew: {U32.to_nat(want) == String.length(o) : Nat}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(String.length(o), U32.to_nat(1)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> O.Pre(Z.out.put(Z.out.room(x, 1), s), O.snoc(o, Bytes.b8(s)), (want + 1 : U32)):
  +w1 = (want + 1 : U32)
  +e1 : {U32.to_nat(w1) == Nat.add(String.length(o), U32.to_nat(1)) : Nat} = wk_nat(want, 1, o, ew, limit, hn, n32, e32, hu)
  +hl : MNat.lt(String.length(o), U32.to_nat(w1)) = (%Equal.sym(Nat, U32.to_nat(w1), Nat.add(String.length(o), U32.to_nat(1)), e1) : MNat.lt(String.length(o), _); MNat.lt_add_of_pos_right(String.length(o), 0n))
  O.pre_put(Z.out.room(x, 1), o, w1, s, pre_k(x, o, want, 1, h, ew, limit, hn, n32, e32, hu), hl)

def pre_copy(-x: Z.Out, +o: String, +want: U32, +len: U32, +d: U32, h: O.Pre(x, o, want), +ew: {U32.to_nat(want) == String.length(o) : Nat}, +limit: Nat, +hn: MNat.lt(Nat.add(Nat.add(String.length(o), U32.to_nat(len)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32)), +hd1: MNat.lt(0n, U32.to_nat(d)), +hd2: MNat.le(U32.to_nat(d), String.length(o))) -> O.Pre(Z.cp.match(U32.is_le(len, d), len, d, Z.out.room(x, len)), O.cpy(U32.to_nat(len), U32.to_nat(d), o), (want + len : U32)):
  +w1 = (want + len : U32)
  +e1 : {U32.to_nat(w1) == Nat.add(String.length(o), U32.to_nat(len)) : Nat} = wk_nat(want, len, o, ew, limit, hn, n32, e32, hu)
  +hk : MNat.le(Nat.add(String.length(o), U32.to_nat(len)), U32.to_nat(w1)) = (%Equal.sym(Nat, U32.to_nat(w1), Nat.add(String.length(o), U32.to_nat(len)), e1) : MNat.le(Nat.add(String.length(o), U32.to_nat(len)), _); MNat.le_refl(Nat.add(String.length(o), U32.to_nat(len))))
  C.pre_match(U32.is_le(len, d), Z.out.room(x, len), o, w1, len, d, pre_k(x, o, want, len, h, ew, limit, hn, n32, e32, hu), {==}, hk, hd1, hd2)

# ---- the symbol loop over a block's tokens

def nsteps(xs: List<&2, Encode.Token>) -> Nat:
  match xs:
    case Nil{}:
      1n
    case Con{t, r}:
      1n+nsteps(r)

def wnt(xs: List<&2, Encode.Token>, +want: U32) -> U32:
  match xs:
    case Nil{}:
      want
    case Con{Encode.Lit{s}, t}:
      wnt(t, (want + 1 : U32))
    case Con{Encode.Copy{+ls, le, +lv, ds, de, dv}, t}:
      wnt(t, (want + LEN(ls, lv) : U32))

def len_snoc_add(+o: String, +c: U32) -> {String.length(O.snoc(o, c)) == Nat.add(String.length(o), 1n) : Nat}:
  Packed.length_append(o, SCon{Chr{c}, SNil{}})

def expand_ge(xs: List<&2, Encode.Token>, +o: String) -> MNat.le(String.length(o), String.length(expand(xs, o))):
  match xs:
    case Nil{}:
      MNat.le_refl(String.length(o))
    case Con{Encode.Lit{+s}, +t}:
      +o1 = O.snoc(o, Bytes.b8(s))
      +h1 : MNat.le(String.length(o), String.length(o1)) = (%Equal.sym(Nat, String.length(o1), Nat.add(String.length(o), 1n), len_snoc_add(o, Bytes.b8(s))) : MNat.le(String.length(o), _); MNat.le_add_right(String.length(o), 1n))
      MNat.le_trans(String.length(o), String.length(o1), String.length(expand(t, o1)), h1, expand_ge(t, o1))
    case Con{Encode.Copy{+ls, le, +lv, +ds, de, +dv}, +t}:
      +k = U32.to_nat(LEN(ls, lv))
      +o1 = O.cpy(k, U32.to_nat(DIST(ds, dv)), o)
      +h1 : MNat.le(String.length(o), String.length(o1)) = (%Equal.sym(Nat, String.length(o1), Nat.add(String.length(o), k), O.len_cpy(k, U32.to_nat(DIST(ds, dv)), o)) : MNat.le(String.length(o), _); MNat.le_add_right(String.length(o), k))
      MNat.le_trans(String.length(o), String.length(o1), String.length(expand(t, o1)), h1, expand_ge(t, o1))

# Room for a token of k bytes after o, given room for everything the tokens expand to.
def room_tok(+o: String, +o1: String, +k: Nat, +rest: String, +limit: Nat, +e1: {String.length(o1) == Nat.add(String.length(o), k) : Nat}, +h1: MNat.le(String.length(o1), String.length(rest)), +hn: MNat.lt(Nat.add(String.length(rest), 3n), limit)) -> MNat.lt(Nat.add(Nat.add(String.length(o), k), 3n), limit):
  %e1 : MNat.lt(Nat.add(_, 3n), limit)
  MNat.lt_of_le_of_lt(Nat.add(String.length(o1), 3n), Nat.add(String.length(rest), 3n), limit, MNat.add_le_add_right(String.length(o1), String.length(rest), 3n, h1), hn)

# Decoding the tokens' bits: one loop step per token and one for end-of-block.
def loop_eq(xs: List<&2, Encode.Token>, +f: Nat, +d: Nat, +maxL: U32, +ttL: Tree.Tree<U32>, +tsL: Tree.Tree<U32>, +taL: Tree.Tree<U32>, +maxD: U32, +ttD: Tree.Tree<U32>, +tsD: Tree.Tree<U32>, +taD: Tree.Tree<U32>, -x: Z.Out, +o: String, +want: U32, +olen: Nat, +lb: Bool, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +rest: List<&2, Bool>, hl: R.LsbLast(last), +htabL: {H.tab_b(286n, U32.is_le(maxL, 16), ttL, tsL, maxL, taL, 0) == True{} : Bool}, +htabD: {H.tab_b(30n, U32.is_le(maxD, 16), ttD, tsD, maxD, taD, 0) == True{} : Bool}, +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, tbs(xs, taL, taD, rest)), +ew: {U32.to_nat(want) == String.length(o) : Nat}, +eo: {String.length(o) == olen : Nat}, +hok: ToksOk(xs, olen, taL, taD), h: O.Pre(x, o, want), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(expand(xs, o)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> {Z.inf.go(Nat.add(nsteps(xs), f), Z.Is{R.br(tb, total, p, last), x, Z.MoCodes{H.hf(maxL, ttL, tsL), H.hf(maxD, ttD, tsD)}, lb}) == Z.inf.go(f, Z.Is{R.br(tb, total, pos(xs, taL, taD, p), Some{False{}}), run(xs, x), Z.inf.next(lb), lb}) : Z.Is}:
  match xs hok:
    case Nil{} _:
      T.eob_step(f, d, maxL, ttL, tsL, taL, H.hf(maxD, ttD, tsD), x, lb, tb, total, p, last, rest, hl, htabL, hok, hb, hd, htc, vw)
    case Con{Encode.Lit{+s}, +t} Tuple{Tuple{+elit, Tuple{+hs, +hnz}}, hr}:
      -HL : Bits.Huff = H.hf(maxL, ttL, tsL)
      -HD : Bits.Huff = H.hf(maxD, ttD, tsD)
      +cs = cl(taL, s)
      +p1 = Nat.add(p, cs)
      +o1 = O.snoc(o, Bytes.b8(s))
      +w1 = (want + 1 : U32)
      -x1 : Z.Out = Z.out.put(Z.out.room(x, 1), s)
      +F = Nat.add(nsteps(t), f)
      +en = T.len_field(H.code_l(Tree.read(U32, taL, s)), H.code_c(Tree.read(U32, taL, s)), S.code_l_le(Tree.read(U32, taL, s)))
      +vw1 = T.view_skip(tb, total, p, T.code(taL, s), tbs(t, taL, taD, rest), cs, en, vw)
      +el1 : {String.length(o1) == Nat.add(String.length(o), 1n) : Nat} = len_snoc_add(o, Bytes.b8(s))
      +hn0 : MNat.lt(Nat.add(Nat.add(String.length(o), U32.to_nat(1)), 3n), limit) = room_tok(o, o1, 1n, expand(t, o1), limit, el1, expand_ge(t, o1), hn)
      +ew1 : {U32.to_nat(w1) == String.length(o1) : Nat} = (%Equal.sym(Nat, String.length(o1), Nat.add(String.length(o), 1n), el1) : {U32.to_nat(w1) == _ : Nat}; wk_nat(want, 1, o, ew, limit, hn0, n32, e32, hu))
      +eo1 : {String.length(o1) == Nat.add(olen, 1n) : Nat} = (%eo : {String.length(o1) == Nat.add(_, 1n) : Nat}; el1)
      +ih = loop_eq(t, f, d, maxL, ttL, tsL, taL, maxD, ttD, tsD, taD, x1, o1, w1, Nat.add(olen, 1n), lb, tb, total, p1, Some{False{}}, rest, Unit{}, htabL, htabD, hb, hd, htc, vw1, ew1, eo1, hr, pre_lit(x, o, want, s, h, ew, limit, hn0, n32, e32, hu), limit, hn, n32, e32, hu)
      -A : Z.Is = Z.inf.go(1n+F, Z.Is{R.br(tb, total, p, last), x, Z.MoCodes{HL, HD}, lb})
      -M : Z.Is = Z.inf.go(F, Z.Is{R.br(tb, total, p1, Some{False{}}), x1, Z.MoCodes{HL, HD}, lb})
      -C : Z.Is = Z.inf.go(f, Z.Is{R.br(tb, total, pos(t, taL, taD, p1), Some{False{}}), run(t, x1), Z.inf.next(lb), lb})
      Equal.trans(Z.Is, A, M, C, T.lit_step(F, d, maxL, ttL, tsL, taL, HD, x, lb, tb, total, p, last, s, tbs(t, taL, taD, rest), hl, htabL, hs, hnz, hb, hd, htc, vw, elit), ih)
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, +t} Tuple{Tuple{Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+hls, +hnzL}}}}, Tuple{Tuple{+ele, Tuple{+hle, +elv}}, Tuple{Tuple{+e4, Tuple{+hds, +hnzD}}, Tuple{Tuple{+ede, Tuple{+hde, +edv}}, Tuple{+hd1, +hd2}}}}}, hr}:
      match h:
        case Tuple{+t0, Tuple{+dep, Tuple{+n, Tuple{+ex, pf}}}}:
          match pf:
            case O.PreF{sh, +ed, +hdp, +lo, z, +en, +hw, +cap}:
              -HL : Bits.Huff = H.hf(maxL, ttL, tsL)
              -HD : Bits.Huff = H.hf(maxD, ttD, tsD)
              -X : Z.Out = Z.Out{Tree.reify(U32, t0), dep, n}
              +k = LEN(ls, lv)
              +dd = DIST(ds, dv)
              +p4 = Nat.add(Nat.add(Nat.add(Nat.add(p, cl(taL, ls)), U32.to_nat(le)), cl(taD, ds)), U32.to_nat(de))
              +o1 = O.cpy(U32.to_nat(k), U32.to_nat(dd), o)
              +w1 = (want + k : U32)
              -x1 : Z.Out = Z.cp.match(U32.is_le(k, dd), k, dd, Z.out.room(X, k))
              +F = Nat.add(nsteps(t), f)
              +el1 : {String.length(o1) == Nat.add(String.length(o), U32.to_nat(k)) : Nat} = O.len_cpy(U32.to_nat(k), U32.to_nat(dd), o)
              +hn0 : MNat.lt(Nat.add(Nat.add(String.length(o), U32.to_nat(k)), 3n), limit) = room_tok(o, o1, U32.to_nat(k), expand(t, o1), limit, el1, expand_ge(t, o1), hn)
              +ew1 : {U32.to_nat(w1) == String.length(o1) : Nat} = (%Equal.sym(Nat, String.length(o1), Nat.add(String.length(o), U32.to_nat(k)), el1) : {U32.to_nat(w1) == _ : Nat}; wk_nat(want, k, o, ew, limit, hn0, n32, e32, hu))
              +eo1 : {String.length(o1) == Nat.add(olen, U32.to_nat(k)) : Nat} = (%eo : {String.length(o1) == Nat.add(_, U32.to_nat(k)) : Nat}; el1)
              +hd2o : MNat.le(U32.to_nat(dd), String.length(o)) = (%Equal.sym(Nat, String.length(o), olen, eo) : MNat.le(U32.to_nat(dd), _); hd2)
              +efar : {U32.is_le(dd, n) == True{} : Bool} = (
                %Equal.sym(Bool, U32.is_le(dd, n), Nat.is_le(U32.to_nat(dd), U32.to_nat(n)), Lemmas.u32_is_le_nat(dd, n)) : {_ == True{} : Bool}
                %Equal.sym(Nat, U32.to_nat(n), String.length(o), en) : {Nat.is_le(U32.to_nat(dd), _) == True{} : Bool}
                hd2o)
              h1 = pre_copy(X, o, want, k, dd, (t0, dep, n, {==}, O.PreF{sh, ed, hdp, lo, z, en, hw, cap}), ew, limit, hn0, n32, e32, hu, hd1, hd2o)
              +vw4 = T.copy_view(tb, total, p, taL, taD, ls, le, lv, ds, de, dv, tbs(t, taL, taD, rest), hle, hde, vw)
              +ih = loop_eq(t, f, d, maxL, ttL, tsL, taL, maxD, ttD, tsD, taD, x1, o1, w1, Nat.add(olen, U32.to_nat(k)), lb, tb, total, p4, Some{False{}}, rest, Unit{}, htabL, htabD, hb, hd, htc, vw4, ew1, eo1, hr, h1, limit, hn, n32, e32, hu)
              -A : Z.Is = Z.inf.go(1n+F, Z.Is{R.br(tb, total, p, last), X, Z.MoCodes{HL, HD}, lb})
              -M : Z.Is = Z.inf.go(F, Z.Is{R.br(tb, total, p4, Some{False{}}), x1, Z.MoCodes{HL, HD}, lb})
              -C : Z.Is = Z.inf.go(f, Z.Is{R.br(tb, total, pos(t, taL, taD, p4), Some{False{}}), run(t, x1), Z.inf.next(lb), lb})
              %Equal.sym(Z.Out, x, X, ex) : {Z.inf.go(1n+F, Z.Is{R.br(tb, total, p, last), _, Z.MoCodes{HL, HD}, lb}) == Z.inf.go(f, Z.Is{R.br(tb, total, pos(t, taL, taD, p4), Some{False{}}), run(t, Z.cp.match(U32.is_le(k, dd), k, dd, Z.out.room(_, k))), Z.inf.next(lb), lb}) : Z.Is}
              Equal.trans(Z.Is, A, M, C, T.copy_step(F, d, maxL, ttL, tsL, taL, maxD, ttD, tsD, taD, t0, dep, n, lb, tb, total, p, last, ls, le, lv, ds, de, dv, tbs(t, taL, taD, rest), hl, htabL, htabD, hls, hds, hnzL, hnzD, hb, hd, htc, vw, e1, e2, e3, ele, hle, elv, e4, ede, hde, edv, efar), ih)

# The output after the tokens holds what they expand to.
def loop_pre(xs: List<&2, Encode.Token>, -x: Z.Out, +o: String, +want: U32, +olen: Nat, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +ew: {U32.to_nat(want) == String.length(o) : Nat}, +eo: {String.length(o) == olen : Nat}, +hok: ToksOk(xs, olen, taL, taD), h: O.Pre(x, o, want), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(expand(xs, o)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> O.Pre(run(xs, x), expand(xs, o), wnt(xs, want)) & {U32.to_nat(wnt(xs, want)) == String.length(expand(xs, o)) : Nat}:
  match xs hok:
    case Nil{} _:
      (h, ew)
    case Con{Encode.Lit{+s}, +t} Tuple{Tuple{+elit, Tuple{+hs, +hnz}}, hr}:
      +o1 = O.snoc(o, Bytes.b8(s))
      +el1 : {String.length(o1) == Nat.add(String.length(o), 1n) : Nat} = len_snoc_add(o, Bytes.b8(s))
      +hn0 : MNat.lt(Nat.add(Nat.add(String.length(o), U32.to_nat(1)), 3n), limit) = room_tok(o, o1, 1n, expand(t, o1), limit, el1, expand_ge(t, o1), hn)
      +ew1 : {U32.to_nat((want + 1 : U32)) == String.length(o1) : Nat} = (%Equal.sym(Nat, String.length(o1), Nat.add(String.length(o), 1n), el1) : {U32.to_nat((want + 1 : U32)) == _ : Nat}; wk_nat(want, 1, o, ew, limit, hn0, n32, e32, hu))
      +eo1 : {String.length(o1) == Nat.add(olen, 1n) : Nat} = (%eo : {String.length(o1) == Nat.add(_, 1n) : Nat}; el1)
      loop_pre(t, Z.out.put(Z.out.room(x, 1), s), o1, (want + 1 : U32), Nat.add(olen, 1n), taL, taD, ew1, eo1, hr, pre_lit(x, o, want, s, h, ew, limit, hn0, n32, e32, hu), limit, hn, n32, e32, hu)
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, +t} Tuple{Tuple{L, Tuple{LX, Tuple{D, Tuple{DX, Tuple{+hd1, +hd2}}}}}, hr}:
      +k = LEN(ls, lv)
      +dd = DIST(ds, dv)
      +o1 = O.cpy(U32.to_nat(k), U32.to_nat(dd), o)
      +el1 : {String.length(o1) == Nat.add(String.length(o), U32.to_nat(k)) : Nat} = O.len_cpy(U32.to_nat(k), U32.to_nat(dd), o)
      +hn0 : MNat.lt(Nat.add(Nat.add(String.length(o), U32.to_nat(k)), 3n), limit) = room_tok(o, o1, U32.to_nat(k), expand(t, o1), limit, el1, expand_ge(t, o1), hn)
      +ew1 : {U32.to_nat((want + k : U32)) == String.length(o1) : Nat} = (%Equal.sym(Nat, String.length(o1), Nat.add(String.length(o), U32.to_nat(k)), el1) : {U32.to_nat((want + k : U32)) == _ : Nat}; wk_nat(want, k, o, ew, limit, hn0, n32, e32, hu))
      +eo1 : {String.length(o1) == Nat.add(olen, U32.to_nat(k)) : Nat} = (%eo : {String.length(o1) == Nat.add(_, U32.to_nat(k)) : Nat}; el1)
      +hd2o : MNat.le(U32.to_nat(dd), String.length(o)) = (%Equal.sym(Nat, String.length(o), olen, eo) : MNat.le(U32.to_nat(dd), _); hd2)
      loop_pre(t, Z.cp.match(U32.is_le(k, dd), k, dd, Z.out.room(x, k)), o1, (want + k : U32), Nat.add(olen, U32.to_nat(k)), taL, taD, ew1, eo1, hr, pre_copy(x, o, want, k, dd, h, ew, limit, hn0, n32, e32, hu, hd1, hd2o), limit, hn, n32, e32, hu)
