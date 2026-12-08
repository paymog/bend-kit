# Whole blocks on the bit stream: a block deflate writes decodes to its tokens' bytes.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./reader-proof.bend as R
import ./writer-proof.bend as W
import ./huff-proof.bend as H
import ./tok-proof.bend as T
import ./sym-proof.bend as S
import ./out-proof.bend as O
import ./loop-proof.bend as L
import ./header-proof.bend as Hd
import ./emit-proof.bend as E
import ./block-proof.bend as BP
import ./zlib.bend as Z
import ./encode.bend as Encode
import ../lemmas/array.bend as Tree
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- a block

def lu(lb: Bool) -> U32:
  Bool.pick(U32, lb, 1, 0)

def fxT() -> Tree.Tree<U32>:
  E.fx.tree(9n, 0)

def fdT() -> Tree.Tree<U32>:
  E.fd.tree(5n, 0)

# A block as deflate writes it: fixed codes, or a checked dynamic header and its tables.
type Blk is Data:
  BFix{xs: List<&2, Encode.Token>, lb: Bool}
  BDyn{xs: List<&2, Encode.Token>, lb: Bool, nl: U32, nd: U32, order: List<&2, U32>, rs: List<&2, Encode.Run>, taC: Tree.Tree<U32>, taL: Tree.Tree<U32>, taD: Tree.Tree<U32>}

def bxs(b: Blk) -> List<&2, Encode.Token>:
  match b:
    case BFix{xs, lb}:
      xs
    case BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}:
      xs

def blb(b: Blk) -> Bool:
  match b:
    case BFix{xs, lb}:
      lb
    case BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}:
      lb

# The block's bits, then r.
def bbits(b: Blk, +r: List<&2, Bool>) -> List<&2, Bool>:
  match b:
    case BFix{+xs, +lb}:
      B.app(T.field(3, (2 + lu(lb) : U32)), L.tbs(xs, fxT(), fdT(), r))
    case BDyn{+xs, +lb, +nl, +nd, +order, +rs, +taC, +taL, +taD}:
      B.app(T.field(3, (4 + lu(lb) : U32)), Hd.hbits(nl, nd, order, rs, taC, L.tbs(xs, taL, taD, r)))

# Where the decoder stands after the block.
def bpos(b: Blk, +p: Nat) -> Nat:
  match b:
    case BFix{+xs, lb}:
      L.pos(xs, fxT(), fdT(), Nat.add(p, U32.to_nat(3)))
    case BDyn{+xs, lb, nl, nd, +order, +rs, +taC, +taL, +taD}:
      L.pos(xs, taL, taD, Hd.rpos(rs, taC, Hd.opos(order, Hd.hpos(Nat.add(p, U32.to_nat(3))))))

def BlkOk(b: Blk, +olen: Nat) -> Data:
  match b:
    case BFix{+xs, lb}:
      L.ToksOk(xs, olen, fxT(), fdT())
    case BDyn{+xs, lb, +nl, +nd, +order, +rs, +taC, +taL, +taD}:
      L.And(BP.DynW<nl, nd, order, rs, taC, taL, taD, xs>, L.ToksOk(xs, olen, taL, taD))

# ---- decoding one block

def rbits_view(rs: List<&2, Encode.Run>, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +taC: Tree.Tree<U32>, +r: List<&2, Bool>, +hrs: Hd.RunsOk(rs, taC), +vw: T.View(tb, total, p, Hd.rbits(rs, taC, r))) -> T.View(tb, total, Hd.rpos(rs, taC, p), r):
  match rs hrs:
    case Nil{} _:
      vw
    case Con{Encode.Run{+s, +bits, +value}, +t} Tuple{+e19, Tuple{+e32, Tuple{+hnz, +hrt}}}:
      +v = Tree.read(U32, taC, s)
      +en = T.len_field(H.code_l(v), H.code_c(v), S.code_l_le(v))
      +v1 = T.view_skip(tb, total, p, T.code(taC, s), B.app(T.field(bits, value), Hd.rbits(t, taC, r)), Hd.cl(taC, s), en, vw)
      +p1 = Nat.add(p, Hd.cl(taC, s))
      +v2 = T.view_skip(tb, total, p1, T.field(bits, value), Hd.rbits(t, taC, r), U32.to_nat(bits), T.len_field(bits, value, Hd.le_u(bits, 32, e32)), v1)
      rbits_view(t, tb, total, Hd.pe(p1, bits), taC, r, hrt, v2)

def head_fix(lb: Bool, -b: Z.Br, -x: Z.Out) -> {Z.inf.head((b, B.u32of(T.field(3, (2 + lu(lb) : U32)))), x) == Z.Is{b, x, Z.dyn.mo(Z.fixed.lit(), Z.fixed.dist()), lb} : Z.Is}:
  match lb:
    case True{}:
      {==}
    case False{}:
      {==}

def head_dyn(lb: Bool, -b: Z.Br, -x: Z.Out) -> {Z.inf.head((b, B.u32of(T.field(3, (4 + lu(lb) : U32)))), x) == Z.inf.dyn(Z.dyn.read(b), x, lb) : Z.Is}:
  match lb:
    case True{}:
      {==}
    case False{}:
      {==}

def brf(+tb: Tree.Tree<U32>, +total: Nat, +p: Nat) -> Z.Br:
  R.br(tb, total, p, Some{False{}})

def fix_go(+xs: List<&2, Encode.Token>, +lb: Bool, +f: Nat, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +rest: List<&2, Bool>, -x: Z.Out, +o: String, +want: U32, +olen: Nat, +lp: Bool, hl: R.LsbLast(last), +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, bbits(BFix{xs, lb}, rest)), +ew: {U32.to_nat(want) == String.length(o) : Nat}, +eo: {String.length(o) == olen : Nat}, +hok: L.ToksOk(xs, olen, fxT(), fdT()), h: O.Pre(x, o, want), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(L.expand(xs, o)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32)), tl: H.Table(Z.fixed.lit(), fxT(), 286n), td: H.Table(Z.fixed.dist(), fdT(), 30n)) -> {Z.inf.go(Nat.add(1n+L.nsteps(xs), f), Z.Is{R.br(tb, total, p, last), x, Z.MoHead{}, lp}) == Z.inf.go(f, Z.Is{brf(tb, total, bpos(BFix{xs, lb}, p)), L.run(xs, x), Z.inf.next(lb), lb}) : Z.Is}:
  match tl td:
    case Tuple{+maxL, Tuple{+ttL, Tuple{+tsL, Tuple{+el, +htl}}}} Tuple{+maxD, Tuple{+ttD, Tuple{+tsD, Tuple{+ed, +htd}}}}:
      +v = (2 + lu(lb) : U32)
      +X = L.tbs(xs, fxT(), fdT(), rest)
      +p3 = Nat.add(p, U32.to_nat(3))
      +F = Nat.add(L.nsteps(xs), f)
      -RHS : Z.Is = Z.inf.go(f, Z.Is{brf(tb, total, bpos(BFix{xs, lb}, p)), L.run(xs, x), Z.inf.next(lb), lb})
      +vw3 = T.view_skip(tb, total, p, T.field(3, v), X, U32.to_nat(3), T.len_field(3, v, {==}), vw)
      %Equal.sym(Z.Br & U32, Z.br.take(R.br(tb, total, p, last), 3), (brf(tb, total, p3), B.u32of(T.field(3, v))), T.take_v(d, tb, total, p, last, 3, v, X, hl, hb, hd, {==}, htc, vw)) : {Z.inf.go(F, Z.inf.head(_, x)) == RHS : Z.Is}
      %Equal.sym(Z.Is, Z.inf.head((brf(tb, total, p3), B.u32of(T.field(3, v))), x), Z.Is{brf(tb, total, p3), x, Z.dyn.mo(Z.fixed.lit(), Z.fixed.dist()), lb}, head_fix(lb, brf(tb, total, p3), x)) : {Z.inf.go(F, _) == RHS : Z.Is}
      %Equal.sym(Maybe<&1, Bits.Huff>, Z.fixed.lit(), Some{H.hf(maxL, ttL, tsL)}, el) : {Z.inf.go(F, Z.Is{brf(tb, total, p3), x, Z.dyn.mo(_, Z.fixed.dist()), lb}) == RHS : Z.Is}
      %Equal.sym(Maybe<&1, Bits.Huff>, Z.fixed.dist(), Some{H.hf(maxD, ttD, tsD)}, ed) : {Z.inf.go(F, Z.Is{brf(tb, total, p3), x, Z.dyn.mo(Some{H.hf(maxL, ttL, tsL)}, _), lb}) == RHS : Z.Is}
      L.loop_eq(xs, f, d, maxL, ttL, tsL, fxT(), maxD, ttD, tsD, fdT(), x, o, want, olen, lb, tb, total, p3, Some{False{}}, rest, Unit{}, htl, htd, hb, hd, htc, vw3, ew, eo, hok, h, limit, hn, n32, e32, hu)

def dyn_go(+xs: List<&2, Encode.Token>, +lb: Bool, +nl: U32, +nd: U32, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +f: Nat, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +rest: List<&2, Bool>, -x: Z.Out, +o: String, +want: U32, +olen: Nat, +lp: Bool, hl: R.LsbLast(last), +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, bbits(BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}, rest)), +ew: {U32.to_nat(want) == String.length(o) : Nat}, +eo: {String.length(o) == olen : Nat}, +dw: BP.DynW<nl, nd, order, rs, taC, taL, taD, xs>, +hok: L.ToksOk(xs, olen, taL, taD), h: O.Pre(x, o, want), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(L.expand(xs, o)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> {Z.inf.go(Nat.add(1n+L.nsteps(xs), f), Z.Is{R.br(tb, total, p, last), x, Z.MoHead{}, lp}) == Z.inf.go(f, Z.Is{brf(tb, total, bpos(BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}, p)), L.run(xs, x), Z.inf.next(lb), lb}) : Z.Is}:
  match dw:
    case BP.DynW{+maxC, +ttC, +tsC, +maxL, +ttL, +tsL, +maxD, +ttD, +tsD, +accF, +nF, +prevF, +f1, +f2e, +f2t, +f3, +f4, +f5, +f5n, +f6l, +f6d, +htl, +htd, +nz}:
      +v = (4 + lu(lb) : U32)
      +X = L.tbs(xs, taL, taD, rest)
      +p3 = Nat.add(p, U32.to_nat(3))
      +F = Nat.add(L.nsteps(xs), f)
      +ph = Hd.rpos(rs, taC, Hd.opos(order, Hd.hpos(p3)))
      -RHS : Z.Is = Z.inf.go(f, Z.Is{brf(tb, total, bpos(BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}, p)), L.run(xs, x), Z.inf.next(lb), lb})
      +vl = (nl - 257 : U32)
      +vd = (nd - 1 : U32)
      +vc = (U32.from_nat(List.length(&2, U32, order)) - 4 : U32)
      +xs3 = Hd.obits(order, Hd.rbits(rs, taC, X))
      +xs2 = B.app(T.field(4, vc), xs3)
      +xs1 = B.app(T.field(5, vd), xs2)
      +vw3 = T.view_skip(tb, total, p, T.field(3, v), Hd.hbits(nl, nd, order, rs, taC, X), U32.to_nat(3), T.len_field(3, v, {==}), vw)
      +w5 = T.view_skip(tb, total, p3, T.field(5, vl), xs1, U32.to_nat(5), T.len_field(5, vl, {==}), vw3)
      +w10 = T.view_skip(tb, total, Nat.add(p3, U32.to_nat(5)), T.field(5, vd), xs2, U32.to_nat(5), T.len_field(5, vd, {==}), w5)
      +w14 = T.view_skip(tb, total, Nat.add(Nat.add(p3, U32.to_nat(5)), U32.to_nat(5)), T.field(4, vc), xs3, U32.to_nat(4), T.len_field(4, vc, {==}), w10)
      +wo = Hd.ord_view(order, tb, total, Hd.hpos(p3), Hd.rbits(rs, taC, X), w14)
      +wr = rbits_view(rs, tb, total, Hd.opos(order, Hd.hpos(p3)), taC, X, f3, wo)
      %Equal.sym(Z.Br & U32, Z.br.take(R.br(tb, total, p, last), 3), (brf(tb, total, p3), B.u32of(T.field(3, v))), T.take_v(d, tb, total, p, last, 3, v, Hd.hbits(nl, nd, order, rs, taC, X), hl, hb, hd, {==}, htc, vw)) : {Z.inf.go(F, Z.inf.head(_, x)) == RHS : Z.Is}
      %Equal.sym(Z.Is, Z.inf.head((brf(tb, total, p3), B.u32of(T.field(3, v))), x), Z.inf.dyn(Z.dyn.read(brf(tb, total, p3)), x, lb), head_dyn(lb, brf(tb, total, p3), x)) : {Z.inf.go(F, _) == RHS : Z.Is}
      %Equal.sym(Z.Br & Z.Mo, Z.dyn.read(brf(tb, total, p3)), (brf(tb, total, ph), Z.MoCodes{H.hf(maxL, ttL, tsL), H.hf(maxD, ttD, tsD)}), Hd.dyn_read(d, tb, total, p3, nl, nd, order, rs, X, maxC, ttC, tsC, taC, maxL, ttL, tsL, maxD, ttD, tsD, accF, nF, prevF, hb, hd, htc, vw3, f1, f2e, f2t, f3, f4, f5, f5n, f6l, f6d)) : {Z.inf.go(F, Z.inf.dyn(_, x, lb)) == RHS : Z.Is}
      L.loop_eq(xs, f, d, maxL, ttL, tsL, taL, maxD, ttD, tsD, taD, x, o, want, olen, lb, tb, total, ph, Some{False{}}, rest, Unit{}, htl, htd, hb, hd, htc, wr, ew, eo, hok, h, limit, hn, n32, e32, hu)

# One block: a head step, then one step per token and end-of-block.
def blk_eq(b: Blk, +f: Nat, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +rest: List<&2, Bool>, -x: Z.Out, +o: String, +want: U32, +olen: Nat, +lp: Bool, hl: R.LsbLast(last), +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, bbits(b, rest)), +ew: {U32.to_nat(want) == String.length(o) : Nat}, +eo: {String.length(o) == olen : Nat}, +hok: BlkOk(b, olen), h: O.Pre(x, o, want), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(L.expand(bxs(b), o)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> {Z.inf.go(Nat.add(1n+L.nsteps(bxs(b)), f), Z.Is{R.br(tb, total, p, last), x, Z.MoHead{}, lp}) == Z.inf.go(f, Z.Is{brf(tb, total, bpos(b, p)), L.run(bxs(b), x), Z.inf.next(blb(b)), blb(b)}) : Z.Is}:
  match b hok:
    case BFix{+xs, +lb} _:
      fix_go(xs, lb, f, d, tb, total, p, last, rest, x, o, want, olen, lp, hl, hb, hd, htc, vw, ew, eo, hok, h, limit, hn, n32, e32, hu, E.fixed_lit(Unit{}), E.fixed_dist(Unit{}))
    case BDyn{+xs, +lb, +nl, +nd, +order, +rs, +taC, +taL, +taD} Tuple{+dw, +tok}:
      dyn_go(xs, lb, nl, nd, order, rs, taC, taL, taD, f, d, tb, total, p, last, rest, x, o, want, olen, lp, hl, hb, hd, htc, vw, ew, eo, dw, tok, h, limit, hn, n32, e32, hu)

# ---- skipping a block's bits

def tbs_view(xs: List<&2, Encode.Token>, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +r: List<&2, Bool>, +olen: Nat, +hok: L.ToksOk(xs, olen, taL, taD), +vw: T.View(tb, total, p, L.tbs(xs, taL, taD, r))) -> T.View(tb, total, L.pos(xs, taL, taD, p), r):
  match xs hok:
    case Nil{} _:
      +v = Tree.read(U32, taL, 256)
      T.view_skip(tb, total, p, T.code(taL, 256), r, L.cl(taL, 256), T.len_field(H.code_l(v), H.code_c(v), S.code_l_le(v)), vw)
    case Con{Encode.Lit{+s}, +t} Tuple{Tuple{+elit, Tuple{+hs, +hnz}}, hr}:
      +v = Tree.read(U32, taL, s)
      tbs_view(t, tb, total, Nat.add(p, L.cl(taL, s)), taL, taD, r, Nat.add(olen, 1n), hr, T.view_skip(tb, total, p, T.code(taL, s), L.tbs(t, taL, taD, r), L.cl(taL, s), T.len_field(H.code_l(v), H.code_c(v), S.code_l_le(v)), vw))
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, +t} Tuple{Tuple{Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+hls, +hnzL}}}}, Tuple{Tuple{+ele, Tuple{+hle, +elv}}, Tuple{Tuple{+e4, Tuple{+hds, +hnzD}}, Tuple{Tuple{+ede, Tuple{+hde, +edv}}, Tuple{+hd1, +hd2}}}}}, hr}:
      +p4 = Nat.add(Nat.add(Nat.add(Nat.add(p, L.cl(taL, ls)), U32.to_nat(le)), L.cl(taD, ds)), U32.to_nat(de))
      tbs_view(t, tb, total, p4, taL, taD, r, Nat.add(olen, L.tlen(Encode.Copy{ls, le, lv, ds, de, dv})), hr, T.copy_view(tb, total, p, taL, taD, ls, le, lv, ds, de, dv, L.tbs(t, taL, taD, r), hle, hde, vw))

def bview(b: Blk, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +r: List<&2, Bool>, +olen: Nat, +hok: BlkOk(b, olen), +vw: T.View(tb, total, p, bbits(b, r))) -> T.View(tb, total, bpos(b, p), r):
  match b hok:
    case BFix{+xs, +lb} _:
      +v = (2 + lu(lb) : U32)
      tbs_view(xs, tb, total, Nat.add(p, U32.to_nat(3)), fxT(), fdT(), r, olen, hok, T.view_skip(tb, total, p, T.field(3, v), L.tbs(xs, fxT(), fdT(), r), U32.to_nat(3), T.len_field(3, v, {==}), vw))
    case BDyn{+xs, +lb, +nl, +nd, +order, +rs, +taC, +taL, +taD} Tuple{BP.DynW{+maxC, +ttC, +tsC, +maxL, +ttL, +tsL, +maxD, +ttD, +tsD, +accF, +nF, +prevF, +f1, +f2e, +f2t, +f3, +f4, +f5, +f5n, +f6l, +f6d, +htl, +htd, +nz}, +tok}:
      +v = (4 + lu(lb) : U32)
      +X = L.tbs(xs, taL, taD, r)
      +p3 = Nat.add(p, U32.to_nat(3))
      +vl = (nl - 257 : U32)
      +vd = (nd - 1 : U32)
      +vc = (U32.from_nat(List.length(&2, U32, order)) - 4 : U32)
      +xs3 = Hd.obits(order, Hd.rbits(rs, taC, X))
      +xs2 = B.app(T.field(4, vc), xs3)
      +xs1 = B.app(T.field(5, vd), xs2)
      +vw3 = T.view_skip(tb, total, p, T.field(3, v), Hd.hbits(nl, nd, order, rs, taC, X), U32.to_nat(3), T.len_field(3, v, {==}), vw)
      +w5 = T.view_skip(tb, total, p3, T.field(5, vl), xs1, U32.to_nat(5), T.len_field(5, vl, {==}), vw3)
      +w10 = T.view_skip(tb, total, Nat.add(p3, U32.to_nat(5)), T.field(5, vd), xs2, U32.to_nat(5), T.len_field(5, vd, {==}), w5)
      +w14 = T.view_skip(tb, total, Nat.add(Nat.add(p3, U32.to_nat(5)), U32.to_nat(5)), T.field(4, vc), xs3, U32.to_nat(4), T.len_field(4, vc, {==}), w10)
      +wo = Hd.ord_view(order, tb, total, Hd.hpos(p3), Hd.rbits(rs, taC, X), w14)
      +wr = rbits_view(rs, tb, total, Hd.opos(order, Hd.hpos(p3)), taC, X, f3, wo)
      tbs_view(xs, tb, total, Hd.rpos(rs, taC, Hd.opos(order, Hd.hpos(p3))), taL, taD, r, olen, tok, wr)

# ---- the stream: blocks, the last one final

# Blocks b, then t; the decoder's state after them.
def sbits(t: List<&2, Blk>, +b: Blk, +r: List<&2, Bool>) -> List<&2, Bool>:
  match t:
    case Nil{}:
      bbits(b, r)
    case Con{+b2, t2}:
      bbits(b, sbits(t2, b2, r))

def sfuel(t: List<&2, Blk>, +b: Blk, +f: Nat) -> Nat:
  match t:
    case Nil{}:
      Nat.add(1n+L.nsteps(bxs(b)), f)
    case Con{+b2, t2}:
      Nat.add(1n+L.nsteps(bxs(b)), sfuel(t2, b2, f))

def spos(t: List<&2, Blk>, +b: Blk, +p: Nat) -> Nat:
  match t:
    case Nil{}:
      bpos(b, p)
    case Con{+b2, t2}:
      spos(t2, b2, bpos(b, p))

def srun(t: List<&2, Blk>, +b: Blk, x: Z.Out) -> Z.Out:
  match t:
    case Nil{}:
      L.run(bxs(b), x)
    case Con{+b2, t2}:
      srun(t2, b2, L.run(bxs(b), x))

def sexp(t: List<&2, Blk>, +b: Blk, +o: String) -> String:
  match t:
    case Nil{}:
      L.expand(bxs(b), o)
    case Con{+b2, t2}:
      sexp(t2, b2, L.expand(bxs(b), o))

def swnt(t: List<&2, Blk>, +b: Blk, +want: U32) -> U32:
  match t:
    case Nil{}:
      L.wnt(bxs(b), want)
    case Con{+b2, t2}:
      swnt(t2, b2, L.wnt(bxs(b), want))

# Each block passed its checks after the bytes before it; only the last is final.
def AllOk(t: List<&2, Blk>, +b: Blk, +o: String) -> Data:
  match t:
    case Nil{}:
      L.And(BlkOk(b, String.length(o)), {blb(b) == True{} : Bool})
    case Con{+b2, t2}:
      L.And(BlkOk(b, String.length(o)), L.And({blb(b) == False{} : Bool}, AllOk(t2, b2, L.expand(bxs(b), o))))

def sexp_ge(t: List<&2, Blk>, +b: Blk, +o: String) -> MNat.le(String.length(L.expand(bxs(b), o)), String.length(sexp(t, b, o))):
  match t:
    case Nil{}:
      MNat.le_refl(String.length(L.expand(bxs(b), o)))
    case Con{+b2, +t2}:
      +o1 = L.expand(bxs(b), o)
      MNat.le_trans(String.length(o1), String.length(L.expand(bxs(b2), o1)), String.length(sexp(t2, b2, o1)), L.expand_ge(bxs(b2), o1), sexp_ge(t2, b2, o1))

def bound_le(+a: Nat, +b: Nat, +limit: Nat, hab: MNat.le(a, b), h: MNat.lt(Nat.add(b, 3n), limit)) -> MNat.lt(Nat.add(a, 3n), limit):
  MNat.lt_of_le_of_lt(Nat.add(a, 3n), Nat.add(b, 3n), limit, MNat.add_le_add_right(a, b, 3n, hab), h)

# The output after the blocks holds everything they expand to.
def str_pre(t: List<&2, Blk>, +b: Blk, -x: Z.Out, +o: String, +want: U32, +ew: {U32.to_nat(want) == String.length(o) : Nat}, +hok: AllOk(t, b, o), h: O.Pre(x, o, want), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(sexp(t, b, o)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> O.Pre(srun(t, b, x), sexp(t, b, o), swnt(t, b, want)) & {U32.to_nat(swnt(t, b, want)) == String.length(sexp(t, b, o)) : Nat}:
  ?TODO
