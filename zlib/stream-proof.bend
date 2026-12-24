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
import bend-kit-bits@0.5.0.0/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- a block

def lu(lb: Bool) -> U32:
  Bool.pick(U32, lb, 1, 0)

# Keep the fixed trees symbolic when the checker unfolds the block model.
type Fixed<-taL: Tree.Tree<U32>, -taD: Tree.Tree<U32>> is Data:
  Fixed{lit: {E.fx.tree(9n, 0) == taL : Tree.Tree<U32>}, dist: {E.fd.tree(5n, 0) == taD : Tree.Tree<U32>}}

# A block as deflate writes it: fixed codes, or a checked dynamic header and its tables.
type Blk is Data:
  BFix{xs: List<&2, Encode.Token>, lb: Bool, taL: Tree.Tree<U32>, taD: Tree.Tree<U32>}
  BDyn{xs: List<&2, Encode.Token>, lb: Bool, nl: U32, nd: U32, order: List<&2, U32>, rs: List<&2, Encode.Run>, taC: Tree.Tree<U32>, taL: Tree.Tree<U32>, taD: Tree.Tree<U32>}

def bxs(b: Blk) -> List<&2, Encode.Token>:
  match b:
    case BFix{xs, lb, taL, taD}:
      xs
    case BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}:
      xs

def blb(b: Blk) -> Bool:
  match b:
    case BFix{xs, lb, taL, taD}:
      lb
    case BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}:
      lb

# The block's bits, then r.
def bbits(b: Blk, +r: List<&2, Bool>) -> List<&2, Bool>:
  match b:
    case BFix{+xs, +lb, +taL, +taD}:
      B.app(T.field(3, (2 + lu(lb) : U32)), L.tbs(xs, taL, taD, r))
    case BDyn{+xs, +lb, +nl, +nd, +order, +rs, +taC, +taL, +taD}:
      B.app(T.field(3, (4 + lu(lb) : U32)), Hd.hbits(nl, nd, order, rs, taC, L.tbs(xs, taL, taD, r)))

# Where the decoder stands after the block.
def bpos(b: Blk, +p: Nat) -> Nat:
  match b:
    case BFix{+xs, lb, +taL, +taD}:
      L.pos(xs, taL, taD, Nat.add(p, U32.to_nat(3)))
    case BDyn{+xs, lb, nl, nd, +order, +rs, +taC, +taL, +taD}:
      L.pos(xs, taL, taD, Hd.rpos(rs, taC, Hd.opos(order, Hd.hpos(Nat.add(p, U32.to_nat(3))))))

def BlkOk(b: Blk, +olen: Nat) -> Data:
  match b:
    case BFix{+xs, lb, +taL, +taD}:
      L.And(Fixed<taL, taD>, L.ToksOk(xs, olen, taL, taD))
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

def fix_go(+taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +xs: List<&2, Encode.Token>, +lb: Bool, +f: Nat, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +rest: List<&2, Bool>, -x: Z.Out, +o: String, +want: U32, +olen: Nat, +lp: Bool, hl: R.LsbLast(last), +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, bbits(BFix{xs, lb, taL, taD}, rest)), +ew: {U32.to_nat(want) == String.length(o) : Nat}, +eo: {String.length(o) == olen : Nat}, +hok: L.ToksOk(xs, olen, taL, taD), h: O.Pre(x, o, want), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(L.expand(xs, o)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32)), tl: H.Table(Z.fixed.lit(), taL, 286n), td: H.Table(Z.fixed.dist(), taD, 30n)) -> {Z.inf.go(Nat.add(1n+L.nsteps(xs), f), Z.Is{R.br(tb, total, p, last), x, Z.MoHead{}, lp}) == Z.inf.go(f, Z.Is{brf(tb, total, bpos(BFix{xs, lb, taL, taD}, p)), L.run(xs, x), Z.inf.next(lb), lb}) : Z.Is} & L.Post(xs, x, o, want):
  match tl td:
    case Tuple{+maxL, Tuple{+ttL, Tuple{+tsL, Tuple{+el, +htl}}}} Tuple{+maxD, Tuple{+ttD, Tuple{+tsD, Tuple{+ed, +htd}}}}:
      +v = (2 + lu(lb) : U32)
      +X = L.tbs(xs, taL, taD, rest)
      +p3 = Nat.add(p, U32.to_nat(3))
      +F = Nat.add(L.nsteps(xs), f)
      -RHS : Z.Is = Z.inf.go(f, Z.Is{brf(tb, total, bpos(BFix{xs, lb, taL, taD}, p)), L.run(xs, x), Z.inf.next(lb), lb})
      +vw3 = T.view_skip(tb, total, p, T.field(3, v), X, U32.to_nat(3), T.len_field(3, v, {==}), vw)
      %Equal.sym(Z.Br & U32, Z.br.take(R.br(tb, total, p, last), 3), (brf(tb, total, p3), B.u32of(T.field(3, v))), T.take_v(d, tb, total, p, last, 3, v, X, hl, hb, hd, {==}, htc, vw)) : {Z.inf.go(F, Z.inf.head(_, x)) == RHS : Z.Is} & L.Post(xs, x, o, want)
      %Equal.sym(Z.Is, Z.inf.head((brf(tb, total, p3), B.u32of(T.field(3, v))), x), Z.Is{brf(tb, total, p3), x, Z.dyn.mo(Z.fixed.lit(), Z.fixed.dist()), lb}, head_fix(lb, brf(tb, total, p3), x)) : {Z.inf.go(F, _) == RHS : Z.Is} & L.Post(xs, x, o, want)
      %Equal.sym(Maybe<&1, Bits.Huff>, Z.fixed.lit(), Some{H.hf(maxL, ttL, tsL)}, el) : {Z.inf.go(F, Z.Is{brf(tb, total, p3), x, Z.dyn.mo(_, Z.fixed.dist()), lb}) == RHS : Z.Is} & L.Post(xs, x, o, want)
      %Equal.sym(Maybe<&1, Bits.Huff>, Z.fixed.dist(), Some{H.hf(maxD, ttD, tsD)}, ed) : {Z.inf.go(F, Z.Is{brf(tb, total, p3), x, Z.dyn.mo(Some{H.hf(maxL, ttL, tsL)}, _), lb}) == RHS : Z.Is} & L.Post(xs, x, o, want)
      L.loop_eq(xs, f, d, maxL, ttL, tsL, taL, maxD, ttD, tsD, taD, x, o, want, olen, lb, tb, total, p3, Some{False{}}, rest, Unit{}, htl, htd, hb, hd, htc, vw3, ew, eo, hok, h, limit, hn, n32, e32, hu)

def dyn_go(+xs: List<&2, Encode.Token>, +lb: Bool, +nl: U32, +nd: U32, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +f: Nat, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +rest: List<&2, Bool>, -x: Z.Out, +o: String, +want: U32, +olen: Nat, +lp: Bool, hl: R.LsbLast(last), +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, bbits(BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}, rest)), +ew: {U32.to_nat(want) == String.length(o) : Nat}, +eo: {String.length(o) == olen : Nat}, +dw: BP.DynW<nl, nd, order, rs, taC, taL, taD, xs>, +hok: L.ToksOk(xs, olen, taL, taD), h: O.Pre(x, o, want), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(L.expand(xs, o)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> {Z.inf.go(Nat.add(1n+L.nsteps(xs), f), Z.Is{R.br(tb, total, p, last), x, Z.MoHead{}, lp}) == Z.inf.go(f, Z.Is{brf(tb, total, bpos(BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}, p)), L.run(xs, x), Z.inf.next(lb), lb}) : Z.Is} & L.Post(xs, x, o, want):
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
      %Equal.sym(Z.Br & U32, Z.br.take(R.br(tb, total, p, last), 3), (brf(tb, total, p3), B.u32of(T.field(3, v))), T.take_v(d, tb, total, p, last, 3, v, Hd.hbits(nl, nd, order, rs, taC, X), hl, hb, hd, {==}, htc, vw)) : {Z.inf.go(F, Z.inf.head(_, x)) == RHS : Z.Is} & L.Post(xs, x, o, want)
      %Equal.sym(Z.Is, Z.inf.head((brf(tb, total, p3), B.u32of(T.field(3, v))), x), Z.inf.dyn(Z.dyn.read(brf(tb, total, p3)), x, lb), head_dyn(lb, brf(tb, total, p3), x)) : {Z.inf.go(F, _) == RHS : Z.Is} & L.Post(xs, x, o, want)
      %Equal.sym(Z.Br & Z.Mo, Z.dyn.read(brf(tb, total, p3)), (brf(tb, total, ph), Z.MoCodes{H.hf(maxL, ttL, tsL), H.hf(maxD, ttD, tsD)}), Hd.dyn_read(d, tb, total, p3, nl, nd, order, rs, X, maxC, ttC, tsC, taC, maxL, ttL, tsL, maxD, ttD, tsD, accF, nF, prevF, hb, hd, htc, vw3, f1, f2e, f2t, f3, f4, f5, f5n, f6l, f6d)) : {Z.inf.go(F, Z.inf.dyn(_, x, lb)) == RHS : Z.Is} & L.Post(xs, x, o, want)
      L.loop_eq(xs, f, d, maxL, ttL, tsL, taL, maxD, ttD, tsD, taD, x, o, want, olen, lb, tb, total, ph, Some{False{}}, rest, Unit{}, htl, htd, hb, hd, htc, wr, ew, eo, hok, h, limit, hn, n32, e32, hu)

# One block: a head step, then one step per token and end-of-block.
def blk_eq(b: Blk, +f: Nat, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +rest: List<&2, Bool>, -x: Z.Out, +o: String, +want: U32, +olen: Nat, +lp: Bool, hl: R.LsbLast(last), +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, bbits(b, rest)), +ew: {U32.to_nat(want) == String.length(o) : Nat}, +eo: {String.length(o) == olen : Nat}, +hok: BlkOk(b, olen), h: O.Pre(x, o, want), +limit: Nat, +hn: MNat.lt(Nat.add(String.length(L.expand(bxs(b), o)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> {Z.inf.go(Nat.add(1n+L.nsteps(bxs(b)), f), Z.Is{R.br(tb, total, p, last), x, Z.MoHead{}, lp}) == Z.inf.go(f, Z.Is{brf(tb, total, bpos(b, p)), L.run(bxs(b), x), Z.inf.next(blb(b)), blb(b)}) : Z.Is} & L.Post(bxs(b), x, o, want):
  match b hok:
    case BFix{+xs, +lb, +taL, +taD} Tuple{Fixed{+el, +ed}, +tok}:
      fix_go(taL, taD, xs, lb, f, d, tb, total, p, last, rest, x, o, want, olen, lp, hl, hb, hd, htc, vw, ew, eo, tok, h, limit, hn, n32, e32, hu, E.fixed_lit(taL, el), E.fixed_dist(taD, ed))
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
    case BFix{+xs, +lb, +taL, +taD} Tuple{_, +tok}:
      +v = (2 + lu(lb) : U32)
      tbs_view(xs, tb, total, Nat.add(p, U32.to_nat(3)), taL, taD, r, olen, tok, T.view_skip(tb, total, p, T.field(3, v), L.tbs(xs, taL, taD, r), U32.to_nat(3), T.len_field(3, v, {==}), vw))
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

# Chains one block's result into the rest of the stream.
def then(-A: Z.Is, -M: Z.Is, -C: Z.Is, -P: Type, -Q: Type, r: {A == M : Z.Is} & P, k: P -> {M == C : Z.Is} & Q) -> {A == C : Z.Is} & Q:
  match r:
    case Tuple{e, q}:
      L.glue(A, M, C, Q, e, k(q))

# Decoding the blocks' bits ends done, after one head step per block and one step per token and
# end-of-block; the output then holds everything the blocks expand to.
def str_eq(t: List<&2, Blk>, +b: Blk, +f: Nat, +d: Nat, +tb: Tree.Tree<U32>, +total: Nat, +p: Nat, +last: Maybe<&2, Bool>, +rest: List<&2, Bool>, -x: Z.Out, +o: String, +want: U32, +lp: Bool, hl: R.LsbLast(last), +hb: TB.Bal(d, tb), +hd: MNat.lt(d, 31n), +htc: MNat.le(total, TB.cap(d)), +vw: T.View(tb, total, p, sbits(t, b, rest)), +hok: AllOk(t, b, o), hp: O.Pre(x, o, want) & {U32.to_nat(want) == String.length(o) : Nat}, +limit: Nat, +hn: MNat.lt(Nat.add(String.length(sexp(t, b, o)), 3n), limit), +n32: Nat, +e32: {n32 == 32n : Nat}, +hu: MNat.le(limit, Lemmas.pow2(n32))) -> {Z.inf.go(sfuel(t, b, f), Z.Is{R.br(tb, total, p, last), x, Z.MoHead{}, lp}) == Z.inf.go(f, Z.Is{brf(tb, total, spos(t, b, p)), srun(t, b, x), Z.MoDone{}, True{}}) : Z.Is} & O.Pre(srun(t, b, x), sexp(t, b, o), swnt(t, b, want)) & {U32.to_nat(swnt(t, b, want)) == String.length(sexp(t, b, o)) : Nat}:
  match t hok hp:
    case Nil{} Tuple{+hk, +eb} Tuple{h, +ew}:
      %eb : {Z.inf.go(Nat.add(1n+L.nsteps(bxs(b)), f), Z.Is{R.br(tb, total, p, last), x, Z.MoHead{}, lp}) == Z.inf.go(f, Z.Is{brf(tb, total, bpos(b, p)), L.run(bxs(b), x), Z.inf.next(_), _}) : Z.Is} & L.Post(bxs(b), x, o, want)
      blk_eq(b, f, d, tb, total, p, last, rest, x, o, want, String.length(o), lp, hl, hb, hd, htc, vw, ew, {==}, hk, h, limit, hn, n32, e32, hu)
    case Con{+b2, +t2} Tuple{+hk, Tuple{+eb, +hr}} Tuple{h, +ew}:
      +F2 = sfuel(t2, b2, f)
      +r2 = sbits(t2, b2, rest)
      +p1 = bpos(b, p)
      +o1 = L.expand(bxs(b), o)
      +w1 = L.wnt(bxs(b), want)
      -x1 : Z.Out = L.run(bxs(b), x)
      +hn1 : MNat.lt(Nat.add(String.length(o1), 3n), limit) = bound_le(String.length(o1), String.length(sexp(Con{b2, t2}, b, o)), limit, sexp_ge(Con{b2, t2}, b, o), hn)
      +vw2 = bview(b, tb, total, p, r2, String.length(o), hk, vw)
      -A : Z.Is = Z.inf.go(Nat.add(1n+L.nsteps(bxs(b)), F2), Z.Is{R.br(tb, total, p, last), x, Z.MoHead{}, lp})
      -M : Z.Is = Z.inf.go(F2, Z.Is{brf(tb, total, p1), x1, Z.MoHead{}, False{}})
      -C : Z.Is = Z.inf.go(f, Z.Is{brf(tb, total, spos(t2, b2, p1)), srun(t2, b2, x1), Z.MoDone{}, True{}})
      -Q : Type = O.Pre(srun(t2, b2, x1), sexp(t2, b2, o1), swnt(t2, b2, w1)) & {U32.to_nat(swnt(t2, b2, w1)) == String.length(sexp(t2, b2, o1)) : Nat}
      r1 : {A == M : Z.Is} & L.Post(bxs(b), x, o, want) = (%eb : {A == Z.inf.go(F2, Z.Is{brf(tb, total, p1), x1, Z.inf.next(_), _}) : Z.Is} & L.Post(bxs(b), x, o, want); blk_eq(b, F2, d, tb, total, p, last, r2, x, o, want, String.length(o), lp, hl, hb, hd, htc, vw, ew, {==}, hk, h, limit, hn1, n32, e32, hu))
      then(A, M, C, L.Post(bxs(b), x, o, want), Q, r1, q => str_eq(t2, b2, f, d, tb, total, p1, Some{False{}}, rest, x1, o1, w1, False{}, Unit{}, hb, hd, htc, vw2, hr, q, limit, hn, n32, e32, hu))
