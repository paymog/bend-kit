# deflate's block writer: block.emit writes the bits of a block that passes its checks.
import Base
import ./bit-proof.bend as B
import ./writer-proof.bend as W
import ./huff-proof.bend as H
import ./tok-proof.bend as T
import ./loop-proof.bend as L
import ./header-proof.bend as Hd
import ./emit-proof.bend as E
import ./block-proof.bend as BP
import ./stream-proof.bend as S
import ./match-proof.bend as P
import ./es-proof.bend as Es
import ./zlib.bend as Z
import ./encode.bend as Encode
import ../lemmas/array.bend as Tree
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- the tokens' facts for the decoder

def lit_256(+c: U32, +s: Tree.Tree<U32>, +j: Nat, +ec: {c == P.byte(s, j) : U32}) -> {U32.is_lt(c, 256) == True{} : Bool}:
  (%Equal.sym(U32, c, P.byte(s, j), ec) : {U32.is_lt(_, 256) == True{} : Bool}; Es.byte_lt(s, j))

def lit_286(+c: U32, +s: Tree.Tree<U32>, +j: Nat, +ec: {c == P.byte(s, j) : U32}) -> MNat.lt(U32.to_nat(c), 286n):
  MNat.lt_trans(U32.to_nat(c), U32.to_nat(256), 286n, P.ult(c, 256, lit_256(c, s, j, ec)), {==})

# Tokens that cover the input, with codes for their symbols, are what the decoder needs.
def fwd_toks(xs: List<&2, Encode.Token>, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +hF: Es.Fwd(xs, j, N, s), +hz: BP.ToksNz(xs, taL, taD)) -> L.ToksOk(xs, j, taL, taD):
  match xs hF hz:
    case Nil{} _ +z:
      z
    case Con{Encode.Lit{+c}, +t} Tuple{+ec, +hr} Tuple{+nz, +hzr}:
      ((lit_256(c, s, j, ec), (lit_286(c, s, j, ec), nz)), fwd_toks(t, Nat.add(j, 1n), N, s, taL, taD, hr, hzr))
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, +t} Tuple{Tuple{Tuple{Tuple{+e1, Tuple{+e2, Tuple{+e3, +hls}}}, Tuple{Tuple{+ele, Tuple{+hle, +elv}}, Tuple{Tuple{+e4, +hds}, Tuple{+ede, Tuple{+hde, +edv}}}}}, Tuple{+hk0, Tuple{+hd0, Tuple{+hdj, +ecp}}}}, +hr} Tuple{+nzl, Tuple{+nzd, +hzr}}:
      ((((e1, (e2, (e3, (hls, nzl)))), ((ele, (hle, elv)), ((e4, (hds, nzd)), ((ede, (hde, edv)), (hd0, hdj)))))), fwd_toks(t, Nat.add(j, U32.to_nat(L.LEN(ls, lv))), N, s, taL, taD, hr, hzr))

# The fixed codes have a code for every symbol the tokens use.
def fix_nz(+taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +lit: {E.nz_b(286n, True{}, taL, 0) == True{} : Bool}, +dist: {E.nz_b(30n, True{}, taD, 0) == True{} : Bool},
    xs: List<&2, Encode.Token>, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +hF: Es.Fwd(xs, j, N, s)) -> BP.ToksNz(xs, taL, taD):
  match xs hF:
    case Nil{} _:
      E.nz_at(286n, taL, 256, {==}, lit)
    case Con{Encode.Lit{+c}, +t} Tuple{+ec, +hr}:
      (E.nz_at(286n, taL, c, lit_286(c, s, j, ec), lit), fix_nz(taL, taD, lit, dist, t, Nat.add(j, 1n), N, s, hr))
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, +t} Tuple{Tuple{Tuple{Tuple{+e1, Tuple{+e2, Tuple{+e3, +hls}}}, Tuple{Tuple{+ele, Tuple{+hle, +elv}}, Tuple{Tuple{+e4, +hds}, Tuple{+ede, Tuple{+hde, +edv}}}}}, Tuple{+hk0, Tuple{+hd0, Tuple{+hdj, +ecp}}}}, +hr}:
      (E.nz_at(286n, taL, ls, hls, lit), (E.nz_at(30n, taD, ds, hds, dist), fix_nz(taL, taD, lit, dist, t, Nat.add(j, U32.to_nat(L.LEN(ls, lv))), N, s, hr)))

# ---- the writer, with the rest of the stream ahead

# The writer holds d, and d then r is the whole stream A.
def WT(-w: Bits.Writer, +d: List<&2, Bool>, +r: List<&2, Bool>, +A: List<&2, Bool>) -> Type:
  W.WS(w, d) & {B.app(d, r) == A : List<&2, Bool>}

def wt_ws(-w: Bits.Writer, +d: List<&2, Bool>, +r: List<&2, Bool>, +A: List<&2, Bool>, h: WT(w, d, r, A)) -> W.WS(w, d):
  match h:
    case Tuple{ws, e}:
      ws

def room_of(+d: List<&2, Bool>, +r: List<&2, Bool>, +A: List<&2, Bool>, +Pw: Nat, +e: {B.app(d, r) == A : List<&2, Bool>}, +hA: MNat.lt(Nat.add(B.len(A), 31n), Pw)) -> MNat.lt(Nat.add(B.len(B.app(d, r)), 31n), Pw):
  (%Equal.sym(List<&2, Bool>, B.app(d, r), A, e) : MNat.lt(Nat.add(B.len(_), 31n), Pw); hA)

def room_pre(+x: List<&2, Bool>, +r: List<&2, Bool>, +A: List<&2, Bool>, +Pw: Nat, +e: {B.app(x, r) == A : List<&2, Bool>}, +hA: MNat.lt(Nat.add(B.len(A), 31n), Pw)) -> MNat.lt(Nat.add(B.len(x), 31n), Pw):
  +hx : MNat.le(B.len(x), B.len(A)) = (
    %e : MNat.le(B.len(x), B.len(_))
    %Equal.sym(Nat, B.len(B.app(x, r)), Nat.add(B.len(x), B.len(r)), B.len_app(x, r)) : MNat.le(B.len(x), _)
    MNat.le_add_right(B.len(x), B.len(r)))
  MNat.lt_of_le_of_lt(Nat.add(B.len(x), 31n), Nat.add(B.len(A), 31n), Pw, MNat.add_le_add_right(B.len(x), B.len(A), 31n, hx), hA)

def wt_put(-w: Bits.Writer, +d: List<&2, Bool>, +n: U32, +v: U32, +r: List<&2, Bool>, +A: List<&2, Bool>, h: WT(w, d, B.app(T.field(n, v), r), A), +hn: MNat.le(U32.to_nat(n), 32n), +n35: Nat, +e35: {n35 == 35n : Nat}, +hA: MNat.lt(Nat.add(B.len(A), 31n), Lemmas.pow2(n35))) -> WT(Bits.Writer.lsb(w, n, v), B.app(d, T.field(n, v)), r, A):
  match h:
    case Tuple{ws, +e}:
      +f = T.field(n, v)
      (E.wput2(w, d, n, v, r, ws, hn, n35, e35, room_of(d, B.app(f, r), A, Lemmas.pow2(n35), e, hA)), Equal.trans(List<&2, Bool>, B.app(B.app(d, f), r), B.app(d, B.app(f, r)), A, B.app_assoc(d, f, r), e))

def tbs_app(xs: List<&2, Encode.Token>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +r: List<&2, Bool>) -> {L.tbs(xs, taL, taD, r) == B.app(L.tbs(xs, taL, taD, Nil{}), r) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      +c = T.code(taL, 256)
      (%Equal.sym(List<&2, Bool>, B.app(c, Nil{}), c, B.app_nil(c)) : {B.app(c, r) == B.app(_, r) : List<&2, Bool>}; {==})
    case Con{Encode.Lit{+s}, +t}:
      +c = T.code(taL, s)
      +X = L.tbs(t, taL, taD, Nil{})
      %Equal.sym(List<&2, Bool>, B.app(B.app(c, X), r), B.app(c, B.app(X, r)), B.app_assoc(c, X, r)) : {B.app(c, L.tbs(t, taL, taD, r)) == _ : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, L.tbs(t, taL, taD, r), B.app(X, r), tbs_app(t, taL, taD, r)) : {B.app(c, _) == B.app(c, B.app(X, r)) : List<&2, Bool>}
      {==}
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, +t}:
      +c1 = T.code(taL, ls)
      +f1 = T.field(le, lv)
      +c2 = T.code(taD, ds)
      +f2 = T.field(de, dv)
      +X = L.tbs(t, taL, taD, Nil{})
      -RL : List<&2, Bool> = B.app(c1, B.app(f1, B.app(c2, B.app(f2, L.tbs(t, taL, taD, r)))))
      %Equal.sym(List<&2, Bool>, B.app(B.app(c1, B.app(f1, B.app(c2, B.app(f2, X)))), r), B.app(c1, B.app(B.app(f1, B.app(c2, B.app(f2, X))), r)), B.app_assoc(c1, B.app(f1, B.app(c2, B.app(f2, X))), r)) : {RL == _ : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.app(B.app(f1, B.app(c2, B.app(f2, X))), r), B.app(f1, B.app(B.app(c2, B.app(f2, X)), r)), B.app_assoc(f1, B.app(c2, B.app(f2, X)), r)) : {RL == B.app(c1, _) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.app(B.app(c2, B.app(f2, X)), r), B.app(c2, B.app(B.app(f2, X), r)), B.app_assoc(c2, B.app(f2, X), r)) : {RL == B.app(c1, B.app(f1, _)) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, B.app(B.app(f2, X), r), B.app(f2, B.app(X, r)), B.app_assoc(f2, X, r)) : {RL == B.app(c1, B.app(f1, B.app(c2, _))) : List<&2, Bool>}
      %Equal.sym(List<&2, Bool>, L.tbs(t, taL, taD, r), B.app(X, r), tbs_app(t, taL, taD, r)) : {B.app(c1, B.app(f1, B.app(c2, B.app(f2, _)))) == B.app(c1, B.app(f1, B.app(c2, B.app(f2, B.app(X, r))))) : List<&2, Bool>}
      {==}

def wt_emit(+xs: List<&2, Encode.Token>, -w: Bits.Writer, +d: List<&2, Bool>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +olen: Nat, +r: List<&2, Bool>, +A: List<&2, Bool>, +hok: L.ToksOk(xs, olen, taL, taD), h: WT(w, d, L.tbs(xs, taL, taD, r), A), +n35: Nat, +e35: {n35 == 35n : Nat}, +hA: MNat.lt(Nat.add(B.len(A), 31n), Lemmas.pow2(n35))) -> WT(Encode.emit(xs, (w, Tree.reify(U32, taL), Tree.reify(U32, taD))), B.app(d, L.tbs(xs, taL, taD, Nil{})), r, A):
  match h:
    case Tuple{ws, +e}:
      +X = L.tbs(xs, taL, taD, Nil{})
      +e1 : {B.app(d, B.app(X, r)) == A : List<&2, Bool>} = (%tbs_app(xs, taL, taD, r) : {B.app(d, _) == A : List<&2, Bool>}; e)
      +e2 : {B.app(B.app(d, X), r) == A : List<&2, Bool>} = Equal.trans(List<&2, Bool>, B.app(B.app(d, X), r), B.app(d, B.app(X, r)), A, B.app_assoc(d, X, r), e1)
      (E.emit_ws(xs, w, d, taL, taD, olen, hok, ws, n35, e35, room_pre(B.app(d, X), r, A, Lemmas.pow2(n35), e2, hA)), e2)

def wt_header(+order: List<&2, U32>, -w: Bits.Writer, +d: List<&2, Bool>, +K: List<&2, Bool>, +A: List<&2, Bool>, h: WT(w, d, Hd.obits(order, K), A), +n35: Nat, +e35: {n35 == 35n : Nat}, +hA: MNat.lt(Nat.add(B.len(A), 31n), Lemmas.pow2(n35))) -> WT(Encode.header(order, w), B.app(d, Hd.obits(order, Nil{})), K, A):
  match h:
    case Tuple{ws, +e}:
      +O = Hd.obits(order, Nil{})
      +e1 : {B.app(d, B.app(O, K)) == A : List<&2, Bool>} = (%BP.obits_app(order, K) : {B.app(d, _) == A : List<&2, Bool>}; e)
      (BP.header_ws(order, w, d, K, ws, n35, e35, room_of(d, Hd.obits(order, K), A, Lemmas.pow2(n35), e, hA)), Equal.trans(List<&2, Bool>, B.app(B.app(d, O), K), B.app(d, B.app(O, K)), A, B.app_assoc(d, O, K), e1))

def wt_runs(+rs: List<&2, Encode.Run>, -w: Bits.Writer, +d: List<&2, Bool>, +taC: Tree.Tree<U32>, +K: List<&2, Bool>, +A: List<&2, Bool>, h: WT(w, d, Hd.rbits(rs, taC, K), A), +hrs: Hd.RunsOk(rs, taC), +n35: Nat, +e35: {n35 == 35n : Nat}, +hA: MNat.lt(Nat.add(B.len(A), 31n), Lemmas.pow2(n35))) -> WT(Encode.runs.write(rs, (w, Tree.reify(U32, taC))), B.app(d, Hd.rbits(rs, taC, Nil{})), K, A):
  match h:
    case Tuple{ws, +e}:
      +R = Hd.rbits(rs, taC, Nil{})
      +e1 : {B.app(d, B.app(R, K)) == A : List<&2, Bool>} = (%BP.rbits_app(rs, taC, K) : {B.app(d, _) == A : List<&2, Bool>}; e)
      (BP.runs_ws(rs, w, d, taC, K, ws, hrs, n35, e35, room_of(d, Hd.rbits(rs, taC, K), A, Lemmas.pow2(n35), e, hA)), Equal.trans(List<&2, Bool>, B.app(B.app(d, R), K), B.app(d, B.app(R, K)), A, B.app_assoc(d, R, K), e1))

# ---- one block

def fix_ws(+taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, el: {Z.fx.arr(9n, 0) == Tree.reify(U32, taL) : Array<U32>}, ed: {Z.fd.arr(5n, 0) == Tree.reify(U32, taD) : Array<U32>},
    +xs: List<&2, Encode.Token>, -w: Bits.Writer, +d: List<&2, Bool>, +lb: Bool, +olen: Nat, +hok: L.ToksOk(xs, olen, taL, taD), h: W.WS(w, d), +n35: Nat, +e35: {n35 == 35n : Nat}, +hA: MNat.lt(Nat.add(B.len(B.app(d, S.bbits(S.BFix{xs, lb, taL, taD}, Nil{}))), 31n), Lemmas.pow2(n35))) -> W.WS(Z.block.fixed(xs, Bits.Writer.lsb(w, 3, (2 + S.lu(lb) : U32))), B.app(d, S.bbits(S.BFix{xs, lb, taL, taD}, Nil{}))):
  +A = B.app(d, S.bbits(S.BFix{xs, lb, taL, taD}, Nil{}))
  +v = (2 + S.lu(lb) : U32)
  +f = T.field(3, v)
  +X = L.tbs(xs, taL, taD, Nil{})
  -w1 : Bits.Writer = Bits.Writer.lsb(w, 3, v)
  h1 = wt_put(w, d, 3, v, X, A, (h, {==}), {==}, n35, e35, hA)
  h2 = wt_emit(xs, w1, B.app(d, f), taL, taD, olen, Nil{}, A, hok, h1, n35, e35, hA)
  %Equal.sym(Array<U32>, Z.fx.arr(9n, 0), Tree.reify(U32, taL), el) : W.WS(Encode.emit(xs, (w1, _, Z.fd.arr(5n, 0))), A)
  %Equal.sym(Array<U32>, Z.fd.arr(5n, 0), Tree.reify(U32, taD), ed) : W.WS(Encode.emit(xs, (w1, Tree.reify(U32, taL), _)), A)
  %B.app_assoc(d, f, X) : W.WS(Encode.emit(xs, (w1, Tree.reify(U32, taL), Tree.reify(U32, taD))), _)
  wt_ws(Encode.emit(xs, (w1, Tree.reify(U32, taL), Tree.reify(U32, taD))), B.app(B.app(d, f), X), Nil{}, A, h2)

def dyn_ws(+xs: List<&2, Encode.Token>, -w: Bits.Writer, +d: List<&2, Bool>, +lb: Bool, +nl: U32, +nd: U32, +cl: List<&2, U32>, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, +taC: Tree.Tree<U32>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +olen: Nat, +hrs: Hd.RunsOk(rs, taC), +hok: L.ToksOk(xs, olen, taL, taD), h: W.WS(w, d), +n35: Nat, +e35: {n35 == 35n : Nat}, +hA: MNat.lt(Nat.add(B.len(B.app(d, S.bbits(S.BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}, Nil{}))), 31n), Lemmas.pow2(n35))) -> W.WS(Encode.dynamic(xs, w, S.lu(lb), Encode.Tables{Tree.reify(U32, taL), Tree.reify(U32, taD), Encode.Header{nl, nd, cl, order, rs}, Tree.reify(U32, taC)}), B.app(d, S.bbits(S.BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}, Nil{}))):
  +A = B.app(d, S.bbits(S.BDyn{xs, lb, nl, nd, order, rs, taC, taL, taD}, Nil{}))
  +v3 = (4 + S.lu(lb) : U32)
  +vl = (nl - 257 : U32)
  +vd = (nd - 1 : U32)
  +vc = (U32.from_nat(List.length(&2, U32, order)) - 4 : U32)
  +f3 = T.field(3, v3)
  +fl = T.field(5, vl)
  +fd = T.field(5, vd)
  +fc = T.field(4, vc)
  +X = L.tbs(xs, taL, taD, Nil{})
  +R = Hd.rbits(rs, taC, X)
  +Q = Hd.obits(order, R)
  +O = Hd.obits(order, Nil{})
  +RN = Hd.rbits(rs, taC, Nil{})
  +d1 = B.app(d, f3)
  +d2 = B.app(d1, fl)
  +d3 = B.app(d2, fd)
  +d4 = B.app(d3, fc)
  +d5 = B.app(d4, O)
  +d6 = B.app(d5, RN)
  -w1 : Bits.Writer = Bits.Writer.lsb(w, 3, v3)
  -w2 : Bits.Writer = Bits.Writer.lsb(w1, 5, vl)
  -w3 : Bits.Writer = Bits.Writer.lsb(w2, 5, vd)
  -w4 : Bits.Writer = Bits.Writer.lsb(w3, 4, vc)
  -w5 : Bits.Writer = Encode.header(order, w4)
  -w6 : Bits.Writer = Encode.runs.write(rs, (w5, Tree.reify(U32, taC)))
  h1 = wt_put(w, d, 3, v3, B.app(fl, B.app(fd, B.app(fc, Q))), A, (h, {==}), {==}, n35, e35, hA)
  h2 = wt_put(w1, d1, 5, vl, B.app(fd, B.app(fc, Q)), A, h1, {==}, n35, e35, hA)
  h3 = wt_put(w2, d2, 5, vd, B.app(fc, Q), A, h2, {==}, n35, e35, hA)
  h4 = wt_put(w3, d3, 4, vc, Q, A, h3, {==}, n35, e35, hA)
  h5 = wt_header(order, w4, d4, R, A, h4, n35, e35, hA)
  h6 = wt_runs(rs, w5, d5, taC, X, A, h5, hrs, n35, e35, hA)
  h7 = wt_emit(xs, w6, d6, taL, taD, olen, Nil{}, A, hok, h6, n35, e35, hA)
  +eq : {B.app(d6, X) == A : List<&2, Bool>} = (
    %Equal.sym(List<&2, Bool>, Hd.obits(order, Hd.rbits(rs, taC, X)), B.app(O, Hd.rbits(rs, taC, X)), BP.obits_app(order, Hd.rbits(rs, taC, X))) : {B.app(d6, X) == B.app(d, B.app(f3, B.app(fl, B.app(fd, B.app(fc, _))))) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, Hd.rbits(rs, taC, X), B.app(RN, X), BP.rbits_app(rs, taC, X)) : {B.app(d6, X) == B.app(d, B.app(f3, B.app(fl, B.app(fd, B.app(fc, B.app(O, _)))))) : List<&2, Bool>}
    %Equal.sym(List<&2, Bool>, B.app(d6, X), B.app(d4, B.app(O, B.app(RN, X))), BP.assoc3(d4, O, RN, X)) : {_ == B.app(d, B.app(f3, B.app(fl, B.app(fd, B.app(fc, B.app(O, B.app(RN, X))))))) : List<&2, Bool>}
    E.assoc4(d, f3, fl, fd, fc, B.app(O, B.app(RN, X))))
  %eq : W.WS(Encode.emit(xs, (w6, Tree.reify(U32, taL), Tree.reify(U32, taD))), _)
  wt_ws(Encode.emit(xs, (w6, Tree.reify(U32, taL), Tree.reify(U32, taD))), B.app(d6, X), Nil{}, A, h7)

# A block written after d: its shape, its facts, and, given room, the writer.
type BlkW<-xs: List<&2, Encode.Token>, -wo: Bits.Writer, -d: List<&2, Bool>, -lb: Bool, -j: Nat, -n35: Nat> is Type:
  BlkW{b: S.Blk, ex: {S.bxs(b) == xs : List<&2, Encode.Token>}, el: {S.blb(b) == lb : Bool}, ok: S.BlkOk(b, j), ws: MNat.lt(Nat.add(B.len(B.app(d, S.bbits(b, Nil{}))), 31n), Lemmas.pow2(n35)) -> W.WS(wo, B.app(d, S.bbits(b, Nil{})))}

def fix_bw(+xs: List<&2, Encode.Token>, -w: Bits.Writer, +d: List<&2, Bool>, +lb: Bool, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +n35: Nat, +e35: {n35 == 35n : Nat}, +hF: Es.Fwd(xs, j, N, s), h: W.WS(w, d)) -> BlkW<xs, Z.block.fixed(xs, Bits.Writer.lsb(w, 3, (2 + S.lu(lb) : U32))), d, lb, j, n35>:
  +taL = E.fx.tree(9n, 0)
  +taD = E.fd.tree(5n, 0)
  +hok = fwd_toks(xs, j, N, s, taL, taD, hF, fix_nz(taL, taD, {==}, {==}, xs, j, N, s, hF))
  BlkW{S.BFix{xs, lb, taL, taD}, {==}, {==}, (S.Fixed{{==}, {==}}, hok),
    hA => fix_ws(taL, taD, E.fx_arr(9n, 0), E.fd_arr(5n, 0), xs, w, d, lb, j, hok, h, n35, e35, hA)}

def dw_nz(-nl: U32, -nd: U32, -order: List<&2, U32>, -rs: List<&2, Encode.Run>, -taC: Tree.Tree<U32>, -taL: Tree.Tree<U32>, -taD: Tree.Tree<U32>, -xs: List<&2, Encode.Token>, +dw: BP.DynW<nl, nd, order, rs, taC, taL, taD, xs>) -> BP.ToksNz(xs, taL, taD):
  match dw:
    case BP.DynW{+maxC, +ttC, +tsC, +maxL, +ttL, +tsL, +maxD, +ttD, +tsD, +accF, +nF, +prevF, +f1, +f2e, +f2t, +f3, +f4, +f5, +f5n, +f6l, +f6d, +htl, +htd, +nz}:
      nz

def dw_runs(-nl: U32, -nd: U32, -order: List<&2, U32>, -rs: List<&2, Encode.Run>, -taC: Tree.Tree<U32>, -taL: Tree.Tree<U32>, -taD: Tree.Tree<U32>, -xs: List<&2, Encode.Token>, +dw: BP.DynW<nl, nd, order, rs, taC, taL, taD, xs>) -> Hd.RunsOk(rs, taC):
  match dw:
    case BP.DynW{+maxC, +ttC, +tsC, +maxL, +ttL, +tsL, +maxD, +ttD, +tsD, +accF, +nF, +prevF, +f1, +f2e, +f2t, +f3, +f4, +f5, +f5n, +f6l, +f6d, +htl, +htd, +nz}:
      f3

def chk_bw(ok: Bool, +nl: U32, +nd: U32, +cl: List<&2, U32>, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, +tL: Tree.Tree<U32>, +tD: Tree.Tree<U32>, +tC: Tree.Tree<U32>, +xs: List<&2, Encode.Token>, -w: Bits.Writer, +d: List<&2, Bool>, +lb: Bool, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +n35: Nat, +e35: {n35 == 35n : Nat}, +eok: {BP.okb(Encode.Header{nl, nd, cl, order, rs}, tL, tD, tC, xs) == ok : Bool}, +hF: Es.Fwd(xs, j, N, s), h: W.WS(w, d)) -> BlkW<xs, Z.block.checked((Encode.Tables{Tree.reify(U32, tL), Tree.reify(U32, tD), Encode.Header{nl, nd, cl, order, rs}, Tree.reify(U32, tC)}, ok), xs, w, S.lu(lb)), d, lb, j, n35>:
  match ok:
    case True{}:
      +dw = BP.okb_facts(nl, nd, cl, order, rs, tL, tD, tC, xs, eok)
      +hok = fwd_toks(xs, j, N, s, tL, tD, hF, dw_nz(nl, nd, order, rs, tC, tL, tD, xs, dw))
      BlkW{S.BDyn{xs, lb, nl, nd, order, rs, tC, tL, tD}, {==}, {==}, (dw, hok), hA => dyn_ws(xs, w, d, lb, nl, nd, cl, order, rs, tC, tL, tD, j, dw_runs(nl, nd, order, rs, tC, tL, tD, xs, dw), hok, h, n35, e35, hA)}
    case False{}:
      fix_bw(xs, w, d, lb, j, N, s, n35, e35, hF, h)

def snap_bw(-l: Array<U32>, -dd: Array<U32>, -a: Array<U32>, +nl: U32, +nd: U32, +cl: List<&2, U32>, +order: List<&2, U32>, +rs: List<&2, Encode.Run>, sl: Tree.Snapshot(U32, l), sd: Tree.Snapshot(U32, dd), sa: Tree.Snapshot(U32, a), +xs: List<&2, Encode.Token>, -w: Bits.Writer, +d: List<&2, Bool>, +lb: Bool, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +n35: Nat, +e35: {n35 == 35n : Nat}, +hF: Es.Fwd(xs, j, N, s), h: W.WS(w, d)) -> BlkW<xs, Z.block.checked(Z.dyn.check(Encode.Tables{l, dd, Encode.Header{nl, nd, cl, order, rs}, a}, xs), xs, w, S.lu(lb)), d, lb, j, n35>:
  match sl sd sa:
    case Tuple{+tL, Tuple{+eL, u1}} Tuple{+tD, Tuple{+eD, u2}} Tuple{+tC, Tuple{+eC, u3}}:
      +HH : Encode.Header = Encode.Header{nl, nd, cl, order, rs}
      +lu = S.lu(lb)
      %eL : BlkW<xs, Z.block.checked(Z.dyn.check(Encode.Tables{_, dd, HH, a}, xs), xs, w, lu), d, lb, j, n35>
      %eD : BlkW<xs, Z.block.checked(Z.dyn.check(Encode.Tables{Tree.reify(U32, tL), _, HH, a}, xs), xs, w, lu), d, lb, j, n35>
      %eC : BlkW<xs, Z.block.checked(Z.dyn.check(Encode.Tables{Tree.reify(U32, tL), Tree.reify(U32, tD), HH, _}, xs), xs, w, lu), d, lb, j, n35>
      %Equal.sym(Encode.Tables & Bool, Z.dyn.check(Encode.Tables{Tree.reify(U32, tL), Tree.reify(U32, tD), HH, Tree.reify(U32, tC)}, xs), (Encode.Tables{Tree.reify(U32, tL), Tree.reify(U32, tD), HH, Tree.reify(U32, tC)}, BP.okb(HH, tL, tD, tC, xs)), BP.check_eq(HH, tL, tD, tC, xs)) : BlkW<xs, Z.block.checked(_, xs, w, lu), d, lb, j, n35>
      chk_bw(BP.okb(HH, tL, tD, tC, xs), nl, nd, cl, order, rs, tL, tD, tC, xs, w, d, lb, j, N, s, n35, e35, {==}, hF, h)

def tab_bw(t: Encode.Tables, +xs: List<&2, Encode.Token>, -w: Bits.Writer, +d: List<&2, Bool>, +lb: Bool, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +n35: Nat, +e35: {n35 == 35n : Nat}, +hF: Es.Fwd(xs, j, N, s), h: W.WS(w, d)) -> BlkW<xs, Z.block.checked(Z.dyn.check(t, xs), xs, w, S.lu(lb)), d, lb, j, n35>:
  match t:
    case Encode.Tables{l, dd, hh, a}:
      match hh:
        case Encode.Header{+nl, +nd, +cl, +order, +rs}:
          snap_bw(l, dd, a, nl, nd, cl, order, rs, Tree.snapshot(U32, l), Tree.snapshot(U32, dd), Tree.snapshot(U32, a), xs, w, d, lb, j, N, s, n35, e35, hF, h)

def dyn_bw(m: Maybe<&1, Encode.Tables>, +xs: List<&2, Encode.Token>, -w: Bits.Writer, +d: List<&2, Bool>, +lb: Bool, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +n35: Nat, +e35: {n35 == 35n : Nat}, +hF: Es.Fwd(xs, j, N, s), h: W.WS(w, d)) -> BlkW<xs, Z.block.dynamic(m, xs, w, S.lu(lb)), d, lb, j, n35>:
  match m:
    case None{}:
      fix_bw(xs, w, d, lb, j, N, s, n35, e35, hF, h)
    case Some{t}:
      tab_bw(t, xs, w, d, lb, j, N, s, n35, e35, hF, h)

def plan_bw(plan: Encode.Plan, +xs: List<&2, Encode.Token>, -w: Bits.Writer, +d: List<&2, Bool>, +lb: Bool, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +n35: Nat, +e35: {n35 == 35n : Nat}, +hF: Es.Fwd(xs, j, N, s), h: W.WS(w, d)) -> BlkW<xs, Z.block.plan(plan, xs, w, S.lu(lb)), d, lb, j, n35>:
  match plan:
    case Encode.Fixed{}:
      fix_bw(xs, w, d, lb, j, N, s, n35, e35, hF, h)
    case Encode.Dynamic{+ll, +dl}:
      dyn_bw(Encode.tables(ll, dl), xs, w, d, lb, j, N, s, n35, e35, hF, h)

# block.emit, whichever codes it picks, writes a block the decoder reads back.
def emit_bw(small: Bool, +xs: List<&2, Encode.Token>, -w: Bits.Writer, +d: List<&2, Bool>, +lb: Bool, +j: Nat, +N: Nat, +s: Tree.Tree<U32>, +n35: Nat, +e35: {n35 == 35n : Nat}, +hF: Es.Fwd(xs, j, N, s), h: W.WS(w, d)) -> BlkW<xs, Z.block.emit(small, xs, w, S.lu(lb)), d, lb, j, n35>:
  match small:
    case True{}:
      fix_bw(xs, w, d, lb, j, N, s, n35, e35, hF, h)
    case False{}:
      plan_bw(Encode.plan(xs), xs, w, d, lb, j, N, s, n35, e35, hF, h)
