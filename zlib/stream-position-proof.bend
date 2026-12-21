import Base
import ./bit-proof.bend as B
import ./tok-proof.bend as T
import ./huff-proof.bend as H
import ./sym-proof.bend as Sym
import ./loop-proof.bend as L
import ./header-proof.bend as Hd
import ./block-proof.bend as BP
import ./stream-proof.bend as S
import ./encode.bend as E
import ../lemmas/array.bend as Tree
import bend-mathlib@0.8.0.0/nat.bend as N

def advance(+p: Nat, +n: Nat, +a: List<&2, Bool>, +r: List<&2, Bool>, +en: {B.len(a) == n : Nat}) -> {Nat.add(Nat.add(p, n), B.len(r)) == Nat.add(p, B.len(B.app(a, r))) : Nat}:
  %Equal.sym(Nat, B.len(B.app(a, r)), Nat.add(B.len(a), B.len(r)), B.len_app(a, r)) : {Nat.add(Nat.add(p, n), B.len(r)) == Nat.add(p, _) : Nat}
  %en : {Nat.add(Nat.add(p, _), B.len(r)) == Nat.add(p, Nat.add(B.len(a), B.len(r))) : Nat}
  N.add_assoc(p, B.len(a), B.len(r))

def field(+p: Nat, +n: U32, +v: U32, +r: List<&2, Bool>, +hn: N.le(U32.to_nat(n), 32n)) -> {Nat.add(Nat.add(p, U32.to_nat(n)), B.len(r)) == Nat.add(p, B.len(B.app(T.field(n, v), r))) : Nat}:
  advance(p, U32.to_nat(n), T.field(n, v), r, T.len_field(n, v, hn))

def code(+p: Nat, +ta: Tree.Tree<U32>, +s: U32, +r: List<&2, Bool>) -> {Nat.add(Nat.add(p, L.cl(ta, s)), B.len(r)) == Nat.add(p, B.len(B.app(T.code(ta, s), r))) : Nat}:
  +v = Tree.read(U32, ta, s)
  field(p, H.code_l(v), H.code_c(v), r, Sym.code_l_le(v))

def tokens(xs: List<&2, E.Token>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +p: Nat, +r: List<&2, Bool>, +olen: Nat, +ok: L.ToksOk(xs, olen, taL, taD)) -> {Nat.add(L.pos(xs, taL, taD, p), B.len(r)) == Nat.add(p, B.len(L.tbs(xs, taL, taD, r))) : Nat}:
  match xs ok:
    case Nil{} _:
      code(p, taL, 256, r)
    case Con{E.Lit{+s}, +t} Tuple{_, +ht}:
      +next = Nat.add(p, L.cl(taL, s))
      %code(p, taL, s, L.tbs(t, taL, taD, r)) : {Nat.add(L.pos(t, taL, taD, next), B.len(r)) == _ : Nat}
      tokens(t, taL, taD, next, r, Nat.add(olen, 1n), ht)
    case Con{E.Copy{+ls, +le, +lv, +ds, +de, +dv}, +t} Tuple{Tuple{_, Tuple{Tuple{_, Tuple{+hle, _}}, Tuple{_, Tuple{Tuple{_, Tuple{+hde, _}}, _}}}}, +ht}:
      +p1 = Nat.add(p, L.cl(taL, ls))
      +p2 = Nat.add(p1, U32.to_nat(le))
      +p3 = Nat.add(p2, L.cl(taD, ds))
      +p4 = Nat.add(p3, U32.to_nat(de))
      +tail = L.tbs(t, taL, taD, r)
      +fD = B.app(T.field(de, dv), tail)
      +cD = B.app(T.code(taD, ds), fD)
      %code(p, taL, ls, B.app(T.field(le, lv), cD)) : {Nat.add(L.pos(t, taL, taD, p4), B.len(r)) == _ : Nat}
      %field(p1, le, lv, cD, hle) : {Nat.add(L.pos(t, taL, taD, p4), B.len(r)) == _ : Nat}
      %code(p2, taD, ds, fD) : {Nat.add(L.pos(t, taL, taD, p4), B.len(r)) == _ : Nat}
      %field(p3, de, dv, tail, hde) : {Nat.add(L.pos(t, taL, taD, p4), B.len(r)) == _ : Nat}
      tokens(t, taL, taD, p4, r, Nat.add(olen, L.tlen(E.Copy{ls, le, lv, ds, de, dv})), ht)

def order(xs: List<&2, U32>, +p: Nat, +r: List<&2, Bool>) -> {Nat.add(Hd.opos(xs, p), B.len(r)) == Nat.add(p, B.len(Hd.obits(xs, r))) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+v, +t}:
      +next = Nat.add(p, 3n)
      %field(p, 3, v, Hd.obits(t, r), {==}) : {Nat.add(Hd.opos(t, next), B.len(r)) == _ : Nat}
      order(t, next, r)

def runs(rs: List<&2, E.Run>, +taC: Tree.Tree<U32>, +p: Nat, +r: List<&2, Bool>, +ok: Hd.RunsOk(rs, taC)) -> {Nat.add(Hd.rpos(rs, taC, p), B.len(r)) == Nat.add(p, B.len(Hd.rbits(rs, taC, r))) : Nat}:
  match rs ok:
    case Nil{} _:
      {==}
    case Con{E.Run{+s, +n, +v}, +t} Tuple{_, Tuple{+h, Tuple{_, +ht}}}:
      +p1 = Nat.add(p, L.cl(taC, s))
      +p2 = Hd.pe(p1, n)
      +tail = Hd.rbits(t, taC, r)
      %code(p, taC, s, B.app(T.field(n, v), tail)) : {Nat.add(Hd.rpos(t, taC, p2), B.len(r)) == _ : Nat}
      %field(p1, n, v, tail, Hd.le_u(n, 32, h)) : {Nat.add(Hd.rpos(t, taC, p2), B.len(r)) == _ : Nat}
      runs(t, taC, p2, r, ht)

def counts(+p: Nat, +nl: U32, +nd: U32, +orders: List<&2, U32>, +rs: List<&2, E.Run>, +taC: Tree.Tree<U32>, +r: List<&2, Bool>) -> {Nat.add(Hd.hpos(p), B.len(Hd.obits(orders, Hd.rbits(rs, taC, r)))) == Nat.add(p, B.len(Hd.hbits(nl, nd, orders, rs, taC, r))) : Nat}:
  +R = Hd.obits(orders, Hd.rbits(rs, taC, r))
  +cl = (U32.from_nat(List.length(&2, U32, orders)) - 4 : U32)
  +dl = (nd - 1 : U32)
  %field(p, 5, (nl - 257 : U32), B.app(T.field(5, dl), B.app(T.field(4, cl), R)), {==}) : {Nat.add(Hd.hpos(p), B.len(R)) == _ : Nat}
  %field(Nat.add(p, 5n), 5, dl, B.app(T.field(4, cl), R), {==}) : {Nat.add(Hd.hpos(p), B.len(R)) == _ : Nat}
  field(Nat.add(Nat.add(p, 5n), 5n), 4, cl, R, {==})

def block(b: S.Blk, +p: Nat, +r: List<&2, Bool>, +olen: Nat, +ok: S.BlkOk(b, olen)) -> {Nat.add(S.bpos(b, p), B.len(r)) == Nat.add(p, B.len(S.bbits(b, r))) : Nat}:
  match b ok:
    case S.BFix{+xs, +lb, +taL, +taD} Tuple{_, +tok}:
      +next = Nat.add(p, 3n)
      %field(p, 3, (2 + S.lu(lb) : U32), L.tbs(xs, taL, taD, r), {==}) : {Nat.add(L.pos(xs, taL, taD, next), B.len(r)) == _ : Nat}
      tokens(xs, taL, taD, next, r, olen, tok)
    case S.BDyn{+xs, +lb, +nl, +nd, +orders, +rs, +taC, +taL, +taD} Tuple{BP.DynW{maxC, ttC, tsC, maxL, ttL, tsL, maxD, ttD, tsD, accF, nF, prevF, f1, f2e, f2t, +rok, f4, f5, f5n, f6l, f6d, htl, htd, nz}, +tok}:
      +p3 = Nat.add(p, 3n)
      +ph = Hd.hpos(p3)
      +po = Hd.opos(orders, ph)
      +pr = Hd.rpos(rs, taC, po)
      +run = L.tbs(xs, taL, taD, r)
      +end = Nat.add(L.pos(xs, taL, taD, pr), B.len(r))
      %field(p, 3, (4 + S.lu(lb) : U32), Hd.hbits(nl, nd, orders, rs, taC, run), {==}) : {end == _ : Nat}
      %counts(p3, nl, nd, orders, rs, taC, run) : {end == _ : Nat}
      %order(orders, ph, Hd.rbits(rs, taC, run)) : {end == _ : Nat}
      %runs(rs, taC, po, run, rok) : {end == _ : Nat}
      tokens(xs, taL, taD, pr, r, olen, tok)

def stream(t: List<&2, S.Blk>, +b: S.Blk, +p: Nat, +r: List<&2, Bool>, +o: String, +ok: S.AllOk(t, b, o)) -> {Nat.add(S.spos(t, b, p), B.len(r)) == Nat.add(p, B.len(S.sbits(t, b, r))) : Nat}:
  match t ok:
    case Nil{} Tuple{+hb, _}:
      block(b, p, r, String.length(o), hb)
    case Con{+b2, +t2} Tuple{+hb, Tuple{_, +ht}}:
      +next = S.bpos(b, p)
      %block(b, p, S.sbits(t2, b2, r), String.length(o), hb) : {Nat.add(S.spos(t2, b2, next), B.len(r)) == _ : Nat}
      stream(t2, b2, next, r, L.expand(S.bxs(b), o), ht)

def consumed(+t: List<&2, S.Blk>, +b: S.Blk, +p: Nat, +o: String, +ok: S.AllOk(t, b, o)) -> {S.spos(t, b, p) == Nat.add(p, B.len(S.sbits(t, b, Nil{}))) : Nat}:
  +end = S.spos(t, b, p)
  Equal.trans(Nat, end, Nat.add(end, 0n), Nat.add(p, B.len(S.sbits(t, b, Nil{}))), Equal.sym(Nat, Nat.add(end, 0n), end, N.add_zero(end)), stream(t, b, p, Nil{}, o, ok))
