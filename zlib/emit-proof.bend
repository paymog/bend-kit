# deflate's emitters on the bit-stream model: a block's tokens go out as the bits the decoder reads.
import Base
import ./bit-proof.bend as B
import ./tree-proof.bend as TB
import ./writer-proof.bend as W
import ./huff-proof.bend as H
import ./sym-proof.bend as S
import ./tok-proof.bend as T
import ./loop-proof.bend as L
import ./zlib.bend as Z
import ./encode.bend as Encode
import ../lemmas/array.bend as Tree
import bend-kit-bits@0.4.0.2/bits.bend as Bits
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# ---- appending to the stream, with room left for what follows

# The stream after s gains f, then rest; room for all of it covers the write of f.
def wput2(-w: Bits.Writer, +s: List<&2, Bool>, +n: U32, +v: U32, +rest: List<&2, Bool>, h: W.WS(w, s), +hn: MNat.le(U32.to_nat(n), 32n), +n35: Nat, +e35: {n35 == 35n : Nat}, +hr: MNat.lt(Nat.add(B.len(B.app(s, B.app(T.field(n, v), rest))), 31n), Lemmas.pow2(n35))) -> W.WS(Bits.Writer.lsb(w, n, v), B.app(s, T.field(n, v))):
  +f = T.field(n, v)
  +hle : MNat.le(Nat.add(B.len(s), U32.to_nat(n)), B.len(B.app(s, B.app(f, rest)))) = (
    %Equal.sym(Nat, B.len(B.app(s, B.app(f, rest))), Nat.add(B.len(s), B.len(B.app(f, rest))), B.len_app(s, B.app(f, rest))) : MNat.le(Nat.add(B.len(s), U32.to_nat(n)), _)
    %Equal.sym(Nat, B.len(B.app(f, rest)), Nat.add(B.len(f), B.len(rest)), B.len_app(f, rest)) : MNat.le(Nat.add(B.len(s), U32.to_nat(n)), Nat.add(B.len(s), _))
    %Equal.sym(Nat, B.len(f), U32.to_nat(n), T.len_field(n, v, hn)) : MNat.le(Nat.add(B.len(s), U32.to_nat(n)), Nat.add(B.len(s), Nat.add(_, B.len(rest))))
    %MNat.add_assoc(B.len(s), U32.to_nat(n), B.len(rest)) : MNat.le(Nat.add(B.len(s), U32.to_nat(n)), _)
    MNat.le_add_right(Nat.add(B.len(s), U32.to_nat(n)), B.len(rest)))
  +hw : MNat.lt(Nat.add(Nat.add(B.len(s), U32.to_nat(n)), 31n), Lemmas.pow2(n35)) = MNat.lt_of_le_of_lt(Nat.add(Nat.add(B.len(s), U32.to_nat(n)), 31n), Nat.add(B.len(B.app(s, B.app(f, rest))), 31n), Lemmas.pow2(n35), MNat.add_le_add_right(Nat.add(B.len(s), U32.to_nat(n)), B.len(B.app(s, B.app(f, rest))), 31n, hle), hr)
  W.wput(w, s, n, v, h, hn, (%e35 : MNat.lt(Nat.add(Nat.add(B.len(s), U32.to_nat(n)), 31n), Lemmas.pow2(_)); hw))

def room_shift(+s: List<&2, Bool>, +f: List<&2, Bool>, +rest: List<&2, Bool>, +P: Nat, h: MNat.lt(Nat.add(B.len(B.app(s, B.app(f, rest))), 31n), P)) -> MNat.lt(Nat.add(B.len(B.app(B.app(s, f), rest)), 31n), P):
  %Equal.sym(List<&2, Bool>, B.app(B.app(s, f), rest), B.app(s, B.app(f, rest)), B.app_assoc(s, f, rest)) : MNat.lt(Nat.add(B.len(_), 31n), P)
  h

# ---- Encode.emit

def write_eq(-w: Bits.Writer, +ta: Tree.Tree<U32>, +s: U32) -> {Encode.write(w, Tree.reify(U32, ta), s) == (Bits.Writer.lsb(w, H.code_l(Tree.read(U32, ta, s)), H.code_c(Tree.read(U32, ta, s))), Tree.reify(U32, ta)) : Bits.Writer & Array<U32>}:
  %Tree.tree_get(U32, ta, s) : {Encode.write.of(_, w) == (Bits.Writer.lsb(w, H.code_l(Tree.read(U32, ta, s)), H.code_c(Tree.read(U32, ta, s))), Tree.reify(U32, ta)) : Bits.Writer & Array<U32>}
  {==}

def assoc4(+s: List<&2, Bool>, +a: List<&2, Bool>, +b: List<&2, Bool>, +c: List<&2, Bool>, +d: List<&2, Bool>, +x: List<&2, Bool>) -> {B.app(B.app(B.app(B.app(B.app(s, a), b), c), d), x) == B.app(s, B.app(a, B.app(b, B.app(c, B.app(d, x))))) : List<&2, Bool>}:
  +s1 = B.app(s, a)
  +s2 = B.app(s1, b)
  +s3 = B.app(s2, c)
  +dx = B.app(d, x)
  +cdx = B.app(c, dx)
  +bcdx = B.app(b, cdx)
  Equal.trans(List<&2, Bool>, B.app(B.app(s3, d), x), B.app(s3, dx), B.app(s, B.app(a, bcdx)), B.app_assoc(s3, d, x),
    Equal.trans(List<&2, Bool>, B.app(s3, dx), B.app(s2, cdx), B.app(s, B.app(a, bcdx)), B.app_assoc(s2, c, dx),
      Equal.trans(List<&2, Bool>, B.app(s2, cdx), B.app(s1, bcdx), B.app(s, B.app(a, bcdx)), B.app_assoc(s1, b, cdx), B.app_assoc(s, a, bcdx))))

# Encode.emit with code arrays ta: the stream gains the tokens' bits and end-of-block.
def emit_ws(xs: List<&2, Encode.Token>, -w: Bits.Writer, +s: List<&2, Bool>, +taL: Tree.Tree<U32>, +taD: Tree.Tree<U32>, +olen: Nat, +hok: L.ToksOk(xs, olen, taL, taD), h: W.WS(w, s), +n35: Nat, +e35: {n35 == 35n : Nat}, +hr: MNat.lt(Nat.add(B.len(B.app(s, L.tbs(xs, taL, taD, Nil{}))), 31n), Lemmas.pow2(n35))) -> W.WS(Encode.emit(xs, (w, Tree.reify(U32, taL), Tree.reify(U32, taD))), B.app(s, L.tbs(xs, taL, taD, Nil{}))):
  match xs hok:
    case Nil{} _:
      -A : Array<U32> = Tree.reify(U32, taL)
      -D : Array<U32> = Tree.reify(U32, taD)
      +v = Tree.read(U32, taL, 256)
      %Equal.sym(Bits.Writer & Array<U32>, Encode.write(w, A, 256), (Bits.Writer.lsb(w, H.code_l(v), H.code_c(v)), A), write_eq(w, taL, 256)) : W.WS(Encode.emit.end(_), B.app(s, B.app(T.code(taL, 256), Nil{})))
      %Equal.sym(List<&2, Bool>, B.app(T.code(taL, 256), Nil{}), T.code(taL, 256), B.app_nil(T.code(taL, 256))) : W.WS(Bits.Writer.lsb(w, H.code_l(v), H.code_c(v)), B.app(s, _))
      wput2(w, s, H.code_l(v), H.code_c(v), Nil{}, h, S.code_l_le(v), n35, e35, hr)
    case Con{Encode.Lit{+s0}, +t} Tuple{Tuple{+elit, Tuple{+hs, +hnz}}, hr2}:
      -A : Array<U32> = Tree.reify(U32, taL)
      -D : Array<U32> = Tree.reify(U32, taD)
      +v = Tree.read(U32, taL, s0)
      +c = T.code(taL, s0)
      +X = L.tbs(t, taL, taD, Nil{})
      -w1 : Bits.Writer = Bits.Writer.lsb(w, H.code_l(v), H.code_c(v))
      %Equal.sym(Bits.Writer & Array<U32>, Encode.write(w, A, s0), (w1, A), write_eq(w, taL, s0)) : W.WS(Encode.emit(t, Encode.emit.lit(_, D)), B.app(s, B.app(c, X)))
      %B.app_assoc(s, c, X) : W.WS(Encode.emit(t, (w1, A, D)), _)
      emit_ws(t, w1, B.app(s, c), taL, taD, Nat.add(olen, 1n), hr2, wput2(w, s, H.code_l(v), H.code_c(v), X, h, S.code_l_le(v), n35, e35, hr), n35, e35, room_shift(s, c, X, Lemmas.pow2(n35), hr))
    case Con{Encode.Copy{+ls, +le, +lv, +ds, +de, +dv}, +t} Tuple{Tuple{Tuple{+e1, Tuple{+e2, Tuple{+e3, Tuple{+hls, +hnzL}}}}, Tuple{Tuple{+ele, Tuple{+hle, +elv}}, Tuple{Tuple{+e4, Tuple{+hds, +hnzD}}, Tuple{Tuple{+ede, Tuple{+hde, +edv}}, Tuple{+hd1, +hd2}}}}}, hr2}:
      -A : Array<U32> = Tree.reify(U32, taL)
      -D : Array<U32> = Tree.reify(U32, taD)
      +vL = Tree.read(U32, taL, ls)
      +vD = Tree.read(U32, taD, ds)
      +c1 = T.code(taL, ls)
      +f2 = T.field(le, lv)
      +c3 = T.code(taD, ds)
      +f4 = T.field(de, dv)
      +X = L.tbs(t, taL, taD, Nil{})
      +s1 = B.app(s, c1)
      +s2 = B.app(s1, f2)
      +s3 = B.app(s2, c3)
      +s4 = B.app(s3, f4)
      -w1 : Bits.Writer = Bits.Writer.lsb(w, H.code_l(vL), H.code_c(vL))
      -w2 : Bits.Writer = Bits.Writer.lsb(w1, le, lv)
      -w3 : Bits.Writer = Bits.Writer.lsb(w2, H.code_l(vD), H.code_c(vD))
      -w4 : Bits.Writer = Bits.Writer.lsb(w3, de, dv)
      +P = Lemmas.pow2(n35)
      +hr2w = room_shift(s, c1, B.app(f2, B.app(c3, B.app(f4, X))), P, hr)
      +hr3w = room_shift(s1, f2, B.app(c3, B.app(f4, X)), P, hr2w)
      +hr4w = room_shift(s2, c3, B.app(f4, X), P, hr3w)
      +hrt = room_shift(s3, f4, X, P, hr4w)
      h1 = wput2(w, s, H.code_l(vL), H.code_c(vL), B.app(f2, B.app(c3, B.app(f4, X))), h, S.code_l_le(vL), n35, e35, hr)
      h2 = wput2(w1, s1, le, lv, B.app(c3, B.app(f4, X)), h1, hle, n35, e35, hr2w)
      h3 = wput2(w2, s2, H.code_l(vD), H.code_c(vD), B.app(f4, X), h2, S.code_l_le(vD), n35, e35, hr3w)
      h4 = wput2(w3, s3, de, dv, X, h3, hde, n35, e35, hr4w)
      %Equal.sym(Bits.Writer & Array<U32>, Encode.write(w, A, ls), (w1, A), write_eq(w, taL, ls)) : W.WS(Encode.emit(t, Encode.emit.copy(_, D, le, lv, ds, de, dv)), B.app(s, T.cbits(taL, taD, ls, le, lv, ds, de, dv, X)))
      %Equal.sym(Bits.Writer & Array<U32>, Encode.write(w2, D, ds), (w3, D), write_eq(w2, taD, ds)) : W.WS(Encode.emit(t, Encode.emit.dist(_, A, de, dv)), B.app(s, T.cbits(taL, taD, ls, le, lv, ds, de, dv, X)))
      %assoc4(s, c1, f2, c3, f4, X) : W.WS(Encode.emit(t, (w4, A, D)), _)
      emit_ws(t, w4, s4, taL, taD, Nat.add(olen, L.tlen(Encode.Copy{ls, le, lv, ds, de, dv})), hr2, h4, n35, e35, hrt)
