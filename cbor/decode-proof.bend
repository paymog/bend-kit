import Base
import ./cbor.bend as Cbor
import ./model.bend as Model
import ./head-model.bend as H
import ./value-model.bend as V
import ./plan-proof.bend as P
import ./encode-model-proof.bend as EM
import ./walk-model.bend as WM
import ./walk-lemmas.bend as WL
import ./walk-proof.bend as W
import ./cursor-proof.bend as C
import ./writer-proof.bend as Writer
import ../bytes/bytes.bend as LocalBytes
import ../bytes/append-proof.bend as Packed
import ../bytes/reverse-proof.bend as Reverse
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# The step bound
# --------------

# Twice the length.
def dlen(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case c <> r:
      2n+dlen(r)

def dlen.mul(+xs: List<&2, U32>) -> {dlen(xs) == Nat.mul(C.len(xs), 2n) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case c <> +r:
      Equal.cong(Nat, Nat, x => 2n+x, dlen(r), Nat.mul(C.len(r), 2n), dlen.mul(r))

def dlen.ge0(+a: List<&2, U32>, +X: List<&2, U32>) -> MNat.le(dlen(X), dlen(List.append(&2, U32, a, X))):
  match a:
    case Nil{}:
      MNat.le_refl(dlen(X))
    case c <> +r:
      MNat.le_trans(dlen(X), dlen(List.append(&2, U32, r, X)), 2n+dlen(List.append(&2, U32, r, X)), dlen.ge0(r, X), MNat.le_add_left(dlen(List.append(&2, U32, r, X)), 2n))

def dlen.ge(+a: List<&2, U32>, +X: List<&2, U32>, ha: MNat.le(1n, C.len(a))) -> MNat.le(2n+dlen(X), dlen(List.append(&2, U32, a, X))):
  match a:
    case Nil{}:
      Empty.absurd(MNat.le(2n+dlen(X), dlen(X)), WL.false_true(ha))
    case c <> +r:
      dlen.ge0(r, X)

def hb(hd: Bool) -> Nat:
  match hd:
    case True{}:
      1n
    case False{}:
      0n

def hb.le(+hd: Bool, +G: Nat) -> MNat.le(Nat.add(hb(hd), 1n+G), 2n+G):
  match hd:
    case True{}:
      MNat.le_refl(2n+G)
    case False{}:
      MNat.le_succ(1n+G)

def add2(+F: Nat, +d: Nat) -> {Nat.add(F, 2n+d) == 2n+Nat.add(F, d) : Nat}:
  Equal.trans(Nat, Nat.add(F, 2n+d), 1n+Nat.add(F, 1n+d), 2n+Nat.add(F, d), MNat.add_succ(F, 1n+d), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(F, 1n+d), 1n+Nat.add(F, d), MNat.add_succ(F, d)))

# One head step, then G steps that fit F plus two per octet of X.
def head.le(+hd: Bool, +G: Nat, +F: Nat, +d: Nat, +D: Nat, hG: MNat.le(G, Nat.add(F, d)), hD: MNat.le(2n+d, D)) -> MNat.le(Nat.add(hb(hd), 1n+G), Nat.add(F, D)):
  +c : MNat.le(2n+Nat.add(F, d), Nat.add(F, D)) = (%add2(F, d) : MNat.le(_, Nat.add(F, D)); MNat.add_le_add_left(2n+d, D, F, hD))
  MNat.le_trans(Nat.add(hb(hd), 1n+G), 2n+G, Nat.add(F, D), hb.le(hd, G), MNat.le_trans(2n+G, 2n+Nat.add(F, d), Nat.add(F, D), hG, c))

def leaf.le(+hd: Bool, +G: Nat, +F: Nat, +a: List<&2, U32>, +X: List<&2, U32>, hG: MNat.le(G, Nat.add(F, dlen(X))), ha: MNat.le(1n, C.len(a))) -> MNat.le(Nat.add(hb(hd), 1n+G), Nat.add(F, dlen(List.append(&2, U32, a, X)))):
  head.le(hd, G, F, dlen(X), dlen(List.append(&2, U32, a, X)), hG, dlen.ge(a, X, ha))

def cont.le(+hd: Bool, +major: U32, +k: Nat, +S: Nat, +B: List<&2, U32>, +F: Nat, h: MNat.le(S, Nat.add(F, dlen(B)))) -> MNat.le(Nat.add(hb(hd), W.opens(hd, S)), Nat.add(F, dlen(WM.ehead(hd, major, k, B)))):
  match hd:
    case True{}:
      leaf.le(True{}, S, F, H.bm(H.hraw(major, U32.from_nat(k))), B, h, WL.pos.hraw(major, U32.from_nat(k)))
    case False{}:
      h

def grow(+G: Nat, +F: Nat, +xs: List<&2, U32>, +tail: List<&2, U32>, hG: MNat.le(G, Nat.add(F, dlen(tail)))) -> MNat.le(G, Nat.add(F, dlen(List.append(&2, U32, xs, tail)))):
  MNat.le_trans(G, Nat.add(F, dlen(tail)), Nat.add(F, dlen(List.append(&2, U32, xs, tail))), hG, MNat.add_le_add_left(dlen(tail), dlen(List.append(&2, U32, xs, tail)), F, dlen.ge0(xs, tail)))

# Decoding takes at most two steps per octet, less one per whole value.
def bound(+m: V.MV, +hd: Bool, +F: Nat, +G: Nat, +tail: List<&2, U32>, hG: MNat.le(G, Nat.add(F, dlen(tail)))) -> MNat.le(Nat.add(hb(hd), W.steps(m, hd, G)), Nat.add(F, dlen(WM.emit(m, hd, tail)))):
  match m:
    case V.MU{+v}:
      leaf.le(hd, G, F, H.bm(H.uraw(0, v)), tail, hG, WL.pos.uraw(0, v))
    case V.MN{+v}:
      leaf.le(hd, G, F, H.bm(H.uraw(1, v)), tail, hG, WL.pos.uraw(1, v))
    case V.MB{+xs}:
      leaf.le(hd, G, F, H.bm(H.hraw(2, P.blen(xs))), List.append(&2, U32, xs, tail), grow(G, F, xs, tail, hG), WL.pos.hraw(2, P.blen(xs)))
    case V.MT{+xs}:
      leaf.le(hd, G, F, H.bm(H.hraw(3, P.blen(xs))), List.append(&2, U32, xs, tail), grow(G, F, xs, tail, hG), WL.pos.hraw(3, P.blen(xs)))
    case V.MS{+s}:
      leaf.le(hd, G, F, H.bm(H.sraw(s)), tail, hG, WL.pos.sraw(s))
    case V.MF{+f}:
      leaf.le(hd, G, F, H.bm(H.fraw(f)), tail, hG, WL.pos.fraw(f))
    case V.MG{+n, +x}:
      +X = WM.emit(x, True{}, tail)
      +Sx = W.steps(x, True{}, 1n+G)
      head.le(hd, Sx, F, dlen(X), dlen(List.append(&2, U32, H.bm(H.uraw(6, n)), X)), bound(x, True{}, 1n+F, 1n+G, tail, hG), dlen.ge(H.bm(H.uraw(6, n)), X, WL.pos.uraw(6, n)))
    case V.MA{items}:
      match items:
        case Nil{}:
          cont.le(hd, 4, 0n, G, tail, F, hG)
        case +h <> +t:
          +Y = WM.emit(V.MA{t}, False{}, tail)
          +St = W.steps(V.MA{t}, False{}, G)
          cont.le(hd, 4, 1n+EM.mlen(V.MA{t}), W.steps(h, True{}, 1n+St), WM.emit(h, True{}, Y), F, bound(h, True{}, 1n+F, 1n+St, Y, bound(V.MA{t}, False{}, F, G, tail, hG)))
    case V.MO{items}:
      match items:
        case Nil{}:
          cont.le(hd, 5, 0n, G, tail, F, hG)
        case V.ME{+k, +x} <> +t:
          +Z = WM.emit(V.MO{t}, False{}, tail)
          +Y = WM.emit(x, True{}, Z)
          +St = W.steps(V.MO{t}, False{}, G)
          +Sx = W.steps(x, True{}, 1n+St)
          cont.le(hd, 5, 1n+EM.mlen(V.MO{t}), W.steps(k, True{}, 1n+Sx), WM.emit(k, True{}, Y), F,
            bound(k, True{}, 1n+F, 1n+Sx, Y, bound(x, True{}, 1n+F, 1n+St, Z, bound(V.MO{t}, False{}, F, G, tail, hG))))

# More fuel
# ---------

def some.type(m: Maybe<&1, Cbor.Val>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{x}:
      Unit

def none.some(-v: Cbor.Val, h: {None{} == Some{v} : Maybe<&1, Cbor.Val>}) -> Empty:
  %Equal.sym(Maybe<&1, Cbor.Val>, None{}, Some{v}, h) : some.type(_)
  Unit{}

# A decode that answers with f steps answers the same with more.
def mono(f: Nat, +k: Nat, r: Array<U32> & Cbor.St, +len: U32, -v: Cbor.Val, h: {Cbor.run(f, r, len) == Some{v} : Maybe<&1, Cbor.Val>}) -> {Cbor.run(Nat.add(f, k), r, len) == Some{v} : Maybe<&1, Cbor.Val>}:
  match f:
    case 0n:
      Empty.absurd({Cbor.run(k, r, len) == Some{v} : Maybe<&1, Cbor.Val>}, none.some(v, h))
    case 1n+p:
      (a, st) = r
      match st:
        case Cbor.SOk{w}:
          h
        case Cbor.SFail{}:
          Empty.absurd({None{} == Some{v} : Maybe<&1, Cbor.Val>}, none.some(v, h))
        case Cbor.SHead{+i, stack}:
          mono(p, k, Cbor.step.head(stack, len, Cbor.hd.read(U32.is_lt(i, len), a, len, i)), len, v, h)
        case Cbor.SChunk{+i, +text, chunks, stack}:
          mono(p, k, Cbor.step.chunk(text, chunks, stack, len, Cbor.hd.read(U32.is_lt(i, len), a, len, i)), len, v, h)
        case Cbor.SDone{w, +i, stack}:
          mono(p, k, (a, Cbor.done(stack, w, i, len)), len, v, h)

# The round trip over the model
# -----------------------------

def mask.bm(+xs: List<&2, U32>) -> {Packed.mask(Model.byte.text(xs)) == Model.byte.text(H.bm(xs)) : String}:
  match xs:
    case Nil{}:
      {==}
    case +c <> +r:
      Equal.cong(String, String, s => SCon{Chr{Bytes.b8(c)}, s}, Packed.mask(Model.byte.text(r)), Model.byte.text(H.bm(r)), mask.bm(r))

def bm.len(+xs: List<&2, U32>) -> {C.len(H.bm(xs)) == C.len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case c <> +r:
      Equal.cong(Nat, Nat, x => 1n+x, C.len(H.bm(r)), C.len(r), bm.len(r))

# The finished top-level value ends the input and is the answer.
def top(-v: Cbor.Val, +tr: Tree.Tree<U32>, +n: U32, -S: Nat, r: W.Ends(W.R(S, tr, n, Cbor.SHead{0, Nil{}}), v, Nil{}, Nil{}, tr, n, 2n)) -> {W.R(S, tr, n, Cbor.SHead{0, Nil{}}) == Some{v} : Maybe<&1, Cbor.Val>}:
  match r:
    case Tuple{+j, Tuple{cj, e}}:
      +same : {j == n : U32} = Lemmas.u32_to_nat_inj(j, n, C.cur.len(Nil{}, tr, n, j, cj))
      Equal.trans(Maybe<&1, Cbor.Val>, W.R(S, tr, n, Cbor.SHead{0, Nil{}}), W.R(2n, tr, n, Cbor.SDone{v, j, Nil{}}), Some{v}, e,
        (%Equal.sym(U32, j, n, same) : {W.R(2n, tr, n, Cbor.SDone{v, _, Nil{}}) == Some{v} : Maybe<&1, Cbor.Val>}
         %C.eq.refl(n) : {Cbor.run(1n, (Tree.reify(U32, tr), Cbor.done.top(_, v)), n) == Some{v} : Maybe<&1, Cbor.Val>}
         {==}))

# Decoding the encoder's octets of every valid model value gives it back.
def model.decode(+m: V.MV, +limit: Nat, +ok: V.ok(m), +sm: EM.small(m, limit), +fit: MNat.lt(Nat.add(String.length(Model.byte.text(EM.menc(m, True{}))), 3n), limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) ->
  {Cbor.decode(Model.pack(EM.menc(m, True{}))) == Some{V.reify(m)} : Maybe<&1, Cbor.Val>}:
  +E = EM.menc(m, True{})
  +S = Model.byte.text(E)
  +cnt = LocalBytes.count(S, 0)
  +T = Packed.from_string(S)
  +N = U32.to_nat(cnt)
  -v = V.reify(m)
  +ecnt : {N == C.len(E) : Nat} = Equal.trans(Nat, N, String.length(S), C.len(E), Packed.canonical_length(S, limit, fit, hu), WL.text.len(E))
  +eE : {WM.emit(m, True{}, Nil{}) == H.bm(E) : List<&2, U32>} = Equal.trans(List<&2, U32>, WM.emit(m, True{}, Nil{}), List.append(&2, U32, H.bm(E), Nil{}), H.bm(E), Equal.sym(List<&2, U32>, List.append(&2, U32, H.bm(E), Nil{}), WM.emit(m, True{}, Nil{}), WM.emit.eq(m, True{}, Nil{}, ok)), WM.app.nil(H.bm(E)))
  reads : Packed.Reads(Model.byte.text(H.bm(E)), T, 0) = (%mask.bm(E) : Packed.Reads(_, T, 0); Packed.canonical_reads(S, SNil{}, limit, fit, hu))
  +elen : {Nat.add(C.len(H.bm(E)), U32.to_nat(0)) == N : Nat} = (
    %Equal.sym(Nat, Nat.add(C.len(H.bm(E)), 0n), C.len(H.bm(E)), MNat.add_zero(C.len(H.bm(E)))) : {_ == N : Nat}
    %Equal.sym(Nat, C.len(H.bm(E)), C.len(E), bm.len(E)) : {_ == N : Nat}
    Equal.sym(Nat, N, C.len(E), ecnt))
  +cn : C.Canon(T, cnt) = (
    (%Packed.from_bridge(S) : {LocalBytes.canonical(_) == True{} : Bool}; Reverse.canonical_from_string(S, limit, fit, hu)),
    (%Equal.sym(Nat, N, String.length(S), Packed.canonical_length(S, limit, fit, hu)) : MNat.lt(Nat.add(_, 3n), Lemmas.pow2(32n))
     MNat.lt_of_lt_of_le(Nat.add(String.length(S), 3n), limit, Lemmas.pow2(32n), fit, hu)))
  +cur : C.Cur(WM.emit(m, True{}, Nil{}), T, cnt, 0) = (%Equal.sym(List<&2, U32>, WM.emit(m, True{}, Nil{}), H.bm(E), eE) : C.Cur(_, T, cnt, 0); (C.at.reads(H.bm(E), T, 0, reads), (elen, cn)))
  +s0 = W.steps(m, True{}, 2n)
  +fuel = Nat.add(Nat.mul(N, 2n), 2n)
  +done : {W.R(s0, T, cnt, Cbor.SHead{0, Nil{}}) == Some{v} : Maybe<&1, Cbor.Val>} = top(v, T, cnt, s0, W.walk(m, True{}, Nil{}, Nil{}, Nil{}, 0, Nil{}, T, cnt, 0, 2n, limit, hu, ok, sm, cur))
  +D = dlen(WM.emit(m, True{}, Nil{}))
  +eD : {D == Nat.mul(N, 2n) : Nat} = (
    %Equal.sym(Nat, N, C.len(E), ecnt) : {D == Nat.mul(_, 2n) : Nat}
    %bm.len(E) : {D == Nat.mul(_, 2n) : Nat}
    %Equal.sym(List<&2, U32>, WM.emit(m, True{}, Nil{}), H.bm(E), eE) : {dlen(_) == Nat.mul(C.len(H.bm(E)), 2n) : Nat}
    dlen.mul(H.bm(E)))
  +b : MNat.le(1n+s0, 2n+D) = bound(m, True{}, 2n, 2n, Nil{}, {==})
  +hs : MNat.le(s0, fuel) = (
    %Equal.sym(Nat, Nat.add(Nat.mul(N, 2n), 2n), Nat.add(2n, Nat.mul(N, 2n)), MNat.add_comm(Nat.mul(N, 2n), 2n)) : MNat.le(s0, _)
    %eD : MNat.le(s0, 2n+_)
    MNat.le_trans(s0, 1n+s0, 2n+D, MNat.le_succ(s0), b))
  %Writer.canonical(S) : {Cbor.decode(_) == Some{v} : Maybe<&1, Cbor.Val>}
  %MNat.add_sub_of_le(s0, fuel, hs) : {Cbor.run(_, (Tree.reify(U32, T), Cbor.SHead{0, Nil{}}), cnt) == Some{v} : Maybe<&1, Cbor.Val>}
  mono(s0, Nat.sub(fuel, s0), (Tree.reify(U32, T), Cbor.SHead{0, Nil{}}), cnt, v, done)
