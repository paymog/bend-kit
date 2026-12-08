import Base
import ./cbor.bend as Cbor
import ./model.bend as Model
import ./head-model.bend as H
import ./value-model.bend as V
import ./plan-proof.bend as P
import ./encode-model-proof.bend as EM
import ./walk-model.bend as WM
import ./cursor-proof.bend as C
import ./writer-proof.bend as Writer
import ../bytes/append-proof.bend as Packed
import ../bytes/bytes.bend as LocalBytes
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def false_true(e: {False{} == True{} : Bool}) -> Empty:
  %e : Bool.pick(Type, _, Empty, Unit)
  Unit{}

# Additional info is never 31
# ---------------------------

def ne.pick(b: Bool, +x: Nat, +c: Nat, +k: Nat, eb: {Nat.is_eq(x, c) == b : Bool}, h: MNat.lt(x, k), hc: MNat.le(k, c)) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +same : {x == c : Nat} = MNat.eq_of_is_eq(x, c, eb)
      +lt : MNat.lt(c, c) = (%same : MNat.lt(_, c); MNat.lt_of_lt_of_le(x, k, c, h, hc))
      Empty.absurd({True{} == False{} : Bool}, MNat.lt_irrefl(c)(lt))

def ne.of.lt(+x: Nat, +c: Nat, +k: Nat, h: MNat.lt(x, k), hc: MNat.le(k, c)) -> {Nat.is_eq(x, c) == False{} : Bool}:
  ne.pick(Nat.is_eq(x, c), x, c, k, {==}, h, hc)

def lt.nat(+v: U32, +k: U32, h: {U32.is_lt(v, k) == True{} : Bool}) -> MNat.lt(U32.to_nat(v), U32.to_nat(k)):
  %Lemmas.u32_is_lt_nat(v, k) : {_ == True{} : Bool}
  h

def ne.sixteen(fits: Bool) -> {U32.is_eq(H.hai.sixteen(fits), 31) == False{} : Bool}:
  match fits:
    case True{}:
      {==}
    case False{}:
      {==}

def ne.eight(fits: Bool, +v: U32) -> {U32.is_eq(H.hai.eight(fits, v), 31) == False{} : Bool}:
  match fits:
    case True{}:
      {==}
    case False{}:
      ne.sixteen(U32.is_eq(U32.shrn(v, 16n), 0))

def small.ne31(small: Bool, +v: U32, e: {U32.is_lt(v, 24) == small : Bool}) -> {U32.is_eq(H.hai.small(small, v), 31) == False{} : Bool}:
  match small:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(v, 31), Nat.is_eq(U32.to_nat(v), 31n), Lemmas.u32_is_eq_nat(v, 31)) : {_ == False{} : Bool}
      ne.of.lt(U32.to_nat(v), 31n, 24n, lt.nat(v, 24, e), {==})
    case False{}:
      ne.eight(U32.is_le(v, 255), v)



def hai.ne31(+v: U32) -> {U32.is_eq(H.hai(v), 31) == False{} : Bool}:
  small.ne31(U32.is_lt(v, 24), v, {==})

def uai.small.ne31(small: Bool, +lo: U32) -> {U32.is_eq(H.uai.small(small, lo), 31) == False{} : Bool}:
  match small:
    case True{}:
      hai.ne31(lo)
    case False{}:
      {==}

def uai.ne31(+v: Cbor.W64) -> {U32.is_eq(H.uai(v), 31) == False{} : Bool}:
  match v:
    case Cbor.W64{+hi, +lo}:
      uai.small.ne31(U32.is_eq(hi, 0), lo)

# Counts
# ------

def cnt.nz(+k: Nat, h: MNat.lt(1n+k, Lemmas.pow2(32n))) -> {U32.is_eq(U32.from_nat(1n+k), 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.from_nat(1n+k), 0), Nat.is_eq(U32.to_nat(U32.from_nat(1n+k)), 0n), Lemmas.u32_is_eq_nat(U32.from_nat(1n+k), 0)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(1n+k)), 1n+k, Lemmas.u32_to_from_nat(1n+k, h)) : {Nat.is_eq(_, 0n) == False{} : Bool}
  {==}

def cnt.ne1(+k: Nat, h: MNat.lt(2n+k, Lemmas.pow2(32n))) -> {U32.is_eq(U32.from_nat(2n+k), 1) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(U32.from_nat(2n+k), 1), Nat.is_eq(U32.to_nat(U32.from_nat(2n+k)), 1n), Lemmas.u32_is_eq_nat(U32.from_nat(2n+k), 1)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(2n+k)), 2n+k, Lemmas.u32_to_from_nat(2n+k, h)) : {Nat.is_eq(_, 1n) == False{} : Bool}
  {==}

def le0(+x: U32) -> {U32.is_le(0, x) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(0, x), Nat.is_le(0n, U32.to_nat(x)), Lemmas.u32_is_le_nat(0, x)) : {_ == True{} : Bool}
  MNat.zero_le(U32.to_nat(x))

# A count with a known Nat value: never 0, 1 exactly when one item is left, and one less after an item.
def nz.of(+c: U32, +k: Nat, ec: {U32.to_nat(c) == 1n+k : Nat}) -> {U32.is_eq(c, 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(c, 0), Nat.is_eq(U32.to_nat(c), U32.to_nat(0)), Lemmas.u32_is_eq_nat(c, 0)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(c), 1n+k, ec) : {Nat.is_eq(_, 0n) == False{} : Bool}
  {==}

def one.of(+c: U32, ec: {U32.to_nat(c) == 1n : Nat}) -> {U32.is_eq(c, 1) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(c, 1), Nat.is_eq(U32.to_nat(c), U32.to_nat(1)), Lemmas.u32_is_eq_nat(c, 1)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(c), 1n, ec) : {Nat.is_eq(_, 1n) == True{} : Bool}
  {==}

def ne1.of(+c: U32, +k: Nat, ec: {U32.to_nat(c) == 2n+k : Nat}) -> {U32.is_eq(c, 1) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(c, 1), Nat.is_eq(U32.to_nat(c), U32.to_nat(1)), Lemmas.u32_is_eq_nat(c, 1)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(c), 2n+k, ec) : {Nat.is_eq(_, 1n) == False{} : Bool}
  {==}

def dec.of(+c: U32, +k: Nat, +ec: {U32.to_nat(c) == 2n+k : Nat}) -> {U32.to_nat(U32.sub(c, 1)) == 1n+k : Nat}:
  +le1 : MNat.le(U32.to_nat(1), U32.to_nat(c)) = (%Equal.sym(Nat, U32.to_nat(c), 2n+k, ec) : MNat.le(1n, _); {==})
  %Equal.sym(Nat, U32.to_nat(U32.sub(c, 1)), Nat.sub(U32.to_nat(c), U32.to_nat(1)), Lemmas.u32_sub_nat(c, 1, le1)) : {_ == 1n+k : Nat}
  %Equal.sym(Nat, U32.to_nat(c), 2n+k, ec) : {Nat.sub(_, 1n) == 1n+k : Nat}
  {==}

# A count of L items, with R >= L octets after the head at j, passes the decoder's count check.
def cnt.le(+c: U32, +L: Nat, +j: U32, +ln: U32, +R: Nat, ec: {U32.to_nat(c) == L : Nat}, hL: MNat.le(L, R), +e: {Nat.add(R, U32.to_nat(j)) == U32.to_nat(ln) : Nat}) -> {U32.is_le(c, U32.sub(ln, j)) == True{} : Bool}:
  +N = U32.to_nat(ln)
  +J = U32.to_nat(j)
  +hJ : MNat.le(J, N) = (%e : MNat.le(J, _); MNat.le_add_left(J, R))
  +er : {Nat.sub(N, J) == R : Nat} = (%e : {Nat.sub(_, J) == R : Nat}; MNat.add_sub_cancel(R, J))
  %Equal.sym(Bool, U32.is_le(c, U32.sub(ln, j)), Nat.is_le(U32.to_nat(c), U32.to_nat(U32.sub(ln, j))), Lemmas.u32_is_le_nat(c, U32.sub(ln, j))) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(c), L, ec) : {Nat.is_le(_, U32.to_nat(U32.sub(ln, j))) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.sub(ln, j)), Nat.sub(N, J), Lemmas.u32_sub_nat(ln, j, hJ)) : {Nat.is_le(L, _) == True{} : Bool}
  %Equal.sym(Nat, Nat.sub(N, J), R, er) : {Nat.is_le(L, _) == True{} : Bool}
  hL

# Lengths
# -------

def text.len(+xs: List<&2, U32>) -> {String.length(Model.byte.text(xs)) == C.len(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case c <> +r:
      Equal.cong(Nat, Nat, x => 1n+x, String.length(Model.byte.text(r)), C.len(r), text.len(r))

def blen.nat(+xs: List<&2, U32>, +limit: Nat, fit: P.Fits(xs, limit), +hu: MNat.le(limit, Lemmas.pow2(32n))) -> {U32.to_nat(P.blen(xs)) == C.len(xs) : Nat}:
  +s = Model.byte.text(xs)
  %Writer.count.same(s, 0) : {U32.to_nat(_) == C.len(xs) : Nat}
  Equal.trans(Nat, U32.to_nat(LocalBytes.count(s, 0)), String.length(s), C.len(xs), Packed.canonical_length(s, limit, fit, hu), text.len(xs))

def pos16(fits: Bool, +M: U32, +v: U32) -> MNat.le(1n, C.len(H.bm(H.hraw.sixteen(fits, M, v)))):
  match fits:
    case True{}:
      {==}
    case False{}:
      {==}

def pos8(fits: Bool, +M: U32, +v: U32) -> MNat.le(1n, C.len(H.bm(H.hraw.eight(fits, M, v)))):
  match fits:
    case True{}:
      {==}
    case False{}:
      pos16(U32.is_eq(U32.shrn(v, 16n), 0), M, v)

def pos.small(small: Bool, +M: U32, +v: U32) -> MNat.le(1n, C.len(H.bm(H.hraw.small(small, M, v)))):
  match small:
    case True{}:
      {==}
    case False{}:
      pos8(U32.is_le(v, 255), M, v)

def pos.hraw(+M: U32, +v: U32) -> MNat.le(1n, C.len(H.bm(H.hraw(M, v)))):
  pos.small(U32.is_lt(v, 24), M, v)

def pos.uraw.small(small: Bool, +M: U32, +hi: U32, +lo: U32) -> MNat.le(1n, C.len(H.bm(H.uraw.small(small, M, hi, lo)))):
  match small:
    case True{}:
      pos.hraw(M, lo)
    case False{}:
      {==}

def pos.uraw(+M: U32, +v: Cbor.W64) -> MNat.le(1n, C.len(H.bm(H.uraw(M, v)))):
  match v:
    case Cbor.W64{+hi, +lo}:
      pos.uraw.small(U32.is_eq(hi, 0), M, hi, lo)

def pos.sraw(+s: Cbor.Simple) -> MNat.le(1n, C.len(H.bm(H.sraw(s)))):
  match s:
    case Cbor.Other{+v}:
      pos.hraw(7, v)
    case Cbor.SFalse{}:
      {==}
    case Cbor.STrue{}:
      {==}
    case Cbor.SNull{}:
      {==}
    case Cbor.SUndefined{}:
      {==}

def pos.fraw(+f: Cbor.Float) -> MNat.le(1n, C.len(H.bm(H.fraw(f)))):
  match f:
    case Cbor.Half{+b}:
      {==}
    case Cbor.Single{+b}:
      {==}
    case Cbor.Double{Cbor.W64{+hi, +lo}}:
      {==}

def app.ge(+a: List<&2, U32>, +X: List<&2, U32>, +tail: List<&2, U32>, ha: MNat.le(1n, C.len(a)), hX: MNat.le(C.len(tail), C.len(X))) -> MNat.le(1n+C.len(tail), C.len(List.append(&2, U32, a, X))):
  %Equal.sym(Nat, C.len(List.append(&2, U32, a, X)), Nat.add(C.len(a), C.len(X)), C.len.append(a, X)) : MNat.le(1n+C.len(tail), _)
  MNat.add_le_add(1n, C.len(tail), C.len(a), C.len(X), ha, hX)

def app.ge0(+a: List<&2, U32>, +X: List<&2, U32>, +tail: List<&2, U32>, hX: MNat.le(C.len(tail), C.len(X))) -> MNat.le(C.len(tail), C.len(List.append(&2, U32, a, X))):
  %Equal.sym(Nat, C.len(List.append(&2, U32, a, X)), Nat.add(C.len(a), C.len(X)), C.len.append(a, X)) : MNat.le(C.len(tail), _)
  MNat.le_trans(C.len(tail), C.len(X), Nat.add(C.len(a), C.len(X)), hX, MNat.le_add_left(C.len(X), C.len(a)))

def wt(+m: V.MV, hd: Bool) -> Nat:
  match hd:
    case True{}:
      1n
    case False{}:
      EM.mlen(m)

def leaf.len(hd: Bool, +m: V.MV, +a: List<&2, U32>, +X: List<&2, U32>, +tail: List<&2, U32>, em: {EM.mlen(m) == 0n : Nat}, ha: MNat.le(1n, C.len(a)), hX: MNat.le(C.len(tail), C.len(X))) ->
  MNat.le(Nat.add(wt(m, hd), C.len(tail)), C.len(List.append(&2, U32, a, X))):
  match hd:
    case True{}:
      app.ge(a, X, tail, ha, hX)
    case False{}:
      %Equal.sym(Nat, EM.mlen(m), 0n, em) : MNat.le(Nat.add(_, C.len(tail)), C.len(List.append(&2, U32, a, X)))
      app.ge0(a, X, tail, hX)

def le.succ(+x: Nat, +y: Nat, h: MNat.le(1n+x, y)) -> MNat.le(x, y):
  MNat.le_trans(x, 1n+x, y, MNat.le_succ(x), h)

def cons.len(hd: Bool, +m: V.MV, +major: U32, +k: Nat, +B: List<&2, U32>, +tail: List<&2, U32>, hm: {EM.mlen(m) == 1n+k : Nat}, lb: MNat.le(1n+Nat.add(k, C.len(tail)), C.len(B))) ->
  MNat.le(Nat.add(wt(m, hd), C.len(tail)), C.len(WM.ehead(hd, major, 1n+k, B))):
  match hd:
    case True{}:
      app.ge(H.bm(H.hraw(major, U32.from_nat(1n+k))), B, tail, pos.hraw(major, U32.from_nat(1n+k)), MNat.le_trans(C.len(tail), Nat.add(k, C.len(tail)), C.len(B), MNat.le_add_left(C.len(tail), k), le.succ(Nat.add(k, C.len(tail)), C.len(B), lb)))
    case False{}:
      %Equal.sym(Nat, EM.mlen(m), 1n+k, hm) : MNat.le(Nat.add(_, C.len(tail)), C.len(B))
      lb

# Every value emits an octet, and a container tail one per item.
def emit.len(+m: V.MV, hd: Bool, +tail: List<&2, U32>) -> MNat.le(Nat.add(wt(m, hd), C.len(tail)), C.len(WM.emit(m, hd, tail))):
  match m:
    case V.MU{+v}:
      leaf.len(hd, V.MU{v}, H.bm(H.uraw(0, v)), tail, tail, {==}, pos.uraw(0, v), MNat.le_refl(C.len(tail)))
    case V.MN{+v}:
      leaf.len(hd, V.MN{v}, H.bm(H.uraw(1, v)), tail, tail, {==}, pos.uraw(1, v), MNat.le_refl(C.len(tail)))
    case V.MB{+xs}:
      leaf.len(hd, V.MB{xs}, H.bm(H.hraw(2, P.blen(xs))), List.append(&2, U32, xs, tail), tail, {==}, pos.hraw(2, P.blen(xs)), app.ge0(xs, tail, tail, MNat.le_refl(C.len(tail))))
    case V.MT{+xs}:
      leaf.len(hd, V.MT{xs}, H.bm(H.hraw(3, P.blen(xs))), List.append(&2, U32, xs, tail), tail, {==}, pos.hraw(3, P.blen(xs)), app.ge0(xs, tail, tail, MNat.le_refl(C.len(tail))))
    case V.MS{+s}:
      leaf.len(hd, V.MS{s}, H.bm(H.sraw(s)), tail, tail, {==}, pos.sraw(s), MNat.le_refl(C.len(tail)))
    case V.MF{+f}:
      leaf.len(hd, V.MF{f}, H.bm(H.fraw(f)), tail, tail, {==}, pos.fraw(f), MNat.le_refl(C.len(tail)))
    case V.MG{+n, +x}:
      +X = WM.emit(x, True{}, tail)
      leaf.len(hd, V.MG{n, x}, H.bm(H.uraw(6, n)), X, tail, {==}, pos.uraw(6, n), le.succ(C.len(tail), C.len(X), emit.len(x, True{}, tail)))
    case V.MA{items}:
      match items:
        case Nil{}:
          match hd:
            case True{}:
              MNat.le_refl(1n+C.len(tail))
            case False{}:
              MNat.le_refl(C.len(tail))
        case +h <> +t:
          +k = EM.mlen(V.MA{t})
          +Y = WM.emit(V.MA{t}, False{}, tail)
          +B = WM.emit(h, True{}, Y)
          cons.len(hd, V.MA{h <> t}, 4, k, B, tail, {==}, MNat.le_trans(1n+Nat.add(k, C.len(tail)), 1n+C.len(Y), C.len(B), MNat.succ_le_succ(Nat.add(k, C.len(tail)), C.len(Y), emit.len(V.MA{t}, False{}, tail)), emit.len(h, True{}, Y)))
    case V.MO{items}:
      match items:
        case Nil{}:
          match hd:
            case True{}:
              MNat.le_refl(1n+C.len(tail))
            case False{}:
              MNat.le_refl(C.len(tail))
        case V.ME{+k, +x} <> +t:
          +c = EM.mlen(V.MO{t})
          +Z = WM.emit(V.MO{t}, False{}, tail)
          +Y = WM.emit(x, True{}, Z)
          +B = WM.emit(k, True{}, Y)
          +lz : MNat.le(1n+Nat.add(c, C.len(tail)), C.len(Y)) = MNat.le_trans(1n+Nat.add(c, C.len(tail)), 1n+C.len(Z), C.len(Y), MNat.succ_le_succ(Nat.add(c, C.len(tail)), C.len(Z), emit.len(V.MO{t}, False{}, tail)), emit.len(x, True{}, Z))
          cons.len(hd, V.MO{V.ME{k, x} <> t}, 5, c, B, tail, {==}, MNat.le_trans(1n+Nat.add(c, C.len(tail)), C.len(Y), C.len(B), lz, le.succ(C.len(Y), C.len(B), emit.len(k, True{}, Y))))
