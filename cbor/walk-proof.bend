import Base
import ./cbor.bend as Cbor
import ./model.bend as Model
import ./head-model.bend as H
import ./value-model.bend as V
import ./plan-proof.bend as P
import ./encode-model-proof.bend as EM
import ./walk-model.bend as WM
import ./walk-lemmas.bend as WL
import ./cursor-proof.bend as C
import ./head-proof.bend as HP
import ./writer-proof.bend as Writer
import ./grow-proof.bend as Grow
import ./text-proof.bend as TP
import ../bytes/bytes.bend as LocalBytes
import ../lemmas/array.bend as Tree
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

def R(F: Nat, +tr: Tree.Tree<U32>, +n: U32, st: Cbor.St) -> Maybe<&1, Cbor.Val>:
  Cbor.run(F, (Tree.reify(U32, tr), st), n)

def opens(hd: Bool, x: Nat) -> Nat:
  match hd:
    case True{}:
      1n+x
    case False{}:
      x

# Decoder steps from a value's head to the finished value, then F more. hd is False for a container's items.
def steps(m: V.MV, hd: Bool, F: Nat) -> Nat:
  match m:
    case V.MA{Nil{}}:
      opens(hd, F)
    case V.MA{h <> t}:
      opens(hd, steps(h, True{}, 1n+steps(V.MA{t}, False{}, F)))
    case V.MO{Nil{}}:
      opens(hd, F)
    case V.MO{V.ME{k, x} <> t}:
      opens(hd, steps(k, True{}, 1n+steps(x, True{}, 1n+steps(V.MO{t}, False{}, F))))
    case V.MG{n, x}:
      1n+steps(x, True{}, 1n+F)
    case _:
      1n+F

# lhs runs to v finished at some j, where the input continues with tail.
def Ends(-lhs: Maybe<&1, Cbor.Val>, -v: Cbor.Val, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +F: Nat) -> Type:
  &j: U32 -> Sigma<&1, &1, C.Cur(tail, tr, n, j), c => {lhs == R(F, tr, n, Cbor.SDone{v, j, stack}) : Maybe<&1, Cbor.Val>}>

def ends.pre(-a: Maybe<&1, Cbor.Val>, -b: Maybe<&1, Cbor.Val>, -v: Cbor.Val, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, e: {a == b : Maybe<&1, Cbor.Val>}, r: Ends(b, v, stack, tail, tr, n, F)) -> Ends(a, v, stack, tail, tr, n, F):
  match r:
    case Tuple{+j, Tuple{c, e2}}:
      (j, (c, Equal.trans(Maybe<&1, Cbor.Val>, a, b, R(F, tr, n, Cbor.SDone{v, j, stack}), e, e2)))

def ends.val(-lhs: Maybe<&1, Cbor.Val>, -v: Cbor.Val, -w: Cbor.Val, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, e: {v == w : Cbor.Val}, r: Ends(lhs, v, stack, tail, tr, n, F)) -> Ends(lhs, w, stack, tail, tr, n, F):
  %e : Ends(lhs, _, stack, tail, tr, n, F)
  r

# A whole value runs from its head to SDone. A container's items run from the
# open frame (c items left, xs done, reversed) to the finished container.
def Goal(hd: Bool, +m: V.MV, -stack: List<&1, Cbor.Frame>, -xs: List<&1, Cbor.Val>, -kvs: List<&1, Cbor.Val & Cbor.Val>, +c: U32, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat) -> Type:
  match hd:
    case True{}:
      Ends(R(steps(m, True{}, F), tr, n, Cbor.SHead{i, stack}), V.reify(m), stack, tail, tr, n, F)
    case False{}:
      match m:
        case V.MA{items}:
          match items:
            case Nil{}:
              Unit
            case h <> ts:
              {U32.to_nat(c) == 1n+List.length(&2, V.MV, ts) : Nat} -> Ends(R(steps(V.MA{h <> ts}, False{}, F), tr, n, Cbor.SHead{i, Con{Cbor.FArr{c, xs}, stack}}), Cbor.Arr{List.reverse.go(&1, Cbor.Val, xs, V.vals(h <> ts))}, stack, tail, tr, n, F)
        case V.MO{items}:
          match items:
            case Nil{}:
              Unit
            case e <> ts:
              {U32.to_nat(c) == 1n+List.length(&2, V.ME, ts) : Nat} -> Ends(R(steps(V.MO{e <> ts}, False{}, F), tr, n, Cbor.SHead{i, Con{Cbor.FMap{c, kvs}, stack}}), Cbor.Obj{List.reverse.go(&1, Cbor.Val & Cbor.Val, kvs, V.pairs(e <> ts))}, stack, tail, tr, n, F)
        case _:
          Unit

def IH(+m: V.MV, hd: Bool, -stack: List<&1, Cbor.Frame>, -xs: List<&1, Cbor.Val>, -kvs: List<&1, Cbor.Val & Cbor.Val>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +F: Nat) -> Type:
  @+i: U32 -> @+c: U32 -> @+cur: C.Cur(WM.emit(m, hd, tail), tr, n, i) -> Goal(hd, m, stack, xs, kvs, c, tail, tr, n, i, F)

# One head
# --------

def head.eq(+M: U32, +ai: U32, +arg: Cbor.W64, +j: U32, -stack: List<&1, Cbor.Frame>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F2: Nat,
  e: {Cbor.hd.read(U32.is_lt(i, n), Tree.reify(U32, tr), n, i) == (Tree.reify(U32, tr), Some{Cbor.Hd{M, ai, arg, j}}) : Array<U32> & Maybe<&2, Cbor.Hd>}, ne: {U32.is_eq(ai, 31) == False{} : Bool}) ->
  {R(1n+F2, tr, n, Cbor.SHead{i, stack}) == Cbor.run(F2, Cbor.item.def(M, ai, arg, j, Tree.reify(U32, tr), n, stack), n) : Maybe<&1, Cbor.Val>}:
  -A = Tree.reify(U32, tr)
  %Equal.sym(Array<U32> & Maybe<&2, Cbor.Hd>, Cbor.hd.read(U32.is_lt(i, n), A, n, i), (A, Some{Cbor.Hd{M, ai, arg, j}}), e) : {Cbor.run(F2, Cbor.step.head(stack, n, _), n) == Cbor.run(F2, Cbor.item.def(M, ai, arg, j, A, n, stack), n) : Maybe<&1, Cbor.Val>}
  %Equal.sym(Bool, U32.is_eq(ai, 31), False{}, ne) : {Cbor.run(F2, Cbor.item.hd(_, M, ai, arg, j, A, n, stack), n) == Cbor.run(F2, Cbor.item.def(M, ai, arg, j, A, n, stack), n) : Maybe<&1, Cbor.Val>}
  {==}

# A head read at i, then whatever its item does at the cursor after it.
def leaf(+M: U32, +ai: U32, +arg: Cbor.W64, +rest: List<&2, U32>, +tail: List<&2, U32>, -v: Cbor.Val, -stack: List<&1, Cbor.Frame>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F2: Nat, +F: Nat,
  h: HP.HD(M, ai, arg, rest, tr, n, i), ne: {U32.is_eq(ai, 31) == False{} : Bool},
  k: @+j: U32 -> @+cur: C.Cur(rest, tr, n, j) -> Ends(Cbor.run(F2, Cbor.item.def(M, ai, arg, j, Tree.reify(U32, tr), n, stack), n), v, stack, tail, tr, n, F)) ->
  Ends(R(1n+F2, tr, n, Cbor.SHead{i, stack}), v, stack, tail, tr, n, F):
  match h:
    case Tuple{+j, Tuple{e, +cur}}:
      ends.pre(R(1n+F2, tr, n, Cbor.SHead{i, stack}), Cbor.run(F2, Cbor.item.def(M, ai, arg, j, Tree.reify(U32, tr), n, stack), n), v, stack, tail, tr, n, F, head.eq(M, ai, arg, j, stack, tr, n, i, F2, e, ne), k(j, cur))

def here(-lhs: Maybe<&1, Cbor.Val>, -v: Cbor.Val, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +F: Nat, +cur: C.Cur(tail, tr, n, j), e: {lhs == R(F, tr, n, Cbor.SDone{v, j, stack}) : Maybe<&1, Cbor.Val>}) -> Ends(lhs, v, stack, tail, tr, n, F):
  (j, (cur, e))

# Integers and tags
# -----------------

def leaf.u(+major: U32, +v: Cbor.W64, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat, +hm: {U32.and(major, 7) == major : U32},
  +cur: C.Cur(List.append(&2, U32, H.bm(H.uraw(major, v)), tail), tr, n, i), -x: Cbor.Val,
  ex: @+j: U32 -> {Cbor.run(F, Cbor.item.def(major, H.uai(v), v, j, Tree.reify(U32, tr), n, stack), n) == R(F, tr, n, Cbor.SDone{x, j, stack}) : Maybe<&1, Cbor.Val>}) ->
  Ends(R(1n+F, tr, n, Cbor.SHead{i, stack}), x, stack, tail, tr, n, F):
  leaf(major, H.uai(v), v, tail, tail, x, stack, tr, n, i, F, F, HP.head64(major, v, tail, tr, n, i, hm, cur), WL.uai.ne31(v), +j => +c => here(Cbor.run(F, Cbor.item.def(major, H.uai(v), v, j, Tree.reify(U32, tr), n, stack), n), x, stack, tail, tr, n, j, F, c, ex(j)))

def tag.k(+num: Cbor.W64, +x: V.MV, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, +j: U32,
  r: Ends(R(steps(x, True{}, 1n+F), tr, n, Cbor.SHead{j, Con{Cbor.FTag{num}, stack}}), V.reify(x), Con{Cbor.FTag{num}, stack}, tail, tr, n, 1n+F)) ->
  Ends(Cbor.run(steps(x, True{}, 1n+F), Cbor.item.def(6, H.uai(num), num, j, Tree.reify(U32, tr), n, stack), n), Cbor.Tag{num, V.reify(x)}, stack, tail, tr, n, F):
  match r:
    case Tuple{+j1, Tuple{c1, e1}}:
      (j1, (c1, e1))

def tag.whole(+num: Cbor.W64, +x: V.MV, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat,
  +cur: C.Cur(WM.emit(V.MG{num, x}, True{}, tail), tr, n, i), ih: IH(x, True{}, Con{Cbor.FTag{num}, stack}, Nil{}, Nil{}, tail, tr, n, 1n+F)) ->
  Ends(R(steps(V.MG{num, x}, True{}, F), tr, n, Cbor.SHead{i, stack}), Cbor.Tag{num, V.reify(x)}, stack, tail, tr, n, F):
  +X = WM.emit(x, True{}, tail)
  leaf(6, H.uai(num), num, X, tail, Cbor.Tag{num, V.reify(x)}, stack, tr, n, i, steps(x, True{}, 1n+F), F, HP.head64(6, num, X, tr, n, i, {==}, cur), WL.uai.ne31(num),
    +j => +c => tag.k(num, x, stack, tail, tr, n, F, j, ih(j, 0, c)))

# Simple values and floats
# ------------------------

def no.lt24.ge32(+v: U32, es: {U32.is_lt(v, 24) == True{} : Bool}, eb: {U32.is_le(32, v) == True{} : Bool}) -> Empty:
  WL.false_true(MNat.lt_of_le_of_lt(32n, U32.to_nat(v), 24n, HP.le.nat(32, v, eb), HP.lt.nat(v, 24, es)))

def no.ge24.lt20(+v: U32, es: {U32.is_lt(v, 24) == False{} : Bool}, ea: {U32.is_lt(v, 20) == True{} : Bool}) -> Empty:
  +lt : MNat.lt(U32.to_nat(v), 24n) = MNat.lt_trans(U32.to_nat(v), 20n, 24n, HP.lt.nat(v, 20, ea), {==})
  WL.false_true(Equal.trans(Bool, False{}, U32.is_lt(v, 24), True{}, Equal.sym(Bool, U32.is_lt(v, 24), False{}, es), Equal.trans(Bool, U32.is_lt(v, 24), Nat.is_lt(U32.to_nat(v), 24n), True{}, Lemmas.u32_is_lt_nat(v, 24), lt)))

def M7() -> Type:
  Maybe<&1, Cbor.Val>

# Other{v} reads back from its head when the encoder accepts v.
def other.dec(s: Bool, a: Bool, b: Bool, cc: Bool, +v: U32, +es: {U32.is_lt(v, 24) == s : Bool}, +ea: {U32.is_lt(v, 20) == a : Bool}, +eb: {U32.is_le(32, v) == b : Bool}, +ec: {U32.is_le(v, 255) == cc : Bool},
  ok: {Bool.or(a, Bool.and(b, cc)) == True{} : Bool}) -> {Cbor.decode.major7(U32.is_lt(H.hai.small(s, v), 24), H.hai.small(s, v), Cbor.W64{0, v}) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}:
  match s a b cc:
    case True{} True{} b cc:
      %Equal.sym(Bool, U32.is_lt(v, 24), True{}, es) : {Cbor.decode.major7(_, v, Cbor.W64{0, v}) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}
      %Equal.sym(Bool, U32.is_lt(v, 20), True{}, ea) : {Cbor.decode.simple.of(_, v) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}
      {==}
    case True{} False{} True{} cc:
      Empty.absurd({Cbor.decode.major7(U32.is_lt(v, 24), v, Cbor.W64{0, v}) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}, no.lt24.ge32(v, es, eb))
    case True{} False{} False{} cc:
      Empty.absurd({Cbor.decode.major7(U32.is_lt(v, 24), v, Cbor.W64{0, v}) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}, WL.false_true(ok))
    case False{} True{} b cc:
      Empty.absurd({Cbor.decode.major7(U32.is_lt(H.hai.small(False{}, v), 24), H.hai.small(False{}, v), Cbor.W64{0, v}) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}, no.ge24.lt20(v, es, ea))
    case False{} False{} True{} True{}:
      %Equal.sym(Bool, U32.is_le(v, 255), True{}, ec) : {Cbor.decode.major7(U32.is_lt(H.hai.eight(_, v), 24), H.hai.eight(_, v), Cbor.W64{0, v}) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}
      %Equal.sym(Bool, U32.is_le(32, v), True{}, eb) : {Cbor.decode.other(Bool.and(_, U32.is_le(v, 255)), v) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}
      %Equal.sym(Bool, U32.is_le(v, 255), True{}, ec) : {Cbor.decode.other(_, v) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}
      {==}
    case False{} False{} False{} True{}:
      Empty.absurd({Cbor.decode.major7(U32.is_lt(H.hai.small(False{}, v), 24), H.hai.small(False{}, v), Cbor.W64{0, v}) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}, WL.false_true(ok))
    case False{} False{} True{} False{}:
      Empty.absurd({Cbor.decode.major7(U32.is_lt(H.hai.small(False{}, v), 24), H.hai.small(False{}, v), Cbor.W64{0, v}) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}, WL.false_true(ok))
    case False{} False{} False{} False{}:
      Empty.absurd({Cbor.decode.major7(U32.is_lt(H.hai.small(False{}, v), 24), H.hai.small(False{}, v), Cbor.W64{0, v}) == Some{Cbor.Sim{Cbor.Other{v}}} : M7}, WL.false_true(ok))

def lit(+code: U32, -x: Cbor.Val, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat,
  +cur: C.Cur(List.append(&2, U32, H.bm(H.hraw(7, code)), tail), tr, n, i),
  ex: @+j: U32 -> {Cbor.run(F, Cbor.item.def(7, H.hai(code), Cbor.W64{0, code}, j, Tree.reify(U32, tr), n, stack), n) == R(F, tr, n, Cbor.SDone{x, j, stack}) : Maybe<&1, Cbor.Val>}) ->
  Ends(R(1n+F, tr, n, Cbor.SHead{i, stack}), x, stack, tail, tr, n, F):
  leaf(7, H.hai(code), Cbor.W64{0, code}, tail, tail, x, stack, tr, n, i, F, F, HP.head32(7, code, tail, tr, n, i, {==}, cur), WL.hai.ne31(code),
    +j => +c => here(Cbor.run(F, Cbor.item.def(7, H.hai(code), Cbor.W64{0, code}, j, Tree.reify(U32, tr), n, stack), n), x, stack, tail, tr, n, j, F, c, ex(j)))

def other.eq(+v: U32, ok: {Cbor.simple.ok(v) == True{} : Bool}, -stack: List<&1, Cbor.Frame>, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, +j: U32) ->
  {Cbor.run(F, Cbor.item.def(7, H.hai(v), Cbor.W64{0, v}, j, Tree.reify(U32, tr), n, stack), n) == R(F, tr, n, Cbor.SDone{Cbor.Sim{Cbor.Other{v}}, j, stack}) : Maybe<&1, Cbor.Val>}:
  %Equal.sym(M7, Cbor.decode.major7(U32.is_lt(H.hai(v), 24), H.hai(v), Cbor.W64{0, v}), Some{Cbor.Sim{Cbor.Other{v}}},
    other.dec(U32.is_lt(v, 24), U32.is_lt(v, 20), U32.is_le(32, v), U32.is_le(v, 255), v, {==}, {==}, {==}, {==}, ok)) : {Cbor.run(F, (Tree.reify(U32, tr), Cbor.item.simple(_, j, stack)), n) == R(F, tr, n, Cbor.SDone{Cbor.Sim{Cbor.Other{v}}, j, stack}) : Maybe<&1, Cbor.Val>}
  {==}

def leaf.s(+s: Cbor.Simple, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat, ok: V.simple.ok(s), +cur: C.Cur(WM.emit(V.MS{s}, True{}, tail), tr, n, i)) ->
  Ends(R(1n+F, tr, n, Cbor.SHead{i, stack}), Cbor.Sim{s}, stack, tail, tr, n, F):
  match s:
    case Cbor.SFalse{}:
      lit(20, Cbor.Sim{Cbor.SFalse{}}, stack, tail, tr, n, i, F, cur, +j => {==})
    case Cbor.STrue{}:
      lit(21, Cbor.Sim{Cbor.STrue{}}, stack, tail, tr, n, i, F, cur, +j => {==})
    case Cbor.SNull{}:
      lit(22, Cbor.Sim{Cbor.SNull{}}, stack, tail, tr, n, i, F, cur, +j => {==})
    case Cbor.SUndefined{}:
      lit(23, Cbor.Sim{Cbor.SUndefined{}}, stack, tail, tr, n, i, F, cur, +j => {==})
    case Cbor.Other{+v}:
      lit(v, Cbor.Sim{Cbor.Other{v}}, stack, tail, tr, n, i, F, cur, +j => other.eq(v, ok, stack, tr, n, F, j))

def bs4(+b: U32) -> List<&2, U32>:
  [U32.and(U32.shrn(b, 24n), 255), U32.and(U32.shrn(b, 16n), 255), U32.and(U32.shrn(b, 8n), 255), U32.and(b, 255)]

def bs8(+h: U32, +l: U32) -> List<&2, U32>:
  [U32.and(U32.shrn(h, 24n), 255), U32.and(U32.shrn(h, 16n), 255), U32.and(U32.shrn(h, 8n), 255), U32.and(h, 255), U32.and(U32.shrn(l, 24n), 255), U32.and(U32.shrn(l, 16n), 255), U32.and(U32.shrn(l, 8n), 255), U32.and(l, 255)]

def leaf.f(+f: Cbor.Float, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat, ok: V.float.ok(f), +cur: C.Cur(WM.emit(V.MF{f}, True{}, tail), tr, n, i)) ->
  Ends(R(1n+F, tr, n, Cbor.SHead{i, stack}), Cbor.Flt{f}, stack, tail, tr, n, F):
  match f:
    case Cbor.Half{+b}:
      leaf(7, 25, Cbor.W64{0, b}, tail, tail, Cbor.Flt{Cbor.Half{b}}, stack, tr, n, i, F, F, HP.head32.sixteen(True{}, 7, b, tail, tr, n, i, {==}, ok, cur), {==},
        +j => +c => here(Cbor.run(F, Cbor.item.def(7, 25, Cbor.W64{0, b}, j, Tree.reify(U32, tr), n, stack), n), Cbor.Flt{Cbor.Half{b}}, stack, tail, tr, n, j, F, c, {==}))
    case Cbor.Single{+b}:
      leaf(7, 26, Cbor.W64{0, b}, tail, tail, Cbor.Flt{Cbor.Single{b}}, stack, tr, n, i, F, F,
        HP.hd.cong(7, 26, HP.hdw(bs4(b), 0, 0), Cbor.W64{0, b}, tail, tr, n, i, HP.hdw4(b), HP.wide(7, 26, 4, bs4(b), tail, tr, n, i, {==}, {==}, {==}, {==}, {==}, cur)), {==},
        +j => +c => here(Cbor.run(F, Cbor.item.def(7, 26, Cbor.W64{0, b}, j, Tree.reify(U32, tr), n, stack), n), Cbor.Flt{Cbor.Single{b}}, stack, tail, tr, n, j, F, c, {==}))
    case Cbor.Double{Cbor.W64{+hi, +lo}}:
      leaf(7, 27, Cbor.W64{hi, lo}, tail, tail, Cbor.Flt{Cbor.Double{Cbor.W64{hi, lo}}}, stack, tr, n, i, F, F,
        HP.hd.cong(7, 27, HP.hdw(bs8(hi, lo), 0, 0), Cbor.W64{hi, lo}, tail, tr, n, i, HP.hdw8(hi, lo), HP.wide(7, 27, 8, bs8(hi, lo), tail, tr, n, i, {==}, {==}, {==}, {==}, {==}, cur)), {==},
        +j => +c => here(Cbor.run(F, Cbor.item.def(7, 27, Cbor.W64{hi, lo}, j, Tree.reify(U32, tr), n, stack), n), Cbor.Flt{Cbor.Double{Cbor.W64{hi, lo}}}, stack, tail, tr, n, j, F, c, {==}))

# Strings
# -------

def cnt(+xs: List<&2, U32>) -> U32:
  LocalBytes.count(Model.byte.text(xs), 0)

def cnt.len(+xs: List<&2, U32>, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: P.Fits(xs, limit)) -> {U32.to_nat(cnt(xs)) == C.len(xs) : Nat}:
  %Equal.sym(U32, LocalBytes.count(Model.byte.text(xs), 0), Bytes.count(Model.byte.text(xs), 0), Writer.count.same(Model.byte.text(xs), 0)) : {U32.to_nat(_) == C.len(xs) : Nat}
  WL.blen.nat(xs, limit, fit, hu)

def BM() -> Type:
  Array<U32> & Maybe<&1, Bytes.Bytes>

# Copying the payload gives its packed bytes.
def copy(+tx: Bool, +xs: List<&2, U32>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: P.Fits(xs, limit),
  +cj: C.Cur(List.append(&2, U32, xs, tail), tr, n, j)) ->
  {Cbor.bstr.read(tx, Cbor.W64{0, P.blen(xs)}, Tree.reify(U32, tr), n, j) == (Tree.reify(U32, tr), Cbor.bstr.check(tx, Model.pack(xs))) : BM}:
  -A = Tree.reify(U32, tr)
  -RHS = {(A, Cbor.bstr.check(tx, Model.pack(xs))) : BM}
  +bl = P.blen(xs)
  +ebl : {U32.to_nat(bl) == C.len(xs) : Nat} = WL.blen.nat(xs, limit, fit, hu)
  +hf : MNat.le(Nat.add(U32.to_nat(j), U32.to_nat(bl)), U32.to_nat(n)) = (%Equal.sym(Nat, U32.to_nat(bl), C.len(xs), ebl) : MNat.le(Nat.add(U32.to_nat(j), _), U32.to_nat(n)); HP.fits.of.cur(xs, tail, tr, n, j, cj))
  %HP.fits.true(n, j, bl, hf) : {Cbor.bstr.fit(_, tx, A, bl, j) == RHS : BM}
  %Equal.sym(Nat, U32.to_nat(bl), C.len(xs), ebl) : {Cbor.bstr.some(tx, Cbor.w.span.go(_, Bytes.peek(A, j), j, Cbor.w.new())) == RHS : BM}
  %Equal.sym(Array<U32> & Cbor.W, Cbor.w.span.go(C.len(xs), Bytes.peek(A, j), j, Cbor.w.new()), (A, Writer.feed(xs, Cbor.w.new())), C.span(xs, tail, tr, n, j, Cbor.w.new(), cj)) : {Cbor.bstr.some(tx, _) == RHS : BM}
  %Equal.sym(Bytes.Bytes, Cbor.w.done(Writer.feed(xs, Cbor.w.new())), Model.pack(xs), Grow.written(xs, limit, fit, hu)) : {(A, Cbor.bstr.check(tx, _)) == RHS : BM}
  {==}

def str.fin(+tx: Bool, +xs: List<&2, U32>, +j: U32, -stack: List<&1, Cbor.Frame>, +tr: Tree.Tree<U32>) ->
  {Cbor.item.str(tx, j, stack, (Tree.reify(U32, tr), Some{Model.pack(xs)})) == (Tree.reify(U32, tr), Cbor.SDone{Cbor.wrap(tx, Model.pack(xs)), U32.add(j, cnt(xs)), stack}) : Array<U32> & Cbor.St}:
  %Writer.canonical(Model.byte.text(xs)) : {Cbor.item.str(tx, j, stack, (Tree.reify(U32, tr), Some{_})) == (Tree.reify(U32, tr), Cbor.SDone{Cbor.wrap(tx, _), U32.add(j, cnt(xs)), stack}) : Array<U32> & Cbor.St}
  {==}

def str.eq.b(+xs: List<&2, U32>, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: P.Fits(xs, limit),
  +j: U32, +cj: C.Cur(List.append(&2, U32, xs, tail), tr, n, j)) ->
  {Cbor.run(F, Cbor.item.def(2, H.hai(P.blen(xs)), Cbor.W64{0, P.blen(xs)}, j, Tree.reify(U32, tr), n, stack), n) == R(F, tr, n, Cbor.SDone{Cbor.BStr{Model.pack(xs)}, U32.add(j, cnt(xs)), stack}) : M7}:
  -A = Tree.reify(U32, tr)
  -RHS = R(F, tr, n, Cbor.SDone{Cbor.BStr{Model.pack(xs)}, U32.add(j, cnt(xs)), stack})
  %Equal.sym(BM, Cbor.bstr.read(False{}, Cbor.W64{0, P.blen(xs)}, A, n, j), (A, Cbor.bstr.check(False{}, Model.pack(xs))), copy(False{}, xs, tail, tr, n, j, limit, hu, fit, cj)) : {Cbor.run(F, Cbor.item.str(False{}, j, stack, _), n) == RHS : M7}
  %Equal.sym(Array<U32> & Cbor.St, Cbor.item.str(False{}, j, stack, (A, Some{Model.pack(xs)})), (A, Cbor.SDone{Cbor.wrap(False{}, Model.pack(xs)), U32.add(j, cnt(xs)), stack}), str.fin(False{}, xs, j, stack, tr)) : {Cbor.run(F, _, n) == RHS : M7}
  {==}

def str.eq.t(+xs: List<&2, U32>, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: P.Fits(xs, limit),
  okt: {V.snd(Cbor.text.check(Model.pack(xs))) == True{} : Bool}, +j: U32, +cj: C.Cur(List.append(&2, U32, xs, tail), tr, n, j)) ->
  {Cbor.run(F, Cbor.item.def(3, H.hai(P.blen(xs)), Cbor.W64{0, P.blen(xs)}, j, Tree.reify(U32, tr), n, stack), n) == R(F, tr, n, Cbor.SDone{Cbor.TStr{Model.pack(xs)}, U32.add(j, cnt(xs)), stack}) : M7}:
  -A = Tree.reify(U32, tr)
  -RHS = R(F, tr, n, Cbor.SDone{Cbor.TStr{Model.pack(xs)}, U32.add(j, cnt(xs)), stack})
  %Equal.sym(BM, Cbor.bstr.read(True{}, Cbor.W64{0, P.blen(xs)}, A, n, j), (A, Cbor.bstr.check(True{}, Model.pack(xs))), copy(True{}, xs, tail, tr, n, j, limit, hu, fit, cj)) : {Cbor.run(F, Cbor.item.str(True{}, j, stack, _), n) == RHS : M7}
  %Equal.sym(Bytes.Bytes & Bool, Cbor.text.check(Model.pack(xs)), (Model.pack(xs), True{}), TP.text.ok(xs, okt)) : {Cbor.run(F, Cbor.item.str(True{}, j, stack, (A, Cbor.bstr.text(_))), n) == RHS : M7}
  %Equal.sym(Array<U32> & Cbor.St, Cbor.item.str(True{}, j, stack, (A, Some{Model.pack(xs)})), (A, Cbor.SDone{Cbor.wrap(True{}, Model.pack(xs)), U32.add(j, cnt(xs)), stack}), str.fin(True{}, xs, j, stack, tr)) : {Cbor.run(F, _, n) == RHS : M7}
  {==}

def leaf.b(+xs: List<&2, U32>, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: P.Fits(xs, limit),
  +cur: C.Cur(WM.emit(V.MB{xs}, True{}, tail), tr, n, i)) -> Ends(R(1n+F, tr, n, Cbor.SHead{i, stack}), Cbor.BStr{Model.pack(xs)}, stack, tail, tr, n, F):
  +rest = List.append(&2, U32, xs, tail)
  +bl = P.blen(xs)
  leaf(2, H.hai(bl), Cbor.W64{0, bl}, rest, tail, Cbor.BStr{Model.pack(xs)}, stack, tr, n, i, F, F, HP.head32(2, bl, rest, tr, n, i, {==}, cur), WL.hai.ne31(bl),
    +j => +cj => here(Cbor.run(F, Cbor.item.def(2, H.hai(bl), Cbor.W64{0, bl}, j, Tree.reify(U32, tr), n, stack), n), Cbor.BStr{Model.pack(xs)}, stack, tail, tr, n, U32.add(j, cnt(xs)), F,
      C.cur.skip(xs, tail, tr, n, j, cnt(xs), cnt.len(xs, limit, hu, fit), cj), str.eq.b(xs, stack, tail, tr, n, F, limit, hu, fit, j, cj)))

def leaf.t(+xs: List<&2, U32>, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat, +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +fit: P.Fits(xs, limit),
  +okt: {V.snd(Cbor.text.check(Model.pack(xs))) == True{} : Bool}, +cur: C.Cur(WM.emit(V.MT{xs}, True{}, tail), tr, n, i)) -> Ends(R(1n+F, tr, n, Cbor.SHead{i, stack}), Cbor.TStr{Model.pack(xs)}, stack, tail, tr, n, F):
  +rest = List.append(&2, U32, xs, tail)
  +bl = P.blen(xs)
  leaf(3, H.hai(bl), Cbor.W64{0, bl}, rest, tail, Cbor.TStr{Model.pack(xs)}, stack, tr, n, i, F, F, HP.head32(3, bl, rest, tr, n, i, {==}, cur), WL.hai.ne31(bl),
    +j => +cj => here(Cbor.run(F, Cbor.item.def(3, H.hai(bl), Cbor.W64{0, bl}, j, Tree.reify(U32, tr), n, stack), n), Cbor.TStr{Model.pack(xs)}, stack, tail, tr, n, U32.add(j, cnt(xs)), F,
      C.cur.skip(xs, tail, tr, n, j, cnt(xs), cnt.len(xs, limit, hu, fit), cj), str.eq.t(xs, stack, tail, tr, n, F, limit, hu, fit, okt, j, cj)))
