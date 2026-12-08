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

# Containers
# ----------

def arr.empty(-stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat, +cur: C.Cur(WM.emit(V.MA{Nil{}}, True{}, tail), tr, n, i)) ->
  Ends(R(1n+F, tr, n, Cbor.SHead{i, stack}), Cbor.Arr{Nil{}}, stack, tail, tr, n, F):
  +c0 = U32.from_nat(0n)
  leaf(4, H.hai(c0), Cbor.W64{0, c0}, tail, tail, Cbor.Arr{Nil{}}, stack, tr, n, i, F, F, HP.head32(4, c0, tail, tr, n, i, {==}, cur), WL.hai.ne31(c0),
    +j => +cj => here(Cbor.run(F, Cbor.item.def(4, H.hai(c0), Cbor.W64{0, c0}, j, Tree.reify(U32, tr), n, stack), n), Cbor.Arr{Nil{}}, stack, tail, tr, n, j, F, cj,
      (%Equal.sym(Bool, U32.is_le(0, U32.sub(n, j)), True{}, WL.le0(U32.sub(n, j))) : {Cbor.run(F, (Tree.reify(U32, tr), Cbor.item.count(_, False{}, c0, j, stack)), n) == R(F, tr, n, Cbor.SDone{Cbor.Arr{Nil{}}, j, stack}) : M7}; {==})))

def obj.empty(-stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat, +cur: C.Cur(WM.emit(V.MO{Nil{}}, True{}, tail), tr, n, i)) ->
  Ends(R(1n+F, tr, n, Cbor.SHead{i, stack}), Cbor.Obj{Nil{}}, stack, tail, tr, n, F):
  +c0 = U32.from_nat(0n)
  leaf(5, H.hai(c0), Cbor.W64{0, c0}, tail, tail, Cbor.Obj{Nil{}}, stack, tr, n, i, F, F, HP.head32(5, c0, tail, tr, n, i, {==}, cur), WL.hai.ne31(c0),
    +j => +cj => here(Cbor.run(F, Cbor.item.def(5, H.hai(c0), Cbor.W64{0, c0}, j, Tree.reify(U32, tr), n, stack), n), Cbor.Obj{Nil{}}, stack, tail, tr, n, j, F, cj,
      (%Equal.sym(Bool, U32.is_le(0, U32.sub(n, j)), True{}, WL.le0(U32.sub(n, j))) : {Cbor.run(F, (Tree.reify(U32, tr), Cbor.item.count(_, True{}, c0, j, stack)), n) == R(F, tr, n, Cbor.SDone{Cbor.Obj{Nil{}}, j, stack}) : M7}; {==})))

# A head's count of 1 + k items fits a U32, as each item has an octet after the head.
def count.ec(+k: Nat, +B: List<&2, U32>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +hb: MNat.le(Nat.add(1n+k, C.len(tail)), C.len(B)), +cb: C.Cur(B, tr, n, j)) ->
  {U32.to_nat(U32.from_nat(1n+k)) == 1n+k : Nat}:
  +hBN : MNat.le(C.len(B), U32.to_nat(n)) = MNat.le_of_add_eq(C.len(B), U32.to_nat(j), U32.to_nat(n), C.cur.len(B, tr, n, j, cb))
  +hk : MNat.le(1n+k, C.len(B)) = MNat.le_trans(1n+k, Nat.add(1n+k, C.len(tail)), C.len(B), MNat.le_add_right(1n+k, C.len(tail)), hb)
  Lemmas.u32_to_from_nat(1n+k, MNat.lt_of_le_of_lt(1n+k, U32.to_nat(n), Lemmas.pow2(32n), MNat.le_trans(1n+k, C.len(B), U32.to_nat(n), hk, hBN), Lemmas.u32_to_nat_lt(n)))

def count.ok(+k: Nat, +B: List<&2, U32>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +hb: MNat.le(Nat.add(1n+k, C.len(tail)), C.len(B)), +cb: C.Cur(B, tr, n, j)) ->
  {U32.is_le(U32.from_nat(1n+k), U32.sub(n, j)) == True{} : Bool}:
  WL.cnt.le(U32.from_nat(1n+k), 1n+k, j, n, C.len(B), count.ec(k, B, tail, tr, n, j, hb, cb), MNat.le_trans(1n+k, Nat.add(1n+k, C.len(tail)), C.len(B), MNat.le_add_right(1n+k, C.len(tail)), hb), C.cur.len(B, tr, n, j, cb))

def last.arr(+c: U32, -v: Cbor.Val, -xs: List<&1, Cbor.Val>, -stack: List<&1, Cbor.Frame>, +j1: U32, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, ec: {U32.to_nat(c) == 1n : Nat}) ->
  {R(1n+F, tr, n, Cbor.SDone{v, j1, Con{Cbor.FArr{c, xs}, stack}}) == R(F, tr, n, Cbor.SDone{Cbor.Arr{List.reverse(&1, Cbor.Val, Con{v, xs})}, j1, stack}) : M7}:
  %Equal.sym(Bool, U32.is_eq(c, 1), True{}, WL.one.of(c, ec)) : {Cbor.run(F, (Tree.reify(U32, tr), Cbor.done.arr(_, c, Con{v, xs}, j1, stack)), n) == R(F, tr, n, Cbor.SDone{Cbor.Arr{List.reverse(&1, Cbor.Val, Con{v, xs})}, j1, stack}) : M7}
  {==}

def next.arr(+c: U32, +k: Nat, -v: Cbor.Val, -xs: List<&1, Cbor.Val>, -stack: List<&1, Cbor.Frame>, +j1: U32, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, ec: {U32.to_nat(c) == 2n+k : Nat}) ->
  {R(1n+F, tr, n, Cbor.SDone{v, j1, Con{Cbor.FArr{c, xs}, stack}}) == R(F, tr, n, Cbor.SHead{j1, Con{Cbor.FArr{U32.sub(c, 1), Con{v, xs}}, stack}}) : M7}:
  %Equal.sym(Bool, U32.is_eq(c, 1), False{}, WL.ne1.of(c, k, ec)) : {Cbor.run(F, (Tree.reify(U32, tr), Cbor.done.arr(_, c, Con{v, xs}, j1, stack)), n) == R(F, tr, n, Cbor.SHead{j1, Con{Cbor.FArr{U32.sub(c, 1), Con{v, xs}}, stack}}) : M7}
  {==}

def last.obj(+c: U32, -kv: Cbor.Val, -xv: Cbor.Val, -kvs: List<&1, Cbor.Val & Cbor.Val>, -stack: List<&1, Cbor.Frame>, +j2: U32, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, ec: {U32.to_nat(c) == 1n : Nat}) ->
  {R(1n+F, tr, n, Cbor.SDone{xv, j2, Con{Cbor.FKey{c, kvs, kv}, stack}}) == R(F, tr, n, Cbor.SDone{Cbor.Obj{List.reverse(&1, Cbor.Val & Cbor.Val, Con{(kv, xv), kvs})}, j2, stack}) : M7}:
  %Equal.sym(Bool, U32.is_eq(c, 1), True{}, WL.one.of(c, ec)) : {Cbor.run(F, (Tree.reify(U32, tr), Cbor.done.map(_, c, Con{(kv, xv), kvs}, j2, stack)), n) == R(F, tr, n, Cbor.SDone{Cbor.Obj{List.reverse(&1, Cbor.Val & Cbor.Val, Con{(kv, xv), kvs})}, j2, stack}) : M7}
  {==}

def next.obj(+c: U32, +k: Nat, -kv: Cbor.Val, -xv: Cbor.Val, -kvs: List<&1, Cbor.Val & Cbor.Val>, -stack: List<&1, Cbor.Frame>, +j2: U32, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, ec: {U32.to_nat(c) == 2n+k : Nat}) ->
  {R(1n+F, tr, n, Cbor.SDone{xv, j2, Con{Cbor.FKey{c, kvs, kv}, stack}}) == R(F, tr, n, Cbor.SHead{j2, Con{Cbor.FMap{U32.sub(c, 1), Con{(kv, xv), kvs}}, stack}}) : M7}:
  %Equal.sym(Bool, U32.is_eq(c, 1), False{}, WL.ne1.of(c, k, ec)) : {Cbor.run(F, (Tree.reify(U32, tr), Cbor.done.map(_, c, Con{(kv, xv), kvs}, j2, stack)), n) == R(F, tr, n, Cbor.SHead{j2, Con{Cbor.FMap{U32.sub(c, 1), Con{(kv, xv), kvs}}, stack}}) : M7}
  {==}

def items.arr.go(+ts: List<&2, V.MV>, +h: V.MV, -stack: List<&1, Cbor.Frame>, -xs: List<&1, Cbor.Val>, +c: U32, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +F: Nat,
  +ec: {U32.to_nat(c) == 1n+List.length(&2, V.MV, ts) : Nat},
  rh: Ends(R(steps(h, True{}, 1n+steps(V.MA{ts}, False{}, F)), tr, n, Cbor.SHead{j, Con{Cbor.FArr{c, xs}, stack}}), V.reify(h), Con{Cbor.FArr{c, xs}, stack}, WM.emit(V.MA{ts}, False{}, tail), tr, n, 1n+steps(V.MA{ts}, False{}, F)),
  ih_t: IH(V.MA{ts}, False{}, stack, V.reify(h) <> xs, Nil{}, tail, tr, n, F)) ->
  Ends(R(steps(V.MA{h <> ts}, False{}, F), tr, n, Cbor.SHead{j, Con{Cbor.FArr{c, xs}, stack}}), Cbor.Arr{List.reverse.go(&1, Cbor.Val, xs, V.vals(h <> ts))}, stack, tail, tr, n, F):
  match ts rh:
    case Nil{} Tuple{+j1, Tuple{c1, e1}}:
      -stk = {Con{Cbor.FArr{c, xs}, stack} : List<&1, Cbor.Frame>}
      (j1, (c1, Equal.trans(M7, R(steps(h, True{}, 1n+F), tr, n, Cbor.SHead{j, stk}), R(1n+F, tr, n, Cbor.SDone{V.reify(h), j1, stk}), R(F, tr, n, Cbor.SDone{Cbor.Arr{List.reverse(&1, Cbor.Val, Con{V.reify(h), xs})}, j1, stack}),
        e1, last.arr(c, V.reify(h), xs, stack, j1, tr, n, F, ec))))
    case +h2 <> +t2 Tuple{+j1, Tuple{c1, e1}}:
      -stk = {Con{Cbor.FArr{c, xs}, stack} : List<&1, Cbor.Frame>}
      +S2 = steps(V.MA{h2 <> t2}, False{}, F)
      -fin = {Cbor.Arr{List.reverse.go(&1, Cbor.Val, xs, V.vals(h <> h2 <> t2))} : Cbor.Val}
      ends.pre(R(steps(h, True{}, 1n+S2), tr, n, Cbor.SHead{j, stk}), R(1n+S2, tr, n, Cbor.SDone{V.reify(h), j1, stk}), fin, stack, tail, tr, n, F, e1,
        ends.pre(R(1n+S2, tr, n, Cbor.SDone{V.reify(h), j1, stk}), R(S2, tr, n, Cbor.SHead{j1, Con{Cbor.FArr{U32.sub(c, 1), V.reify(h) <> xs}, stack}}), fin, stack, tail, tr, n, F,
          next.arr(c, List.length(&2, V.MV, t2), V.reify(h), xs, stack, j1, tr, n, S2, ec),
          ih_t(j1, U32.sub(c, 1), c1)(WL.dec.of(c, List.length(&2, V.MV, t2), ec))))

def items.arr(+h: V.MV, +ts: List<&2, V.MV>, -stack: List<&1, Cbor.Frame>, -xs: List<&1, Cbor.Val>, +c: U32, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +F: Nat,
  +ec: {U32.to_nat(c) == 1n+List.length(&2, V.MV, ts) : Nat}, +cur: C.Cur(WM.emit(V.MA{h <> ts}, False{}, tail), tr, n, j),
  ih_h: IH(h, True{}, Con{Cbor.FArr{c, xs}, stack}, Nil{}, Nil{}, WM.emit(V.MA{ts}, False{}, tail), tr, n, 1n+steps(V.MA{ts}, False{}, F)),
  ih_t: IH(V.MA{ts}, False{}, stack, V.reify(h) <> xs, Nil{}, tail, tr, n, F)) ->
  Ends(R(steps(V.MA{h <> ts}, False{}, F), tr, n, Cbor.SHead{j, Con{Cbor.FArr{c, xs}, stack}}), Cbor.Arr{List.reverse.go(&1, Cbor.Val, xs, V.vals(h <> ts))}, stack, tail, tr, n, F):
  items.arr.go(ts, h, stack, xs, c, tail, tr, n, j, F, ec, ih_h(j, 0, cur), ih_t)

def items.obj.x(+ts: List<&2, V.ME>, +k: V.MV, +x: V.MV, -stack: List<&1, Cbor.Frame>, -kvs: List<&1, Cbor.Val & Cbor.Val>, +c: U32, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j1: U32, +F: Nat,
  +ec: {U32.to_nat(c) == 1n+List.length(&2, V.ME, ts) : Nat},
  rx: Ends(R(steps(x, True{}, 1n+steps(V.MO{ts}, False{}, F)), tr, n, Cbor.SHead{j1, Con{Cbor.FKey{c, kvs, V.reify(k)}, stack}}), V.reify(x), Con{Cbor.FKey{c, kvs, V.reify(k)}, stack}, WM.emit(V.MO{ts}, False{}, tail), tr, n, 1n+steps(V.MO{ts}, False{}, F)),
  ih_t: IH(V.MO{ts}, False{}, stack, Nil{}, (V.reify(k), V.reify(x)) <> kvs, tail, tr, n, F)) ->
  Ends(R(steps(x, True{}, 1n+steps(V.MO{ts}, False{}, F)), tr, n, Cbor.SHead{j1, Con{Cbor.FKey{c, kvs, V.reify(k)}, stack}}), Cbor.Obj{List.reverse.go(&1, Cbor.Val & Cbor.Val, kvs, V.pairs(V.ME{k, x} <> ts))}, stack, tail, tr, n, F):
  match ts rx:
    case Nil{} Tuple{+j2, Tuple{c2, e2}}:
      -stk = {Con{Cbor.FKey{c, kvs, V.reify(k)}, stack} : List<&1, Cbor.Frame>}
      (j2, (c2, Equal.trans(M7, R(steps(x, True{}, 1n+F), tr, n, Cbor.SHead{j1, stk}), R(1n+F, tr, n, Cbor.SDone{V.reify(x), j2, stk}), R(F, tr, n, Cbor.SDone{Cbor.Obj{List.reverse(&1, Cbor.Val & Cbor.Val, Con{(V.reify(k), V.reify(x)), kvs})}, j2, stack}),
        e2, last.obj(c, V.reify(k), V.reify(x), kvs, stack, j2, tr, n, F, ec))))
    case +e <> +t2 Tuple{+j2, Tuple{c2, e2}}:
      -stk = {Con{Cbor.FKey{c, kvs, V.reify(k)}, stack} : List<&1, Cbor.Frame>}
      +S2 = steps(V.MO{e <> t2}, False{}, F)
      -fin = {Cbor.Obj{List.reverse.go(&1, Cbor.Val & Cbor.Val, kvs, V.pairs(V.ME{k, x} <> e <> t2))} : Cbor.Val}
      ends.pre(R(steps(x, True{}, 1n+S2), tr, n, Cbor.SHead{j1, stk}), R(1n+S2, tr, n, Cbor.SDone{V.reify(x), j2, stk}), fin, stack, tail, tr, n, F, e2,
        ends.pre(R(1n+S2, tr, n, Cbor.SDone{V.reify(x), j2, stk}), R(S2, tr, n, Cbor.SHead{j2, Con{Cbor.FMap{U32.sub(c, 1), (V.reify(k), V.reify(x)) <> kvs}, stack}}), fin, stack, tail, tr, n, F,
          next.obj(c, List.length(&2, V.ME, t2), V.reify(k), V.reify(x), kvs, stack, j2, tr, n, S2, ec),
          ih_t(j2, U32.sub(c, 1), c2)(WL.dec.of(c, List.length(&2, V.ME, t2), ec))))

def items.obj.k(+k: V.MV, +x: V.MV, +ts: List<&2, V.ME>, -stack: List<&1, Cbor.Frame>, -kvs: List<&1, Cbor.Val & Cbor.Val>, +c: U32, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +F: Nat,
  +ec: {U32.to_nat(c) == 1n+List.length(&2, V.ME, ts) : Nat},
  rk: Ends(R(steps(k, True{}, 1n+steps(x, True{}, 1n+steps(V.MO{ts}, False{}, F))), tr, n, Cbor.SHead{j, Con{Cbor.FMap{c, kvs}, stack}}), V.reify(k), Con{Cbor.FMap{c, kvs}, stack}, WM.emit(x, True{}, WM.emit(V.MO{ts}, False{}, tail)), tr, n, 1n+steps(x, True{}, 1n+steps(V.MO{ts}, False{}, F))),
  ih_x: IH(x, True{}, Con{Cbor.FKey{c, kvs, V.reify(k)}, stack}, Nil{}, Nil{}, WM.emit(V.MO{ts}, False{}, tail), tr, n, 1n+steps(V.MO{ts}, False{}, F)),
  ih_t: IH(V.MO{ts}, False{}, stack, Nil{}, (V.reify(k), V.reify(x)) <> kvs, tail, tr, n, F)) ->
  Ends(R(steps(V.MO{V.ME{k, x} <> ts}, False{}, F), tr, n, Cbor.SHead{j, Con{Cbor.FMap{c, kvs}, stack}}), Cbor.Obj{List.reverse.go(&1, Cbor.Val & Cbor.Val, kvs, V.pairs(V.ME{k, x} <> ts))}, stack, tail, tr, n, F):
  match rk:
    case Tuple{+j1, Tuple{c1, e1}}:
      +Sx = steps(x, True{}, 1n+steps(V.MO{ts}, False{}, F))
      ends.pre(R(steps(k, True{}, 1n+Sx), tr, n, Cbor.SHead{j, Con{Cbor.FMap{c, kvs}, stack}}), R(1n+Sx, tr, n, Cbor.SDone{V.reify(k), j1, Con{Cbor.FMap{c, kvs}, stack}}), Cbor.Obj{List.reverse.go(&1, Cbor.Val & Cbor.Val, kvs, V.pairs(V.ME{k, x} <> ts))}, stack, tail, tr, n, F, e1,
        items.obj.x(ts, k, x, stack, kvs, c, tail, tr, n, j1, F, ec, ih_x(j1, 0, c1), ih_t))

def items.obj(+k: V.MV, +x: V.MV, +ts: List<&2, V.ME>, -stack: List<&1, Cbor.Frame>, -kvs: List<&1, Cbor.Val & Cbor.Val>, +c: U32, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +j: U32, +F: Nat,
  +ec: {U32.to_nat(c) == 1n+List.length(&2, V.ME, ts) : Nat}, +cur: C.Cur(WM.emit(V.MO{V.ME{k, x} <> ts}, False{}, tail), tr, n, j),
  ih_k: IH(k, True{}, Con{Cbor.FMap{c, kvs}, stack}, Nil{}, Nil{}, WM.emit(x, True{}, WM.emit(V.MO{ts}, False{}, tail)), tr, n, 1n+steps(x, True{}, 1n+steps(V.MO{ts}, False{}, F))),
  ih_x: IH(x, True{}, Con{Cbor.FKey{c, kvs, V.reify(k)}, stack}, Nil{}, Nil{}, WM.emit(V.MO{ts}, False{}, tail), tr, n, 1n+steps(V.MO{ts}, False{}, F)),
  ih_t: IH(V.MO{ts}, False{}, stack, Nil{}, (V.reify(k), V.reify(x)) <> kvs, tail, tr, n, F)) ->
  Ends(R(steps(V.MO{V.ME{k, x} <> ts}, False{}, F), tr, n, Cbor.SHead{j, Con{Cbor.FMap{c, kvs}, stack}}), Cbor.Obj{List.reverse.go(&1, Cbor.Val & Cbor.Val, kvs, V.pairs(V.ME{k, x} <> ts))}, stack, tail, tr, n, F):
  items.obj.k(k, x, ts, stack, kvs, c, tail, tr, n, j, F, ec, ih_k(j, 0, cur), ih_x, ih_t)

def arr.open(+h: V.MV, +ts: List<&2, V.MV>, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, +j: U32,
  +cb: C.Cur(WM.emit(h, True{}, WM.emit(V.MA{ts}, False{}, tail)), tr, n, j),
  ih_h: IH(h, True{}, Con{Cbor.FArr{U32.from_nat(1n+EM.mlen(V.MA{ts})), Nil{}}, stack}, Nil{}, Nil{}, WM.emit(V.MA{ts}, False{}, tail), tr, n, 1n+steps(V.MA{ts}, False{}, F)),
  ih_t: IH(V.MA{ts}, False{}, stack, V.reify(h) <> Nil{}, Nil{}, tail, tr, n, F)) ->
  Ends(Cbor.run(steps(V.MA{h <> ts}, False{}, F), Cbor.item.def(4, H.hai(U32.from_nat(1n+EM.mlen(V.MA{ts}))), Cbor.W64{0, U32.from_nat(1n+EM.mlen(V.MA{ts}))}, j, Tree.reify(U32, tr), n, stack), n), Cbor.Arr{V.vals(h <> ts)}, stack, tail, tr, n, F):
  +k = EM.mlen(V.MA{ts})
  +c = U32.from_nat(1n+k)
  +B = WM.emit(h, True{}, WM.emit(V.MA{ts}, False{}, tail))
  +S = steps(V.MA{h <> ts}, False{}, F)
  +hb : MNat.le(Nat.add(1n+k, C.len(tail)), C.len(B)) = WL.emit.len(V.MA{h <> ts}, False{}, tail)
  +ec = count.ec(k, B, tail, tr, n, j, hb, cb)
  -RHS = R(S, tr, n, Cbor.SHead{j, Con{Cbor.FArr{c, Nil{}}, stack}})
  ends.pre(Cbor.run(S, Cbor.item.def(4, H.hai(c), Cbor.W64{0, c}, j, Tree.reify(U32, tr), n, stack), n), RHS, Cbor.Arr{V.vals(h <> ts)}, stack, tail, tr, n, F, (
    %Equal.sym(Bool, U32.is_le(c, U32.sub(n, j)), True{}, count.ok(k, B, tail, tr, n, j, hb, cb)) : {Cbor.run(S, (Tree.reify(U32, tr), Cbor.item.count(_, False{}, c, j, stack)), n) == RHS : M7}
    %Equal.sym(Bool, U32.is_eq(c, 0), False{}, WL.nz.of(c, k, ec)) : {Cbor.run(S, (Tree.reify(U32, tr), Cbor.item.open(_, False{}, c, j, stack)), n) == RHS : M7}
    {==}),
    items.arr(h, ts, stack, Nil{}, c, tail, tr, n, j, F, ec, cb, ih_h, ih_t))

def arr.whole(+h: V.MV, +ts: List<&2, V.MV>, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat,
  +cur: C.Cur(WM.emit(V.MA{h <> ts}, True{}, tail), tr, n, i),
  ih_h: IH(h, True{}, Con{Cbor.FArr{U32.from_nat(1n+EM.mlen(V.MA{ts})), Nil{}}, stack}, Nil{}, Nil{}, WM.emit(V.MA{ts}, False{}, tail), tr, n, 1n+steps(V.MA{ts}, False{}, F)),
  ih_t: IH(V.MA{ts}, False{}, stack, V.reify(h) <> Nil{}, Nil{}, tail, tr, n, F)) ->
  Ends(R(steps(V.MA{h <> ts}, True{}, F), tr, n, Cbor.SHead{i, stack}), V.reify(V.MA{h <> ts}), stack, tail, tr, n, F):
  +c = U32.from_nat(1n+EM.mlen(V.MA{ts}))
  +B = WM.emit(h, True{}, WM.emit(V.MA{ts}, False{}, tail))
  +S = steps(V.MA{h <> ts}, False{}, F)
  ends.val(R(1n+S, tr, n, Cbor.SHead{i, stack}), Cbor.Arr{V.vals(h <> ts)}, V.reify(V.MA{h <> ts}), stack, tail, tr, n, F, Equal.sym(Cbor.Val, V.reify(V.MA{h <> ts}), Cbor.Arr{V.vals(h <> ts)}, V.reify.arr(h <> ts)),
    leaf(4, H.hai(c), Cbor.W64{0, c}, B, tail, Cbor.Arr{V.vals(h <> ts)}, stack, tr, n, i, S, F, HP.head32(4, c, B, tr, n, i, {==}, cur), WL.hai.ne31(c),
      +j => +cb => arr.open(h, ts, stack, tail, tr, n, F, j, cb, ih_h, ih_t)))

def obj.open(+k: V.MV, +x: V.MV, +ts: List<&2, V.ME>, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +F: Nat, +j: U32,
  +cb: C.Cur(WM.emit(k, True{}, WM.emit(x, True{}, WM.emit(V.MO{ts}, False{}, tail))), tr, n, j),
  ih_k: IH(k, True{}, Con{Cbor.FMap{U32.from_nat(1n+EM.mlen(V.MO{ts})), Nil{}}, stack}, Nil{}, Nil{}, WM.emit(x, True{}, WM.emit(V.MO{ts}, False{}, tail)), tr, n, 1n+steps(x, True{}, 1n+steps(V.MO{ts}, False{}, F))),
  ih_x: IH(x, True{}, Con{Cbor.FKey{U32.from_nat(1n+EM.mlen(V.MO{ts})), Nil{}, V.reify(k)}, stack}, Nil{}, Nil{}, WM.emit(V.MO{ts}, False{}, tail), tr, n, 1n+steps(V.MO{ts}, False{}, F)),
  ih_t: IH(V.MO{ts}, False{}, stack, Nil{}, (V.reify(k), V.reify(x)) <> Nil{}, tail, tr, n, F)) ->
  Ends(Cbor.run(steps(V.MO{V.ME{k, x} <> ts}, False{}, F), Cbor.item.def(5, H.hai(U32.from_nat(1n+EM.mlen(V.MO{ts}))), Cbor.W64{0, U32.from_nat(1n+EM.mlen(V.MO{ts}))}, j, Tree.reify(U32, tr), n, stack), n), Cbor.Obj{V.pairs(V.ME{k, x} <> ts)}, stack, tail, tr, n, F):
  +q = EM.mlen(V.MO{ts})
  +c = U32.from_nat(1n+q)
  +B = WM.emit(k, True{}, WM.emit(x, True{}, WM.emit(V.MO{ts}, False{}, tail)))
  +S = steps(V.MO{V.ME{k, x} <> ts}, False{}, F)
  +hb : MNat.le(Nat.add(1n+q, C.len(tail)), C.len(B)) = WL.emit.len(V.MO{V.ME{k, x} <> ts}, False{}, tail)
  +ec = count.ec(q, B, tail, tr, n, j, hb, cb)
  -RHS = R(S, tr, n, Cbor.SHead{j, Con{Cbor.FMap{c, Nil{}}, stack}})
  ends.pre(Cbor.run(S, Cbor.item.def(5, H.hai(c), Cbor.W64{0, c}, j, Tree.reify(U32, tr), n, stack), n), RHS, Cbor.Obj{V.pairs(V.ME{k, x} <> ts)}, stack, tail, tr, n, F, (
    %Equal.sym(Bool, U32.is_le(c, U32.sub(n, j)), True{}, count.ok(q, B, tail, tr, n, j, hb, cb)) : {Cbor.run(S, (Tree.reify(U32, tr), Cbor.item.count(_, True{}, c, j, stack)), n) == RHS : M7}
    %Equal.sym(Bool, U32.is_eq(c, 0), False{}, WL.nz.of(c, q, ec)) : {Cbor.run(S, (Tree.reify(U32, tr), Cbor.item.open(_, True{}, c, j, stack)), n) == RHS : M7}
    {==}),
    items.obj(k, x, ts, stack, Nil{}, c, tail, tr, n, j, F, ec, cb, ih_k, ih_x, ih_t))

def obj.whole(+k: V.MV, +x: V.MV, +ts: List<&2, V.ME>, -stack: List<&1, Cbor.Frame>, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat,
  +cur: C.Cur(WM.emit(V.MO{V.ME{k, x} <> ts}, True{}, tail), tr, n, i),
  ih_k: IH(k, True{}, Con{Cbor.FMap{U32.from_nat(1n+EM.mlen(V.MO{ts})), Nil{}}, stack}, Nil{}, Nil{}, WM.emit(x, True{}, WM.emit(V.MO{ts}, False{}, tail)), tr, n, 1n+steps(x, True{}, 1n+steps(V.MO{ts}, False{}, F))),
  ih_x: IH(x, True{}, Con{Cbor.FKey{U32.from_nat(1n+EM.mlen(V.MO{ts})), Nil{}, V.reify(k)}, stack}, Nil{}, Nil{}, WM.emit(V.MO{ts}, False{}, tail), tr, n, 1n+steps(V.MO{ts}, False{}, F)),
  ih_t: IH(V.MO{ts}, False{}, stack, Nil{}, (V.reify(k), V.reify(x)) <> Nil{}, tail, tr, n, F)) ->
  Ends(R(steps(V.MO{V.ME{k, x} <> ts}, True{}, F), tr, n, Cbor.SHead{i, stack}), V.reify(V.MO{V.ME{k, x} <> ts}), stack, tail, tr, n, F):
  +c = U32.from_nat(1n+EM.mlen(V.MO{ts}))
  +B = WM.emit(k, True{}, WM.emit(x, True{}, WM.emit(V.MO{ts}, False{}, tail)))
  +S = steps(V.MO{V.ME{k, x} <> ts}, False{}, F)
  ends.val(R(1n+S, tr, n, Cbor.SHead{i, stack}), Cbor.Obj{V.pairs(V.ME{k, x} <> ts)}, V.reify(V.MO{V.ME{k, x} <> ts}), stack, tail, tr, n, F, Equal.sym(Cbor.Val, V.reify(V.MO{V.ME{k, x} <> ts}), Cbor.Obj{V.pairs(V.ME{k, x} <> ts)}, V.reify.obj(V.ME{k, x} <> ts)),
    leaf(5, H.hai(c), Cbor.W64{0, c}, B, tail, Cbor.Obj{V.pairs(V.ME{k, x} <> ts)}, stack, tr, n, i, S, F, HP.head32(5, c, B, tr, n, i, {==}, cur), WL.hai.ne31(c),
      +j => +cb => obj.open(k, x, ts, stack, tail, tr, n, F, j, cb, ih_k, ih_x, ih_t)))

# The walk
# --------

# Every valid value decodes from its emitted octets, whole or as a container's remaining items.
def walk(+m: V.MV, hd: Bool, -stack: List<&1, Cbor.Frame>, -xs: List<&1, Cbor.Val>, -kvs: List<&1, Cbor.Val & Cbor.Val>, +c: U32, +tail: List<&2, U32>, +tr: Tree.Tree<U32>, +n: U32, +i: U32, +F: Nat,
  +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), ok: V.ok(m), sm: EM.small(m, limit), +cur: C.Cur(WM.emit(m, hd, tail), tr, n, i)) -> Goal(hd, m, stack, xs, kvs, c, tail, tr, n, i, F):
  match m hd:
    case V.MU{+v} True{}:
      leaf.u(0, v, stack, tail, tr, n, i, F, {==}, cur, Cbor.UInt{v}, +j => {==})
    case V.MU{v} False{}:
      Unit{}
    case V.MN{+v} True{}:
      leaf.u(1, v, stack, tail, tr, n, i, F, {==}, cur, Cbor.NInt{v}, +j => {==})
    case V.MN{v} False{}:
      Unit{}
    case V.MB{+p} True{}:
      leaf.b(p, stack, tail, tr, n, i, F, limit, hu, sm, cur)
    case V.MB{p} False{}:
      Unit{}
    case V.MT{+p} True{}:
      match ok:
        case Tuple{octs, okt}:
          leaf.t(p, stack, tail, tr, n, i, F, limit, hu, sm, okt, cur)
    case V.MT{p} False{}:
      Unit{}
    case V.MS{+s} True{}:
      leaf.s(s, stack, tail, tr, n, i, F, ok, cur)
    case V.MS{s} False{}:
      Unit{}
    case V.MF{+f} True{}:
      leaf.f(f, stack, tail, tr, n, i, F, ok, cur)
    case V.MF{f} False{}:
      Unit{}
    case V.MG{+num, +x} True{}:
      tag.whole(num, x, stack, tail, tr, n, i, F, cur, +j2 => +c2 => +cur2 => walk(x, True{}, Con{Cbor.FTag{num}, stack}, Nil{}, Nil{}, c2, tail, tr, n, j2, 1n+F, limit, hu, ok, sm, cur2))
    case V.MG{num, x} False{}:
      Unit{}
    case V.MA{Nil{}} True{}:
      arr.empty(stack, tail, tr, n, i, F, cur)
    case V.MA{Nil{}} False{}:
      Unit{}
    case V.MA{+h <> +ts} True{}:
      match ok sm:
        case Tuple{okh, okt} Tuple{smh, smt}:
          arr.whole(h, ts, stack, tail, tr, n, i, F, cur,
            +j2 => +c2 => +cur2 => walk(h, True{}, Con{Cbor.FArr{U32.from_nat(1n+EM.mlen(V.MA{ts})), Nil{}}, stack}, Nil{}, Nil{}, c2, WM.emit(V.MA{ts}, False{}, tail), tr, n, j2, 1n+steps(V.MA{ts}, False{}, F), limit, hu, okh, smh, cur2),
            +j2 => +c2 => +cur2 => walk(V.MA{ts}, False{}, stack, V.reify(h) <> Nil{}, Nil{}, c2, tail, tr, n, j2, F, limit, hu, okt, smt, cur2))
    case V.MA{+h <> +ts} False{}:
      match ok sm:
        case Tuple{okh, okt} Tuple{smh, smt}:
          +ec => items.arr(h, ts, stack, xs, c, tail, tr, n, i, F, ec, cur,
            +j2 => +c2 => +cur2 => walk(h, True{}, Con{Cbor.FArr{c, xs}, stack}, Nil{}, Nil{}, c2, WM.emit(V.MA{ts}, False{}, tail), tr, n, j2, 1n+steps(V.MA{ts}, False{}, F), limit, hu, okh, smh, cur2),
            +j2 => +c2 => +cur2 => walk(V.MA{ts}, False{}, stack, V.reify(h) <> xs, Nil{}, c2, tail, tr, n, j2, F, limit, hu, okt, smt, cur2))
    case V.MO{Nil{}} True{}:
      obj.empty(stack, tail, tr, n, i, F, cur)
    case V.MO{Nil{}} False{}:
      Unit{}
    case V.MO{V.ME{+k, +x} <> +ts} True{}:
      match ok sm:
        case Tuple{okk, Tuple{okx, okt}} Tuple{smk, Tuple{smx, smt}}:
          +c0 = U32.from_nat(1n+EM.mlen(V.MO{ts}))
          obj.whole(k, x, ts, stack, tail, tr, n, i, F, cur,
            +j2 => +c2 => +cur2 => walk(k, True{}, Con{Cbor.FMap{c0, Nil{}}, stack}, Nil{}, Nil{}, c2, WM.emit(x, True{}, WM.emit(V.MO{ts}, False{}, tail)), tr, n, j2, 1n+steps(x, True{}, 1n+steps(V.MO{ts}, False{}, F)), limit, hu, okk, smk, cur2),
            +j2 => +c2 => +cur2 => walk(x, True{}, Con{Cbor.FKey{c0, Nil{}, V.reify(k)}, stack}, Nil{}, Nil{}, c2, WM.emit(V.MO{ts}, False{}, tail), tr, n, j2, 1n+steps(V.MO{ts}, False{}, F), limit, hu, okx, smx, cur2),
            +j2 => +c2 => +cur2 => walk(V.MO{ts}, False{}, stack, Nil{}, (V.reify(k), V.reify(x)) <> Nil{}, c2, tail, tr, n, j2, F, limit, hu, okt, smt, cur2))
    case V.MO{V.ME{+k, +x} <> +ts} False{}:
      match ok sm:
        case Tuple{okk, Tuple{okx, okt}} Tuple{smk, Tuple{smx, smt}}:
          +ec => items.obj(k, x, ts, stack, kvs, c, tail, tr, n, i, F, ec, cur,
            +j2 => +c2 => +cur2 => walk(k, True{}, Con{Cbor.FMap{c, kvs}, stack}, Nil{}, Nil{}, c2, WM.emit(x, True{}, WM.emit(V.MO{ts}, False{}, tail)), tr, n, j2, 1n+steps(x, True{}, 1n+steps(V.MO{ts}, False{}, F)), limit, hu, okk, smk, cur2),
            +j2 => +c2 => +cur2 => walk(x, True{}, Con{Cbor.FKey{c, kvs, V.reify(k)}, stack}, Nil{}, Nil{}, c2, WM.emit(V.MO{ts}, False{}, tail), tr, n, j2, 1n+steps(V.MO{ts}, False{}, F), limit, hu, okx, smx, cur2),
            +j2 => +c2 => +cur2 => walk(V.MO{ts}, False{}, stack, Nil{}, (V.reify(k), V.reify(x)) <> kvs, c2, tail, tr, n, j2, F, limit, hu, okt, smt, cur2))
