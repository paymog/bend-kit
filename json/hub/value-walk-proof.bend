# Generated from json/value-walk-proof.bend by python3 scripts/gen-hub-proof.py.
import Base
import ../number-scan-proof.bend as NumScan
import ../../lemmas/array.bend as AT
import bend-kit-json@0.7.3.3/json.bend as Json
import ../scan-proof.bend as Scan
import bend-mathlib@0.8.0.0/nat.bend as MNat
import ../value-scan-proof.bend as V
import ./number-scan-proof.bend as NumScan2
import ./value-lead-proof.bend as Step
import ../value-step-proof.bend as Seg
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../structure-proof.bend as Tr
import ./list-proof.bend as Wire
import ./value-scan-proof.bend as V2
import ./value-model.bend as Model
import ./value-step-proof.bend as Seg2
import ./string-proof.bend as Text
import ../value-model.bend as Model2
import ./string-scan-proof.bend as StrScan
import ../parser-proof.bend as Parse

def arr.empty(+cfg: NumScan.Config, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -stack: List<&1, Json.Open>, +d: U32,
  +cur: Scan.Cur(91 <> 93 <> X, t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat}, +inv: MNat.le(U32.to_nat(d), U32.to_nat(i)), guard: V.Opens(cfg, d)) ->
  {NumScan2.R(cfg, 2n+F, g, t, n, Json.BValue{i, stack}, d) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{Nil{}}, j, stack}, d) : Maybe<&1, Json.Val>}:
  +i1 = U32.add(i, 1)
  +i2 = U32.add(i1, 1)
  +cur1 : Scan.Cur(93 <> X, t, n, i1) = Scan.cur.next(91, 93 <> X, t, n, i, cur)
  +cur2 : Scan.Cur(X, t, n, i2) = Scan.cur.next(93, X, t, n, i1, cur1)
  +same : {i2 == j : U32} = Scan.pos.eq(i2, j, Scan.len(X), n, Scan.cur.len(X, t, n, i2, cur2), ej)
  %same : {NumScan2.R(cfg, 2n+F, g, t, n, Json.BValue{i, stack}, d) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{Nil{}}, _, stack}, d) : Maybe<&1, Json.Val>}
  Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, 2n+F, g, t, n, Json.BValue{i, stack}, d), NumScan2.R(cfg, 1n+F, g, t, n, Json.BFirst{i1, Json.OArr{Nil{}}, stack}, d), NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{Nil{}}, i2, stack}, d),
    Step.value.step(cfg, 1n+F, g, t, n, i, 91 <> 93 <> X, stack, d, Json.BFirst{i1, Json.OArr{Nil{}}, stack}, cur, {==}, {==}),
    Step.first.step(cfg, F, g, t, n, i1, 93 <> X, Json.OArr{Nil{}}, stack, d, Json.BAfter{Json.Arr{Nil{}}, i2, stack}, d, cur1, {==}, V.opens.ok(cfg, d, n, guard, _ => Seg.depth.lt(d, 91, 93 <> X, t, n, i, cur, inv)), {==}))

def obj.empty(+cfg: NumScan.Config, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -stack: List<&1, Json.Open>, +d: U32,
  +cur: Scan.Cur(123 <> 125 <> X, t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat}, +inv: MNat.le(U32.to_nat(d), U32.to_nat(i)), guard: V.Opens(cfg, d)) ->
  {NumScan2.R(cfg, 2n+F, g, t, n, Json.BValue{i, stack}, d) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{Nil{}}, j, stack}, d) : Maybe<&1, Json.Val>}:
  +i1 = U32.add(i, 1)
  +i2 = U32.add(i1, 1)
  +cur1 : Scan.Cur(125 <> X, t, n, i1) = Scan.cur.next(123, 125 <> X, t, n, i, cur)
  +cur2 : Scan.Cur(X, t, n, i2) = Scan.cur.next(125, X, t, n, i1, cur1)
  +same : {i2 == j : U32} = Scan.pos.eq(i2, j, Scan.len(X), n, Scan.cur.len(X, t, n, i2, cur2), ej)
  %same : {NumScan2.R(cfg, 2n+F, g, t, n, Json.BValue{i, stack}, d) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{Nil{}}, _, stack}, d) : Maybe<&1, Json.Val>}
  Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, 2n+F, g, t, n, Json.BValue{i, stack}, d), NumScan2.R(cfg, 1n+F, g, t, n, Json.BFirst{i1, Json.OObj{Nil{}}, stack}, d), NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{Nil{}}, i2, stack}, d),
    Step.value.step(cfg, 1n+F, g, t, n, i, 123 <> 125 <> X, stack, d, Json.BFirst{i1, Json.OObj{Nil{}}, stack}, cur, {==}, {==}),
    Step.first.step(cfg, F, g, t, n, i1, 125 <> X, Json.OObj{Nil{}}, stack, d, Json.BAfter{Json.Obj{Nil{}}, i2, stack}, d, cur1, {==}, V.opens.ok(cfg, d, n, guard, _ => Seg.depth.lt(d, 123, 125 <> X, t, n, i, cur, inv)), {==}))

def arr.close(+cfg: NumScan.Config, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -seen: List<&1, Json.Val>, -up: List<&1, Json.Open>, +d: U32,
  +cur: Scan.Cur(93 <> X, t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat}, +inv: MNat.le(1n+U32.to_nat(d), U32.to_nat(i))) ->
  {NumScan2.R(cfg, 1n+F, g, t, n, Json.BSep{i, Json.OArr{seen}, up}, U32.add(d, 1)) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{List.reverse.go(&1, Json.Val, seen, Nil{})}, j, up}, d) : Maybe<&1, Json.Val>}:
  +i1 = U32.add(i, 1)
  +cur1 : Scan.Cur(X, t, n, i1) = Scan.cur.next(93, X, t, n, i, cur)
  +same : {i1 == j : U32} = Scan.pos.eq(i1, j, Scan.len(X), n, Scan.cur.len(X, t, n, i1, cur1), ej)
  +down : {U32.sub(U32.add(d, 1), 1) == d : U32} = Seg.depth.down(d, Seg.depth.inc(d, U32.to_nat(i), inv, Lemmas.u32_to_nat_lt(i)))
  %same : {NumScan2.R(cfg, 1n+F, g, t, n, Json.BSep{i, Json.OArr{seen}, up}, U32.add(d, 1)) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{List.reverse.go(&1, Json.Val, seen, Nil{})}, _, up}, d) : Maybe<&1, Json.Val>}
  %down : {NumScan2.R(cfg, 1n+F, g, t, n, Json.BSep{i, Json.OArr{seen}, up}, U32.add(d, 1)) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{List.reverse.go(&1, Json.Val, seen, Nil{})}, i1, up}, _) : Maybe<&1, Json.Val>}
  Step.sep.step(cfg, F, g, t, n, i, 93 <> X, Json.OArr{seen}, up, U32.add(d, 1), Json.BAfter{Json.Arr{List.reverse(&1, Json.Val, seen)}, i1, up}, U32.sub(U32.add(d, 1), 1), cur, {==}, {==})

def obj.close(+cfg: NumScan.Config, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -seen: List<&1, Bytes.Bytes & Json.Val>, -up: List<&1, Json.Open>, +d: U32,
  +cur: Scan.Cur(125 <> X, t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat}, +inv: MNat.le(1n+U32.to_nat(d), U32.to_nat(i))) ->
  {NumScan2.R(cfg, 1n+F, g, t, n, Json.BSep{i, Json.OObj{seen}, up}, U32.add(d, 1)) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{List.reverse.go(&1, Bytes.Bytes & Json.Val, seen, Nil{})}, j, up}, d) : Maybe<&1, Json.Val>}:
  +i1 = U32.add(i, 1)
  +cur1 : Scan.Cur(X, t, n, i1) = Scan.cur.next(125, X, t, n, i, cur)
  +same : {i1 == j : U32} = Scan.pos.eq(i1, j, Scan.len(X), n, Scan.cur.len(X, t, n, i1, cur1), ej)
  +down : {U32.sub(U32.add(d, 1), 1) == d : U32} = Seg.depth.down(d, Seg.depth.inc(d, U32.to_nat(i), inv, Lemmas.u32_to_nat_lt(i)))
  %same : {NumScan2.R(cfg, 1n+F, g, t, n, Json.BSep{i, Json.OObj{seen}, up}, U32.add(d, 1)) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{List.reverse.go(&1, Bytes.Bytes & Json.Val, seen, Nil{})}, _, up}, d) : Maybe<&1, Json.Val>}
  %down : {NumScan2.R(cfg, 1n+F, g, t, n, Json.BSep{i, Json.OObj{seen}, up}, U32.add(d, 1)) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{List.reverse.go(&1, Bytes.Bytes & Json.Val, seen, Nil{})}, i1, up}, _) : Maybe<&1, Json.Val>}
  Step.sep.step(cfg, F, g, t, n, i, 125 <> X, Json.OObj{seen}, up, U32.add(d, 1), Json.BAfter{Json.Obj{List.reverse(&1, Bytes.Bytes & Json.Val, seen)}, i1, up}, U32.sub(U32.add(d, 1), 1), cur, {==}, {==})

def items.from(+cfg: NumScan.Config, +h: Tr.Value, +ts: List<&2, Tr.Value>, +tail: List<&2, Tr.Token>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i1: U32, +j: U32, +d: U32, -seen: List<&1, Json.Val>, -up: List<&1, Json.Open>,
  +cur1: Scan.Cur(Wire.render(Tr.emit(h, True{}, Tr.emit(Tr.ArrayOf{ts}, False{}, tail))), t, n, i1), +ej: {Nat.add(Scan.len(Wire.render(tail)), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +invw: MNat.le(U32.to_nat(U32.add(d, 1)), U32.to_nat(i1)), +invi: MNat.le(1n+U32.to_nat(d), U32.to_nat(i1)),
  ih_h: V2.IH(cfg, V.WholeS{}, h, Con{Json.OArr{seen}, up}, Nil{}, Nil{}, Tr.emit(Tr.ArrayOf{ts}, False{}, tail), t, n, g, 1n+V2.vsteps(Tr.ArrayOf{ts}, False{}, F)),
  ih_t: V2.IH(cfg, V.ItemsS{}, Tr.ArrayOf{ts}, up, Model.reify(h) <> seen, Nil{}, tail, t, n, g, F), dh: V.Depth(h, cfg, U32.add(d, 1)), dt: V.Depth(Tr.ArrayOf{ts}, cfg, d)) ->
  {NumScan2.R(cfg, V2.vsteps(h, True{}, 1n+V2.vsteps(Tr.ArrayOf{ts}, False{}, F)), g, t, n, Json.BValue{i1, Con{Json.OArr{seen}, up}}, U32.add(d, 1)) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{List.reverse.go(&1, Json.Val, seen, Step.vals(h <> ts))}, j, up}, d) : Maybe<&1, Json.Val>}:
  +src = Tr.emit(Tr.ArrayOf{ts}, False{}, tail)
  +W = V2.vsteps(Tr.ArrayOf{ts}, False{}, F)
  +inner = Wire.render(Tr.emit(h, True{}, src))
  +S = Wire.render(src)
  +grow : MNat.le(Scan.len(S), Scan.len(inner)) = Seg2.grow.emit(h, True{}, src)
  +k = Seg.pos(n, S)
  +ek = Seg.pos.ok(n, S, MNat.le_trans(Scan.len(S), Scan.len(inner), U32.to_nat(n), grow, Seg.rem.le(inner, t, n, i1, cur1)))
  +curk : Scan.Cur(S, t, n, k) = Seg2.cur.after(h, True{}, src, t, n, i1, k, cur1, ek)
  +invk : MNat.le(1n+U32.to_nat(d), U32.to_nat(k)) = MNat.le_trans(1n+U32.to_nat(d), U32.to_nat(i1), U32.to_nat(k), invi, Seg.pos.mono(i1, k, n, Scan.len(inner), Scan.len(S), Scan.cur.len(inner, t, n, i1, cur1), ek, grow))
  Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, V2.vsteps(h, True{}, 1n+W), g, t, n, Json.BValue{i1, Con{Json.OArr{seen}, up}}, U32.add(d, 1)), NumScan2.R(cfg, 1n+W, g, t, n, Json.BAfter{Model.reify(h), k, Con{Json.OArr{seen}, up}}, U32.add(d, 1)), NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{List.reverse.go(&1, Json.Val, seen, Step.vals(h <> ts))}, j, up}, d),
    ih_h(i1, k, U32.add(d, 1), cur1, ek, invw, dh),
    ih_t(k, j, d, curk, ej, invk, dt))

def whole.arr.cons(+cfg: NumScan.Config, +h: Tr.Value, +ts: List<&2, Tr.Value>, +tail: List<&2, Tr.Token>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, +d: U32, -stack: List<&1, Json.Open>,
  +cur: Scan.Cur(91 <> Wire.render(Tr.emit(h, True{}, Tr.emit(Tr.ArrayOf{ts}, False{}, tail))), t, n, i), +ej: {Nat.add(Scan.len(Wire.render(tail)), U32.to_nat(j)) == U32.to_nat(n) : Nat}, +inv: MNat.le(U32.to_nat(d), U32.to_nat(i)), guard: V.Opens(cfg, d),
  ld: Step.Lead(Scan.first(Wire.render(Tr.emit(h, True{}, Tr.emit(Tr.ArrayOf{ts}, False{}, tail)))), t, U32.add(i, 1), d, Json.OArr{Nil{}}, stack),
  ih_h: V2.IH(cfg, V.WholeS{}, h, Con{Json.OArr{Nil{}}, stack}, Nil{}, Nil{}, Tr.emit(Tr.ArrayOf{ts}, False{}, tail), t, n, g, 1n+V2.vsteps(Tr.ArrayOf{ts}, False{}, F)),
  ih_t: V2.IH(cfg, V.ItemsS{}, Tr.ArrayOf{ts}, stack, Model.reify(h) <> Nil{}, Nil{}, tail, t, n, g, F), dh: V.Depth(h, cfg, U32.add(d, 1)), dt: V.Depth(Tr.ArrayOf{ts}, cfg, d)) ->
  {NumScan2.R(cfg, 2n+V2.vsteps(h, True{}, 1n+V2.vsteps(Tr.ArrayOf{ts}, False{}, F)), g, t, n, Json.BValue{i, stack}, d) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Model.reify(Tr.ArrayOf{h <> ts}), j, stack}, d) : Maybe<&1, Json.Val>}:
  match ld:
    case Tuple{ws, fa}:
      +src = Tr.emit(Tr.ArrayOf{ts}, False{}, tail)
      +H = V2.vsteps(h, True{}, 1n+V2.vsteps(Tr.ArrayOf{ts}, False{}, F))
      +inner = Wire.render(Tr.emit(h, True{}, src))
      +i1 = U32.add(i, 1)
      +cur1 : Scan.Cur(inner, t, n, i1) = Scan.cur.next(91, inner, t, n, i, cur)
      +e1 : {U32.to_nat(i1) == 1n+U32.to_nat(i) : Nat} = Seg.next.nat(91, inner, t, n, i, cur)
      +inc : {U32.to_nat(U32.add(d, 1)) == 1n+U32.to_nat(d) : Nat} = Seg.depth.inc(d, 1n+U32.to_nat(i), inv, Scan.next.fits(i, n, Scan.len(inner), Scan.cur.len(91 <> inner, t, n, i, cur)))
      +invi : MNat.le(1n+U32.to_nat(d), U32.to_nat(i1)) = (%Equal.sym(Nat, U32.to_nat(i1), 1n+U32.to_nat(i), e1) : MNat.le(1n+U32.to_nat(d), _); inv)
      +invw : MNat.le(U32.to_nat(U32.add(d, 1)), U32.to_nat(i1)) = (%Equal.sym(Nat, U32.to_nat(U32.add(d, 1)), 1n+U32.to_nat(d), inc) : MNat.le(_, U32.to_nat(i1)); invi)
      %Equal.sym(Json.Val, Model.reify(Tr.ArrayOf{h <> ts}), Json.Arr{Step.vals(h <> ts)}, Step.reify.array(h <> ts)) : {NumScan2.R(cfg, 2n+H, g, t, n, Json.BValue{i, stack}, d) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{_, j, stack}, d) : Maybe<&1, Json.Val>}
      Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, 2n+H, g, t, n, Json.BValue{i, stack}, d), NumScan2.R(cfg, 1n+H, g, t, n, Json.BFirst{i1, Json.OArr{Nil{}}, stack}, d), NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{Step.vals(h <> ts)}, j, stack}, d),
        Step.value.step(cfg, 1n+H, g, t, n, i, 91 <> inner, stack, d, Json.BFirst{i1, Json.OArr{Nil{}}, stack}, cur, {==}, {==}),
        Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, 1n+H, g, t, n, Json.BFirst{i1, Json.OArr{Nil{}}, stack}, d), NumScan2.R(cfg, H, g, t, n, Json.BValue{i1, Con{Json.OArr{Nil{}}, stack}}, U32.add(d, 1)), NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{Step.vals(h <> ts)}, j, stack}, d),
          Step.first.step(cfg, H, g, t, n, i1, inner, Json.OArr{Nil{}}, stack, d, Json.BValue{i1, Con{Json.OArr{Nil{}}, stack}}, U32.add(d, 1), cur1, ws, V.opens.ok(cfg, d, n, guard, _ => Seg.depth.lt(d, 91, inner, t, n, i, cur, inv)), fa),
          items.from(cfg, h, ts, tail, F, g, t, n, i1, j, d, Nil{}, stack, cur1, ej, invw, invi, ih_h, ih_t, dh, dt)))

def items.cons(+cfg: NumScan.Config, +h: Tr.Value, +ts: List<&2, Tr.Value>, +tail: List<&2, Tr.Token>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, +d: U32, -seen: List<&1, Json.Val>, -up: List<&1, Json.Open>,
  +cur: Scan.Cur(44 <> Wire.render(Tr.emit(h, True{}, Tr.emit(Tr.ArrayOf{ts}, False{}, tail))), t, n, i), +ej: {Nat.add(Scan.len(Wire.render(tail)), U32.to_nat(j)) == U32.to_nat(n) : Nat}, +inv: MNat.le(1n+U32.to_nat(d), U32.to_nat(i)),
  ih_h: V2.IH(cfg, V.WholeS{}, h, Con{Json.OArr{seen}, up}, Nil{}, Nil{}, Tr.emit(Tr.ArrayOf{ts}, False{}, tail), t, n, g, 1n+V2.vsteps(Tr.ArrayOf{ts}, False{}, F)),
  ih_t: V2.IH(cfg, V.ItemsS{}, Tr.ArrayOf{ts}, up, Model.reify(h) <> seen, Nil{}, tail, t, n, g, F), dh: V.Depth(h, cfg, U32.add(d, 1)), dt: V.Depth(Tr.ArrayOf{ts}, cfg, d)) ->
  {NumScan2.R(cfg, 1n+V2.vsteps(h, True{}, 1n+V2.vsteps(Tr.ArrayOf{ts}, False{}, F)), g, t, n, Json.BSep{i, Json.OArr{seen}, up}, U32.add(d, 1)) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{List.reverse.go(&1, Json.Val, seen, Step.vals(h <> ts))}, j, up}, d) : Maybe<&1, Json.Val>}:
  +src = Tr.emit(Tr.ArrayOf{ts}, False{}, tail)
  +H = V2.vsteps(h, True{}, 1n+V2.vsteps(Tr.ArrayOf{ts}, False{}, F))
  +inner = Wire.render(Tr.emit(h, True{}, src))
  +i1 = U32.add(i, 1)
  +cur1 : Scan.Cur(inner, t, n, i1) = Scan.cur.next(44, inner, t, n, i, cur)
  +e1 : {U32.to_nat(i1) == 1n+U32.to_nat(i) : Nat} = Seg.next.nat(44, inner, t, n, i, cur)
  +inc : {U32.to_nat(U32.add(d, 1)) == 1n+U32.to_nat(d) : Nat} = Seg.depth.inc(d, U32.to_nat(i), inv, Lemmas.u32_to_nat_lt(i))
  +invi : MNat.le(1n+U32.to_nat(d), U32.to_nat(i1)) = (%Equal.sym(Nat, U32.to_nat(i1), 1n+U32.to_nat(i), e1) : MNat.le(1n+U32.to_nat(d), _); MNat.le_trans(1n+U32.to_nat(d), U32.to_nat(i), 1n+U32.to_nat(i), inv, MNat.le_succ(U32.to_nat(i))))
  +invw : MNat.le(U32.to_nat(U32.add(d, 1)), U32.to_nat(i1)) = (%Equal.sym(Nat, U32.to_nat(U32.add(d, 1)), 1n+U32.to_nat(d), inc) : MNat.le(_, U32.to_nat(i1)); invi)
  Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, 1n+H, g, t, n, Json.BSep{i, Json.OArr{seen}, up}, U32.add(d, 1)), NumScan2.R(cfg, H, g, t, n, Json.BValue{i1, Con{Json.OArr{seen}, up}}, U32.add(d, 1)), NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{List.reverse.go(&1, Json.Val, seen, Step.vals(h <> ts))}, j, up}, d),
    Step.sep.step(cfg, H, g, t, n, i, 44 <> inner, Json.OArr{seen}, up, U32.add(d, 1), Json.BValue{i1, Con{Json.OArr{seen}, up}}, U32.add(d, 1), cur, {==}, {==}),
    items.from(cfg, h, ts, tail, F, g, t, n, i1, j, d, seen, up, cur1, ej, invw, invi, ih_h, ih_t, dh, dt))

def member.from(+cfg: NumScan.Config, +k: List<&2, U32>, +w: Tr.Value, +ts: List<&2, Tr.Field>, +tail: List<&2, Tr.Token>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i1: U32, +j: U32, +d: U32, -seen: List<&1, Bytes.Bytes & Json.Val>, -up: List<&1, Json.Open>,
  +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +big: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hng: MNat.le(U32.to_nat(n), g), kv: Model.Text.valid(k),
  +cur1: Scan.Cur(Text.quoted(k, 58 <> Wire.render(Tr.emit(w, True{}, Tr.emit(Tr.ObjectOf{ts}, False{}, tail)))), t, n, i1), +ej: {Nat.add(Scan.len(Wire.render(tail)), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +invi: MNat.le(1n+U32.to_nat(d), U32.to_nat(i1)),
  ih_w: V2.IH(cfg, V.WholeS{}, w, Con{Json.OKey{seen, Model2.pack(k)}, up}, Nil{}, Nil{}, Tr.emit(Tr.ObjectOf{ts}, False{}, tail), t, n, g, 1n+V2.vsteps(Tr.ObjectOf{ts}, False{}, F)),
  ih_t: V2.IH(cfg, V.FieldsS{}, Tr.ObjectOf{ts}, up, Nil{}, (Model2.pack(k), Model.reify(w)) <> seen, tail, t, n, g, F), dh: V.Depth(w, cfg, U32.add(d, 1)), dt: V.Depth(Tr.ObjectOf{ts}, cfg, d)) ->
  {NumScan2.R(cfg, 1n+Nat.add(StrScan.ssteps(k, 0n), 1n+V2.vsteps(w, True{}, 1n+V2.vsteps(Tr.ObjectOf{ts}, False{}, F))), g, t, n, Json.BKey{i1, Con{Json.OObj{seen}, up}}, U32.add(d, 1)) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{List.reverse.go(&1, Bytes.Bytes & Json.Val, seen, Step.fields(Tr.Field{k, w} <> ts))}, j, up}, d) : Maybe<&1, Json.Val>}:
  match kv:
    case Tuple{octs, u}:
      +src = Tr.emit(Tr.ObjectOf{ts}, False{}, tail)
      +Wt = V2.vsteps(Tr.ObjectOf{ts}, False{}, F)
      +Ww = V2.vsteps(w, True{}, 1n+Wt)
      +inner = Wire.render(Tr.emit(w, True{}, src))
      +T = {58 <> inner : List<&2, U32>}
      +S = Wire.render(src)
      +N = U32.to_nat(n)
      +D = U32.to_nat(d)
      +Q = Text.quoted(k, T)
      +hq : MNat.le(Scan.len(T), N) = MNat.le_trans(Scan.len(T), Scan.len(Q), N, Seg2.grow.quoted(k, T), Seg.rem.le(Q, t, n, i1, cur1))
      +hk : MNat.le(Scan.len(k), N) = MNat.le_trans(Scan.len(k), Scan.len(Q), N, Seg2.len.quoted(k, T), Seg.rem.le(Q, t, n, i1, cur1))
      +kp = Seg.pos(n, T)
      +ekp = Seg.pos.ok(n, T, hq)
      +curT : Scan.Cur(T, t, n, kp) = Seg2.cur.quoted(k, T, t, n, i1, kp, cur1, ekp)
      +i2 = U32.add(kp, 1)
      +cur2 : Scan.Cur(inner, t, n, i2) = Scan.cur.next(58, inner, t, n, kp, curT)
      +e2 : {U32.to_nat(i2) == 1n+U32.to_nat(kp) : Nat} = Seg.next.nat(58, inner, t, n, kp, curT)
      +dk : MNat.le(1n+D, U32.to_nat(kp)) = MNat.le_trans(1n+D, U32.to_nat(i1), U32.to_nat(kp), invi, Seg.pos.mono(i1, kp, n, Scan.len(Q), Scan.len(T), Scan.cur.len(Q, t, n, i1, cur1), ekp, Seg2.grow.quoted(k, T)))
      +inc : {U32.to_nat(U32.add(d, 1)) == 1n+D : Nat} = Seg.depth.inc(d, U32.to_nat(i1), invi, Lemmas.u32_to_nat_lt(i1))
      +invw : MNat.le(U32.to_nat(U32.add(d, 1)), U32.to_nat(i2)) = (
        %Equal.sym(Nat, U32.to_nat(U32.add(d, 1)), 1n+D, inc) : MNat.le(_, U32.to_nat(i2))
        %Equal.sym(Nat, U32.to_nat(i2), 1n+U32.to_nat(kp), e2) : MNat.le(1n+D, _)
        MNat.le_trans(D, 1n+D, U32.to_nat(kp), MNat.le_succ(D), dk))
      +grow : MNat.le(Scan.len(S), Scan.len(inner)) = Seg2.grow.emit(w, True{}, src)
      +k2 = Seg.pos(n, S)
      +ek2 = Seg.pos.ok(n, S, MNat.le_trans(Scan.len(S), Scan.len(inner), N, grow, Seg.rem.le(inner, t, n, i2, cur2)))
      +curk : Scan.Cur(S, t, n, k2) = Seg2.cur.after(w, True{}, src, t, n, i2, k2, cur2, ek2)
      +d2 : MNat.le(1n+D, U32.to_nat(i2)) = (%Equal.sym(Nat, U32.to_nat(i2), 1n+U32.to_nat(kp), e2) : MNat.le(1n+D, _); MNat.le_trans(1n+D, U32.to_nat(kp), 1n+U32.to_nat(kp), dk, MNat.le_succ(U32.to_nat(kp))))
      +invk : MNat.le(1n+D, U32.to_nat(k2)) = MNat.le_trans(1n+D, U32.to_nat(i2), U32.to_nat(k2), d2, Seg.pos.mono(i2, k2, n, Scan.len(inner), Scan.len(S), Scan.cur.len(inner, t, n, i2, cur2), ek2, grow))
      -stk = {Con{Json.OObj{seen}, up} : List<&1, Json.Open>}
      -kst = {Con{Json.OKey{seen, Model2.pack(k)}, up} : List<&1, Json.Open>}
      -fin = NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{List.reverse.go(&1, Bytes.Bytes & Json.Val, seen, Step.fields(Tr.Field{k, w} <> ts))}, j, up}, d)
      Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, 1n+Nat.add(StrScan.ssteps(k, 0n), 1n+Ww), g, t, n, Json.BKey{i1, stk}, U32.add(d, 1)), NumScan2.R(cfg, 1n+Ww, g, t, n, Json.BColon{Model2.pack(k), kp, stk}, U32.add(d, 1)), fin,
        StrScan.key(cfg, k, u, octs, limit, hu, V.fit.of(k, N, limit, hk, big), T, t, n, g, hng, stk, U32.add(d, 1), 1n+Ww, i1, kp, ekp, cur1),
        Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, 1n+Ww, g, t, n, Json.BColon{Model2.pack(k), kp, stk}, U32.add(d, 1)), NumScan2.R(cfg, Ww, g, t, n, Json.BValue{i2, kst}, U32.add(d, 1)), fin,
          Step.colon.step(cfg, Ww, g, t, n, kp, T, Model2.pack(k), stk, U32.add(d, 1), Json.BValue{i2, kst}, curT, {==}, {==}),
          Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, Ww, g, t, n, Json.BValue{i2, kst}, U32.add(d, 1)), NumScan2.R(cfg, 1n+Wt, g, t, n, Json.BAfter{Model.reify(w), k2, kst}, U32.add(d, 1)), fin,
            ih_w(i2, k2, U32.add(d, 1), cur2, ek2, invw, dh),
            ih_t(k2, j, d, curk, ej, invk, dt))))

def whole.obj.cons(+cfg: NumScan.Config, +k: List<&2, U32>, +w: Tr.Value, +ts: List<&2, Tr.Field>, +tail: List<&2, Tr.Token>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, +d: U32, -stack: List<&1, Json.Open>,
  +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +big: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hng: MNat.le(U32.to_nat(n), g), kv: Model.Text.valid(k),
  +cur: Scan.Cur(123 <> Text.quoted(k, 58 <> Wire.render(Tr.emit(w, True{}, Tr.emit(Tr.ObjectOf{ts}, False{}, tail)))), t, n, i), +ej: {Nat.add(Scan.len(Wire.render(tail)), U32.to_nat(j)) == U32.to_nat(n) : Nat}, +inv: MNat.le(U32.to_nat(d), U32.to_nat(i)), guard: V.Opens(cfg, d),
  ih_w: V2.IH(cfg, V.WholeS{}, w, Con{Json.OKey{Nil{}, Model2.pack(k)}, stack}, Nil{}, Nil{}, Tr.emit(Tr.ObjectOf{ts}, False{}, tail), t, n, g, 1n+V2.vsteps(Tr.ObjectOf{ts}, False{}, F)),
  ih_t: V2.IH(cfg, V.FieldsS{}, Tr.ObjectOf{ts}, stack, Nil{}, (Model2.pack(k), Model.reify(w)) <> Nil{}, tail, t, n, g, F), dh: V.Depth(w, cfg, U32.add(d, 1)), dt: V.Depth(Tr.ObjectOf{ts}, cfg, d)) ->
  {NumScan2.R(cfg, 2n+(1n+Nat.add(StrScan.ssteps(k, 0n), 1n+V2.vsteps(w, True{}, 1n+V2.vsteps(Tr.ObjectOf{ts}, False{}, F)))), g, t, n, Json.BValue{i, stack}, d) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Model.reify(Tr.ObjectOf{Tr.Field{k, w} <> ts}), j, stack}, d) : Maybe<&1, Json.Val>}:
  +Y : Nat = 1n+Nat.add(StrScan.ssteps(k, 0n), 1n+V2.vsteps(w, True{}, 1n+V2.vsteps(Tr.ObjectOf{ts}, False{}, F)))
  +Q = Text.quoted(k, 58 <> Wire.render(Tr.emit(w, True{}, Tr.emit(Tr.ObjectOf{ts}, False{}, tail))))
  +i1 = U32.add(i, 1)
  +cur1 : Scan.Cur(Q, t, n, i1) = Scan.cur.next(123, Q, t, n, i, cur)
  +e1 : {U32.to_nat(i1) == 1n+U32.to_nat(i) : Nat} = Seg.next.nat(123, Q, t, n, i, cur)
  +invi : MNat.le(1n+U32.to_nat(d), U32.to_nat(i1)) = (%Equal.sym(Nat, U32.to_nat(i1), 1n+U32.to_nat(i), e1) : MNat.le(1n+U32.to_nat(d), _); inv)
  -fin = NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{Step.fields(Tr.Field{k, w} <> ts)}, j, stack}, d)
  %Equal.sym(Json.Val, Model.reify(Tr.ObjectOf{Tr.Field{k, w} <> ts}), Json.Obj{Step.fields(Tr.Field{k, w} <> ts)}, Step.reify.object(Tr.Field{k, w} <> ts)) : {NumScan2.R(cfg, 2n+Y, g, t, n, Json.BValue{i, stack}, d) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{_, j, stack}, d) : Maybe<&1, Json.Val>}
  Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, 2n+Y, g, t, n, Json.BValue{i, stack}, d), NumScan2.R(cfg, 1n+Y, g, t, n, Json.BFirst{i1, Json.OObj{Nil{}}, stack}, d), fin,
    Step.value.step(cfg, 1n+Y, g, t, n, i, 123 <> Q, stack, d, Json.BFirst{i1, Json.OObj{Nil{}}, stack}, cur, {==}, {==}),
    Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, 1n+Y, g, t, n, Json.BFirst{i1, Json.OObj{Nil{}}, stack}, d), NumScan2.R(cfg, Y, g, t, n, Json.BKey{i1, Con{Json.OObj{Nil{}}, stack}}, U32.add(d, 1)), fin,
      Step.first.step(cfg, Y, g, t, n, i1, Q, Json.OObj{Nil{}}, stack, d, Json.BKey{i1, Con{Json.OObj{Nil{}}, stack}}, U32.add(d, 1), cur1, {==}, V.opens.ok(cfg, d, n, guard, _ => Seg.depth.lt(d, 123, Q, t, n, i, cur, inv)), {==}),
      member.from(cfg, k, w, ts, tail, F, g, t, n, i1, j, d, Nil{}, stack, limit, hu, big, hng, kv, cur1, ej, invi, ih_w, ih_t, dh, dt)))

def fields.cons(+cfg: NumScan.Config, +k: List<&2, U32>, +w: Tr.Value, +ts: List<&2, Tr.Field>, +tail: List<&2, Tr.Token>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, +d: U32, -seen: List<&1, Bytes.Bytes & Json.Val>, -up: List<&1, Json.Open>,
  +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +big: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hng: MNat.le(U32.to_nat(n), g), kv: Model.Text.valid(k),
  +cur: Scan.Cur(44 <> Text.quoted(k, 58 <> Wire.render(Tr.emit(w, True{}, Tr.emit(Tr.ObjectOf{ts}, False{}, tail)))), t, n, i), +ej: {Nat.add(Scan.len(Wire.render(tail)), U32.to_nat(j)) == U32.to_nat(n) : Nat}, +inv: MNat.le(1n+U32.to_nat(d), U32.to_nat(i)),
  ih_w: V2.IH(cfg, V.WholeS{}, w, Con{Json.OKey{seen, Model2.pack(k)}, up}, Nil{}, Nil{}, Tr.emit(Tr.ObjectOf{ts}, False{}, tail), t, n, g, 1n+V2.vsteps(Tr.ObjectOf{ts}, False{}, F)),
  ih_t: V2.IH(cfg, V.FieldsS{}, Tr.ObjectOf{ts}, up, Nil{}, (Model2.pack(k), Model.reify(w)) <> seen, tail, t, n, g, F), dh: V.Depth(w, cfg, U32.add(d, 1)), dt: V.Depth(Tr.ObjectOf{ts}, cfg, d)) ->
  {NumScan2.R(cfg, 1n+(1n+Nat.add(StrScan.ssteps(k, 0n), 1n+V2.vsteps(w, True{}, 1n+V2.vsteps(Tr.ObjectOf{ts}, False{}, F)))), g, t, n, Json.BSep{i, Json.OObj{seen}, up}, U32.add(d, 1)) == NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{List.reverse.go(&1, Bytes.Bytes & Json.Val, seen, Step.fields(Tr.Field{k, w} <> ts))}, j, up}, d) : Maybe<&1, Json.Val>}:
  +Y : Nat = 1n+Nat.add(StrScan.ssteps(k, 0n), 1n+V2.vsteps(w, True{}, 1n+V2.vsteps(Tr.ObjectOf{ts}, False{}, F)))
  +Q = Text.quoted(k, 58 <> Wire.render(Tr.emit(w, True{}, Tr.emit(Tr.ObjectOf{ts}, False{}, tail))))
  +i1 = U32.add(i, 1)
  +cur1 : Scan.Cur(Q, t, n, i1) = Scan.cur.next(44, Q, t, n, i, cur)
  +e1 : {U32.to_nat(i1) == 1n+U32.to_nat(i) : Nat} = Seg.next.nat(44, Q, t, n, i, cur)
  +invi : MNat.le(1n+U32.to_nat(d), U32.to_nat(i1)) = (%Equal.sym(Nat, U32.to_nat(i1), 1n+U32.to_nat(i), e1) : MNat.le(1n+U32.to_nat(d), _); MNat.le_trans(1n+U32.to_nat(d), U32.to_nat(i), 1n+U32.to_nat(i), inv, MNat.le_succ(U32.to_nat(i))))
  -fin = NumScan2.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{List.reverse.go(&1, Bytes.Bytes & Json.Val, seen, Step.fields(Tr.Field{k, w} <> ts))}, j, up}, d)
  Equal.trans(Maybe<&1, Json.Val>, NumScan2.R(cfg, 1n+Y, g, t, n, Json.BSep{i, Json.OObj{seen}, up}, U32.add(d, 1)), NumScan2.R(cfg, Y, g, t, n, Json.BKey{i1, Con{Json.OObj{seen}, up}}, U32.add(d, 1)), fin,
    Step.sep.step(cfg, Y, g, t, n, i, 44 <> Q, Json.OObj{seen}, up, U32.add(d, 1), Json.BKey{i1, Con{Json.OObj{seen}, up}}, U32.add(d, 1), cur, {==}, {==}),
    member.from(cfg, k, w, ts, tail, F, g, t, n, i1, j, d, seen, up, limit, hu, big, hng, kv, cur1, ej, invi, ih_w, ih_t, dh, dt))

def scan(+cfg: NumScan.Config, +v: Tr.Value, s: V.Sel, -stack: List<&1, Json.Open>, -vs: List<&1, Json.Val>, -fs: List<&1, Bytes.Bytes & Json.Val>, +tail: List<&2, Tr.Token>, +t: AT.Tree<U32>, +n: U32, +g: Nat, +F: Nat, +i: U32, +j: U32, +d: U32,
  +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +big: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hng: MNat.le(U32.to_nat(n), g),
  +cur: Scan.Cur(Wire.render(Tr.emit(v, V.entry(s), tail)), t, n, i), +ej: {Nat.add(Scan.len(Wire.render(tail)), U32.to_nat(j)) == U32.to_nat(n) : Nat}, +inv: V.Inv(s, d, i),
  +valid: Wire.Value.valid(v), pay: Model.payloads(v), bound: Wire.NumberBoundary(Wire.render(tail)), depth: V.Depth(v, cfg, d)) -> V2.Goal(cfg, s, v, stack, vs, fs, t, n, g, F, i, j, d):
  match v s:
    case Tr.Leaf{Tr.SNull{}} V.WholeS{}:
      V2.lit.scan(cfg, Parse.NullWord{}, Wire.render(tail), F, g, t, n, i, j, stack, d, cur, ej)
    case Tr.Leaf{Tr.SFlag{True{}}} V.WholeS{}:
      V2.lit.scan(cfg, Parse.TrueWord{}, Wire.render(tail), F, g, t, n, i, j, stack, d, cur, ej)
    case Tr.Leaf{Tr.SFlag{False{}}} V.WholeS{}:
      V2.lit.scan(cfg, Parse.FalseWord{}, Wire.render(tail), F, g, t, n, i, j, stack, d, cur, ej)
    case Tr.Leaf{Tr.SNumber{+x}} V.WholeS{}:
      V2.num.leaf(cfg, x, Wire.render(tail), F, g, t, n, i, j, stack, d, limit, hu, big, hng, cur, ej, valid, pay, bound(x))
    case Tr.Leaf{Tr.SText{+x}} V.WholeS{}:
      V2.str.leaf(cfg, x, Wire.render(tail), F, g, t, n, i, j, stack, d, limit, hu, big, hng, cur, ej, pay)
    case Tr.Leaf{l} V.ItemsS{}:
      Unit{}
    case Tr.Leaf{l} V.FieldsS{}:
      Unit{}
    case Tr.ArrayOf{Nil{}} V.WholeS{}:
      arr.empty(cfg, Wire.render(tail), F, g, t, n, i, j, stack, d, cur, ej, inv, depth)
    case Tr.ArrayOf{Nil{}} V.ItemsS{}:
      arr.close(cfg, Wire.render(tail), F, g, t, n, i, j, vs, stack, d, cur, ej, inv)
    case Tr.ArrayOf{xs} V.FieldsS{}:
      Unit{}
    case Tr.ArrayOf{+h <> +ts} V.WholeS{}:
      match valid pay depth:
        case Tuple{+vh, +vt} Tuple{ph, pt} Tuple{guard, Tuple{dh, dt}}:
          +src = Tr.emit(Tr.ArrayOf{ts}, False{}, tail)
          +W = V2.vsteps(Tr.ArrayOf{ts}, False{}, F)
          whole.arr.cons(cfg, h, ts, tail, F, g, t, n, i, j, d, stack, cur, ej, inv, guard, Step.lead(h, src, vh, t, U32.add(i, 1), d, Json.OArr{Nil{}}, stack),
            +i2 => +j2 => +d2 => +c2 => +e2 => +v2 => dep => scan(cfg, h, V.WholeS{}, Con{Json.OArr{Nil{}}, stack}, Nil{}, Nil{}, src, t, n, g, 1n+W, i2, j2, d2, limit, hu, big, hng, c2, e2, v2, vh, ph, Wire.valid.array.tail(ts, tail), dep),
            +i2 => +j2 => +d2 => +c2 => +e2 => +v2 => dep => scan(cfg, Tr.ArrayOf{ts}, V.ItemsS{}, stack, Model.reify(h) <> Nil{}, Nil{}, tail, t, n, g, F, i2, j2, d2, limit, hu, big, hng, c2, e2, v2, vt, pt, bound, dep), dh, dt)
    case Tr.ArrayOf{+h <> +ts} V.ItemsS{}:
      match valid pay depth:
        case Tuple{+vh, +vt} Tuple{ph, pt} Tuple{_, Tuple{dh, dt}}:
          +src = Tr.emit(Tr.ArrayOf{ts}, False{}, tail)
          +W = V2.vsteps(Tr.ArrayOf{ts}, False{}, F)
          items.cons(cfg, h, ts, tail, F, g, t, n, i, j, d, vs, stack, cur, ej, inv,
            +i2 => +j2 => +d2 => +c2 => +e2 => +v2 => dep => scan(cfg, h, V.WholeS{}, Con{Json.OArr{vs}, stack}, Nil{}, Nil{}, src, t, n, g, 1n+W, i2, j2, d2, limit, hu, big, hng, c2, e2, v2, vh, ph, Wire.valid.array.tail(ts, tail), dep),
            +i2 => +j2 => +d2 => +c2 => +e2 => +v2 => dep => scan(cfg, Tr.ArrayOf{ts}, V.ItemsS{}, stack, Model.reify(h) <> vs, Nil{}, tail, t, n, g, F, i2, j2, d2, limit, hu, big, hng, c2, e2, v2, vt, pt, bound, dep), dh, dt)
    case Tr.ObjectOf{Nil{}} V.WholeS{}:
      obj.empty(cfg, Wire.render(tail), F, g, t, n, i, j, stack, d, cur, ej, inv, depth)
    case Tr.ObjectOf{Nil{}} V.FieldsS{}:
      obj.close(cfg, Wire.render(tail), F, g, t, n, i, j, fs, stack, d, cur, ej, inv)
    case Tr.ObjectOf{xs} V.ItemsS{}:
      Unit{}
    case Tr.ObjectOf{Tr.Field{+k, +w} <> +ts} V.WholeS{}:
      match valid pay depth:
        case Tuple{+vw, +vt} Tuple{kv, Tuple{pw, pt}} Tuple{guard, Tuple{dh, dt}}:
          +src = Tr.emit(Tr.ObjectOf{ts}, False{}, tail)
          +W = V2.vsteps(Tr.ObjectOf{ts}, False{}, F)
          whole.obj.cons(cfg, k, w, ts, tail, F, g, t, n, i, j, d, stack, limit, hu, big, hng, kv, cur, ej, inv, guard,
            +i2 => +j2 => +d2 => +c2 => +e2 => +v2 => dep => scan(cfg, w, V.WholeS{}, Con{Json.OKey{Nil{}, Model2.pack(k)}, stack}, Nil{}, Nil{}, src, t, n, g, 1n+W, i2, j2, d2, limit, hu, big, hng, c2, e2, v2, vw, pw, Wire.valid.object.tail(ts, tail), dep),
            +i2 => +j2 => +d2 => +c2 => +e2 => +v2 => dep => scan(cfg, Tr.ObjectOf{ts}, V.FieldsS{}, stack, Nil{}, (Model2.pack(k), Model.reify(w)) <> Nil{}, tail, t, n, g, F, i2, j2, d2, limit, hu, big, hng, c2, e2, v2, vt, pt, bound, dep), dh, dt)
    case Tr.ObjectOf{Tr.Field{+k, +w} <> +ts} V.FieldsS{}:
      match valid pay depth:
        case Tuple{+vw, +vt} Tuple{kv, Tuple{pw, pt}} Tuple{_, Tuple{dh, dt}}:
          +src = Tr.emit(Tr.ObjectOf{ts}, False{}, tail)
          +W = V2.vsteps(Tr.ObjectOf{ts}, False{}, F)
          fields.cons(cfg, k, w, ts, tail, F, g, t, n, i, j, d, fs, stack, limit, hu, big, hng, kv, cur, ej, inv,
            +i2 => +j2 => +d2 => +c2 => +e2 => +v2 => dep => scan(cfg, w, V.WholeS{}, Con{Json.OKey{fs, Model2.pack(k)}, stack}, Nil{}, Nil{}, src, t, n, g, 1n+W, i2, j2, d2, limit, hu, big, hng, c2, e2, v2, vw, pw, Wire.valid.object.tail(ts, tail), dep),
            +i2 => +j2 => +d2 => +c2 => +e2 => +v2 => dep => scan(cfg, Tr.ObjectOf{ts}, V.FieldsS{}, stack, Nil{}, (Model2.pack(k), Model.reify(w)) <> fs, tail, t, n, g, F, i2, j2, d2, limit, hu, big, hng, c2, e2, v2, vt, pt, bound, dep), dh, dt)
