# Generated from json/value-scan-proof.bend by python3 scripts/gen-hub-proof.py.
import Base
import ../structure-proof.bend as Tr
import ./number-scan-proof.bend as NumScan
import ./string-scan-proof.bend as StrScan
import ../value-scan-proof.bend as Shared
import ../number-scan-proof.bend as NumScan2
import bend-kit-json@0.7.3.3/json.bend as Json
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import ../../lemmas/array.bend as AT
import ./value-model.bend as Model
import ./value-lead-proof.bend as Step
import ../scan-proof.bend as Scan
import ./list-proof.bend as Wire
import ../parser-proof.bend as Parse
import ../value-model.bend as Model2
import ./parser-proof.bend as Parse2
import ../../bytes/append-proof.bend as Packed
import bend-mathlib@0.8.0.0/nat.bend as MNat
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import ./number-proof.bend as Num
import ../value-step-proof.bend as Seg
import ./string-proof.bend as Text
import ./value-step-proof.bend as Seg2

def vsteps(v: Tr.Value, first: Bool, F: Nat) -> Nat:
  match v:
    case Tr.Leaf{Tr.SNull{}}:
      1n+F
    case Tr.Leaf{Tr.SFlag{b}}:
      1n+F
    case Tr.Leaf{Tr.SNumber{s}}:
      1n+Nat.add(NumScan.steps(s, 0), F)
    case Tr.Leaf{Tr.SText{s}}:
      1n+Nat.add(StrScan.ssteps(s, 0n), F)
    case Tr.ArrayOf{Nil{}}:
      Shared.opens(first, F)
    case Tr.ArrayOf{h <> t}:
      Shared.opens(first, vsteps(h, True{}, 1n+vsteps(Tr.ArrayOf{t}, False{}, F)))
    case Tr.ObjectOf{Nil{}}:
      Shared.opens(first, F)
    case Tr.ObjectOf{Tr.Field{k, w} <> t}:
      Shared.opens(first, 1n+Nat.add(StrScan.ssteps(k, 0n), 1n+vsteps(w, True{}, 1n+vsteps(Tr.ObjectOf{t}, False{}, F))))

def Goal(+cfg: NumScan2.Config, s: Shared.Sel, +v: Tr.Value, -stack: List<&1, Json.Open>, -vs: List<&1, Json.Val>, -fs: List<&1, Bytes.Bytes & Json.Val>, +t: AT.Tree<U32>, +n: U32, +g: Nat, +F: Nat, +i: U32, +j: U32, +d: U32) -> Type:
  match s:
    case Shared.WholeS{}:
      {NumScan.R(cfg, vsteps(v, True{}, F), g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Model.reify(v), j, stack}, d) : Maybe<&1, Json.Val>}
    case Shared.ItemsS{}:
      match v:
        case Tr.ArrayOf{+xs}:
          {NumScan.R(cfg, vsteps(Tr.ArrayOf{xs}, False{}, F), g, t, n, Json.BSep{i, Json.OArr{vs}, stack}, U32.add(d, 1)) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{List.reverse.go(&1, Json.Val, vs, Step.vals(xs))}, j, stack}, d) : Maybe<&1, Json.Val>}
        case _:
          Unit
    case Shared.FieldsS{}:
      match v:
        case Tr.ObjectOf{+xs}:
          {NumScan.R(cfg, vsteps(Tr.ObjectOf{xs}, False{}, F), g, t, n, Json.BSep{i, Json.OObj{fs}, stack}, U32.add(d, 1)) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{List.reverse.go(&1, Bytes.Bytes & Json.Val, fs, Step.fields(xs))}, j, stack}, d) : Maybe<&1, Json.Val>}
        case _:
          Unit

def IH(+cfg: NumScan2.Config, s: Shared.Sel, +v: Tr.Value, -stack: List<&1, Json.Open>, -vs: List<&1, Json.Val>, -fs: List<&1, Bytes.Bytes & Json.Val>, +tail: List<&2, Tr.Token>, +t: AT.Tree<U32>, +n: U32, +g: Nat, +F: Nat) -> Type:
  @+i: U32 -> @+j: U32 -> @+d: U32 -> @+cur: Scan.Cur(Wire.render(Tr.emit(v, Shared.entry(s), tail)), t, n, i) -> @+ej: {Nat.add(Scan.len(Wire.render(tail)), U32.to_nat(j)) == U32.to_nat(n) : Nat} -> @+inv: Shared.Inv(s, d, i) -> Shared.Depth(v, cfg, d) -> Goal(cfg, s, v, stack, vs, fs, t, n, g, F, i, j, d)

def lit.at(+cfg: NumScan2.Config, +lit: Parse.Literal, +k: U32, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -stack: List<&1, Json.Open>, +d: U32,
  +ek: {U32.to_nat(k) == Scan.len(Shared.lit.bytes(lit)) : Nat}, +es: {Parse.literal.size(lit) == k : U32}, +et: {Model2.byte.text(Shared.lit.bytes(lit)) == Parse.literal.text(lit) : String}, +ef: {Scan.first(List.append(&2, U32, Shared.lit.bytes(lit), X)) == Parse.literal.first(lit) : U32},
  +il: {Scan.len(Shared.lit.bytes(lit)) == String.length(Parse.literal.text(lit)) : Nat}, +ew: {Json.is_ws(Scan.first(List.append(&2, U32, Shared.lit.bytes(lit), X))) == False{} : Bool},
  +cur: Scan.Cur(List.append(&2, U32, Shared.lit.bytes(lit), X), t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
  {NumScan.R(cfg, 1n+F, g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Parse2.literal.value(lit), j, stack}, d) : Maybe<&1, Json.Val>}:
  +p = Shared.lit.bytes(lit)
  -a = AT.reify(U32, t)
  +cur2 : Scan.Cur(X, t, n, U32.add(i, k)) = Scan.cur.skip(p, X, t, n, i, k, ek, cur)
  +same : {U32.add(i, k) == j : U32} = Scan.pos.eq(U32.add(i, k), j, Scan.len(X), n, Scan.cur.len(X, t, n, U32.add(i, k), cur2), ej)
  reads : Packed.Reads(Parse.literal.text(lit), t, i) = (%et : Packed.Reads(_, t, i); Shared.reads.of(p, X, t, i, Shared.at.of(List.append(&2, U32, p, X), t, n, i, cur)))
  +inside : MNat.lt(Nat.add(String.length(Parse.literal.text(lit)), U32.to_nat(i)), 1n+U32.to_nat(n)) = (%il : MNat.lt(Nat.add(_, U32.to_nat(i)), 1n+U32.to_nat(n)); Shared.inside.of(p, X, t, n, i, cur))
  +found = Parse2.word(Parse.literal.text(lit), t, n, i, reads, inside)
  +step : {(a, Json.BAfter{Parse2.literal.value(lit), U32.add(i, k), stack}) == Json.value.b((a, Scan.first(List.append(&2, U32, p, X))), n, i, stack) : Array<U32> & Json.Sb} = (
    %es : {(a, Json.BAfter{Parse2.literal.value(lit), U32.add(i, _), stack}) == Json.value.b((a, Scan.first(List.append(&2, U32, p, X))), n, i, stack) : Array<U32> & Json.Sb}
    %Equal.sym(U32, Scan.first(List.append(&2, U32, p, X)), Parse.literal.first(lit), ef) : {(a, Json.BAfter{Parse2.literal.value(lit), U32.add(i, Parse.literal.size(lit)), stack}) == Json.value.b((a, _), n, i, stack) : Array<U32> & Json.Sb}
    Parse2.literal.step(lit, a, n, i, stack, found))
  %same : {NumScan.R(cfg, 1n+F, g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Parse2.literal.value(lit), _, stack}, d) : Maybe<&1, Json.Val>}
  Step.value.step(cfg, F, g, t, n, i, List.append(&2, U32, p, X), stack, d, Json.BAfter{Parse2.literal.value(lit), U32.add(i, k), stack}, cur, ew,
    Equal.sym(Array<U32> & Json.Sb, (a, Json.BAfter{Parse2.literal.value(lit), U32.add(i, k), stack}), Json.value.b((a, Scan.first(List.append(&2, U32, p, X))), n, i, stack), step))

def lit.scan(+cfg: NumScan2.Config, +lit: Parse.Literal, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -stack: List<&1, Json.Open>, +d: U32,
  +cur: Scan.Cur(List.append(&2, U32, Shared.lit.bytes(lit), X), t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
  {NumScan.R(cfg, 1n+F, g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Parse2.literal.value(lit), j, stack}, d) : Maybe<&1, Json.Val>}:
  match lit:
    case Parse.NullWord{}:
      lit.at(cfg, Parse.NullWord{}, 4, X, F, g, t, n, i, j, stack, d, {==}, {==}, {==}, {==}, {==}, {==}, cur, ej)
    case Parse.TrueWord{}:
      lit.at(cfg, Parse.TrueWord{}, 4, X, F, g, t, n, i, j, stack, d, {==}, {==}, {==}, {==}, {==}, {==}, cur, ej)
    case Parse.FalseWord{}:
      lit.at(cfg, Parse.FalseWord{}, 5, X, F, g, t, n, i, j, stack, d, {==}, {==}, {==}, {==}, {==}, {==}, cur, ej)

def num.leaf(+cfg: NumScan2.Config, +s: List<&2, U32>, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -stack: List<&1, Json.Open>, +d: U32,
  +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +big: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hng: MNat.le(U32.to_nat(n), g),
  +cur: Scan.Cur(List.append(&2, U32, s, X), t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +valid: Num.valid(s, 0), +octs: Model2.octets(s), +end: Num.boundary(s, 0, X)) ->
  {NumScan.R(cfg, 1n+Nat.add(NumScan.steps(s, 0), F), g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Json.Num{Model2.pack(s)}, j, stack}, d) : Maybe<&1, Json.Val>}:
  +N = U32.to_nat(n)
  +hs : MNat.le(Scan.len(s), N) = MNat.le_trans(Scan.len(s), Scan.len(List.append(&2, U32, s, X)), N, Seg.grow.pre(s, X), Seg.rem.le(List.append(&2, U32, s, X), t, n, i, cur))
  NumScan.number(cfg, s, X, t, n, g, i, j, F, limit, hu, octs, Shared.fit.of(s, N, limit, hs, big), stack, d, cur, ej, valid, end, MNat.le_trans(Scan.len(s), N, g, hs, hng))

def str.leaf(+cfg: NumScan2.Config, +s: List<&2, U32>, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -stack: List<&1, Json.Open>, +d: U32,
  +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +big: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hng: MNat.le(U32.to_nat(n), g),
  +cur: Scan.Cur(Text.quoted(s, X), t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat}, pay: Model.Text.valid(s)) ->
  {NumScan.R(cfg, 1n+Nat.add(StrScan.ssteps(s, 0n), F), g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Json.Str{Model2.pack(s)}, j, stack}, d) : Maybe<&1, Json.Val>}:
  match pay:
    case Tuple{octs, u}:
      +N = U32.to_nat(n)
      +hs : MNat.le(Scan.len(s), N) = MNat.le_trans(Scan.len(s), Scan.len(Text.quoted(s, X)), N, Seg2.len.quoted(s, X), Seg.rem.le(Text.quoted(s, X), t, n, i, cur))
      StrScan.string(cfg, s, u, octs, limit, hu, Shared.fit.of(s, N, limit, hs, big), X, t, n, g, hng, stack, d, F, i, j, ej, cur)
