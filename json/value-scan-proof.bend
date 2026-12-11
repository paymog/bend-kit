import Base
import ./json.bend as Json
import ./scan-proof.bend as Scan
import ./number-scan-proof.bend as NumScan
import ./number-proof.bend as Num
import ./string-scan-proof.bend as StrScan
import ./string-proof.bend as Text
import ./list-proof.bend as Wire
import ./structure-proof.bend as Tr
import ./value-model.bend as Model
import ./parser-proof.bend as Parse
import ./value-step-proof.bend as Seg
import ./value-lead-proof.bend as Step
import ../lemmas/array.bend as AT
import ../bytes/append-proof.bend as Packed
import bend-kit-bytes@0.3.3.3/bytes.bend as Bytes
import bend-kit-lemmas@0.1.5.1/lemmas.bend as Lemmas
import bend-mathlib@0.8.0.0/nat.bend as MNat

# The packed parser walks the model encoding of any valid value.
# Each step but a value joining its container eats a byte; vsteps counts them
# in continuation style, so step counts compose with no arithmetic.

def opens(first: Bool, x: Nat) -> Nat:
  match first:
    case True{}:
      2n+x
    case False{}:
      1n+x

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
      opens(first, F)
    case Tr.ArrayOf{h <> t}:
      opens(first, vsteps(h, True{}, 1n+vsteps(Tr.ArrayOf{t}, False{}, F)))
    case Tr.ObjectOf{Nil{}}:
      opens(first, F)
    case Tr.ObjectOf{Tr.Field{k, w} <> t}:
      opens(first, 1n+Nat.add(StrScan.ssteps(k, 0n), 1n+vsteps(w, True{}, 1n+vsteps(Tr.ObjectOf{t}, False{}, F))))

# Where the walk is: at a whole value, or after an array's or object's items.
type Sel is Data:
  WholeS{}
  ItemsS{}
  FieldsS{}

def entry(s: Sel) -> Bool:
  match s:
    case WholeS{}:
      True{}
    case ItemsS{}:
      False{}
    case FieldsS{}:
      False{}

# The depth stays below the offset: each open container has its bracket before it.
def Inv(s: Sel, +d: U32, +i: U32) -> Data:
  match s:
    case WholeS{}:
      MNat.le(U32.to_nat(d), U32.to_nat(i))
    case ItemsS{}:
      MNat.le(1n+U32.to_nat(d), U32.to_nat(i))
    case FieldsS{}:
      MNat.le(1n+U32.to_nat(d), U32.to_nat(i))

# The configured cap admits this container opening. Loose mode checks
# against input length, using the offset invariant instead.
def Opens(cfg: NumScan.Config, +d: U32) -> Data:
  match cfg:
    case NumScan.Loose{}:
      Unit
    case NumScan.Strict{cap}:
      {U32.is_lt(d, cap) == True{} : Bool}

def Depth(+v: Tr.Value, +cfg: NumScan.Config, +d: U32) -> Type:
  match v:
    case Tr.Leaf{l}:
      Unit
    case Tr.ArrayOf{Nil{}}:
      Opens(cfg, d)
    case Tr.ArrayOf{h <> t}:
      Opens(cfg, d) & Depth(h, cfg, U32.add(d, 1)) & Depth(Tr.ArrayOf{t}, cfg, d)
    case Tr.ObjectOf{Nil{}}:
      Opens(cfg, d)
    case Tr.ObjectOf{Tr.Field{k, h} <> t}:
      Opens(cfg, d) & Depth(h, cfg, U32.add(d, 1)) & Depth(Tr.ObjectOf{t}, cfg, d)

def loose(+v: Tr.Value, +d: U32) -> Depth(v, NumScan.Loose{}, d):
  match v:
    case Tr.Leaf{l}:
      Unit{}
    case Tr.ArrayOf{Nil{}}:
      Unit{}
    case Tr.ArrayOf{h <> t}:
      (Unit{}, (loose(h, U32.add(d, 1)), loose(Tr.ArrayOf{t}, d)))
    case Tr.ObjectOf{Nil{}}:
      Unit{}
    case Tr.ObjectOf{Tr.Field{k, h} <> t}:
      (Unit{}, (loose(h, U32.add(d, 1)), loose(Tr.ObjectOf{t}, d)))

def opens.ok(cfg: NumScan.Config, +d: U32, +n: U32, h: Opens(cfg, d), loose: Unit -> {U32.is_lt(d, n) == True{} : Bool}) -> {U32.is_lt(d, NumScan.depth.cap(cfg, n)) == True{} : Bool}:
  match cfg:
    case NumScan.Loose{}:
      loose(Unit{})
    case NumScan.Strict{cap}:
      h

# A whole value goes from BValue to BAfter. After items (seen, reversed), the
# rest goes from BSep to the finished container, one level up.
def Goal(+cfg: NumScan.Config, s: Sel, +v: Tr.Value, -stack: List<&1, Json.Open>, -vs: List<&1, Json.Val>, -fs: List<&1, Bytes.Bytes & Json.Val>, +t: AT.Tree<U32>, +n: U32, +g: Nat, +F: Nat, +i: U32, +j: U32, +d: U32) -> Type:
  match s:
    case WholeS{}:
      {NumScan.R(cfg, vsteps(v, True{}, F), g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Model.reify(v), j, stack}, d) : Maybe<&1, Json.Val>}
    case ItemsS{}:
      match v:
        case Tr.ArrayOf{+xs}:
          {NumScan.R(cfg, vsteps(Tr.ArrayOf{xs}, False{}, F), g, t, n, Json.BSep{i, Json.OArr{vs}, stack}, U32.add(d, 1)) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Json.Arr{List.reverse.go(&1, Json.Val, vs, Step.vals(xs))}, j, stack}, d) : Maybe<&1, Json.Val>}
        case _:
          Unit
    case FieldsS{}:
      match v:
        case Tr.ObjectOf{+xs}:
          {NumScan.R(cfg, vsteps(Tr.ObjectOf{xs}, False{}, F), g, t, n, Json.BSep{i, Json.OObj{fs}, stack}, U32.add(d, 1)) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Json.Obj{List.reverse.go(&1, Bytes.Bytes & Json.Val, fs, Step.fields(xs))}, j, stack}, d) : Maybe<&1, Json.Val>}
        case _:
          Unit

# The walk of a sub-value, from any offset where its encoding starts.
def IH(+cfg: NumScan.Config, s: Sel, +v: Tr.Value, -stack: List<&1, Json.Open>, -vs: List<&1, Json.Val>, -fs: List<&1, Bytes.Bytes & Json.Val>, +tail: List<&2, Tr.Token>, +t: AT.Tree<U32>, +n: U32, +g: Nat, +F: Nat) -> Type:
  @+i: U32 -> @+j: U32 -> @+d: U32 -> @+cur: Scan.Cur(Wire.render(Tr.emit(v, entry(s), tail)), t, n, i) -> @+ej: {Nat.add(Scan.len(Wire.render(tail)), U32.to_nat(j)) == U32.to_nat(n) : Nat} -> @+inv: Inv(s, d, i) -> Depth(v, cfg, d) -> Goal(cfg, s, v, stack, vs, fs, t, n, g, F, i, j, d)

# Scalars
# -------

def lit.bytes(lit: Parse.Literal) -> List<&2, U32>:
  match lit:
    case Parse.NullWord{}:
      110 <> 117 <> 108 <> 108 <> Nil{}
    case Parse.TrueWord{}:
      116 <> 114 <> 117 <> 101 <> Nil{}
    case Parse.FalseWord{}:
      102 <> 97 <> 108 <> 115 <> 101 <> Nil{}

def at.of(+xs: List<&2, U32>, +t: AT.Tree<U32>, +n: U32, +i: U32, +cur: Scan.Cur(xs, t, n, i)) -> Scan.At(xs, t, i):
  match cur:
    case Tuple{a, e}:
      a

def reads.of(+p: List<&2, U32>, +X: List<&2, U32>, +t: AT.Tree<U32>, +i: U32, +at: Scan.At(List.append(&2, U32, p, X), t, i)) -> Packed.Reads(Model.byte.text(p), t, i):
  match p:
    case Nil{}:
      Unit{}
    case +c <> +rest:
      match at:
        case Tuple{+h, +more}:
          (h, reads.of(rest, X, t, U32.add(i, 1), more))

def inside.of(+p: List<&2, U32>, +X: List<&2, U32>, +t: AT.Tree<U32>, +n: U32, +i: U32, +cur: Scan.Cur(List.append(&2, U32, p, X), t, n, i)) -> MNat.lt(Nat.add(Scan.len(p), U32.to_nat(i)), 1n+U32.to_nat(n)):
  +I = U32.to_nat(i)
  +le : MNat.le(Nat.add(Scan.len(p), I), U32.to_nat(n)) = (
    %Scan.cur.len(List.append(&2, U32, p, X), t, n, i, cur) : MNat.le(Nat.add(Scan.len(p), I), _)
    MNat.add_le_add_right(Scan.len(p), Scan.len(List.append(&2, U32, p, X)), I, Seg.grow.pre(p, X)))
  MNat.lt_succ_of_le(Nat.add(Scan.len(p), I), U32.to_nat(n), le)

# A literal's bytes, checked word by word.
def lit.at(+cfg: NumScan.Config, +lit: Parse.Literal, +k: U32, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -stack: List<&1, Json.Open>, +d: U32,
  +ek: {U32.to_nat(k) == Scan.len(lit.bytes(lit)) : Nat}, +es: {Parse.literal.size(lit) == k : U32}, +et: {Model.byte.text(lit.bytes(lit)) == Parse.literal.text(lit) : String}, +ef: {Scan.first(List.append(&2, U32, lit.bytes(lit), X)) == Parse.literal.first(lit) : U32},
  +il: {Scan.len(lit.bytes(lit)) == String.length(Parse.literal.text(lit)) : Nat}, +ew: {Json.is_ws(Scan.first(List.append(&2, U32, lit.bytes(lit), X))) == False{} : Bool},
  +cur: Scan.Cur(List.append(&2, U32, lit.bytes(lit), X), t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
  {NumScan.R(cfg, 1n+F, g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Parse.literal.value(lit), j, stack}, d) : Maybe<&1, Json.Val>}:
  +p = lit.bytes(lit)
  -a = AT.reify(U32, t)
  +cur2 : Scan.Cur(X, t, n, U32.add(i, k)) = Scan.cur.skip(p, X, t, n, i, k, ek, cur)
  +same : {U32.add(i, k) == j : U32} = Scan.pos.eq(U32.add(i, k), j, Scan.len(X), n, Scan.cur.len(X, t, n, U32.add(i, k), cur2), ej)
  reads : Packed.Reads(Parse.literal.text(lit), t, i) = (%et : Packed.Reads(_, t, i); reads.of(p, X, t, i, at.of(List.append(&2, U32, p, X), t, n, i, cur)))
  +inside : MNat.lt(Nat.add(String.length(Parse.literal.text(lit)), U32.to_nat(i)), 1n+U32.to_nat(n)) = (%il : MNat.lt(Nat.add(_, U32.to_nat(i)), 1n+U32.to_nat(n)); inside.of(p, X, t, n, i, cur))
  +found = Parse.word(Parse.literal.text(lit), t, n, i, reads, inside)
  +step : {(a, Json.BAfter{Parse.literal.value(lit), U32.add(i, k), stack}) == Json.value.b((a, Scan.first(List.append(&2, U32, p, X))), n, i, stack) : Array<U32> & Json.Sb} = (
    %es : {(a, Json.BAfter{Parse.literal.value(lit), U32.add(i, _), stack}) == Json.value.b((a, Scan.first(List.append(&2, U32, p, X))), n, i, stack) : Array<U32> & Json.Sb}
    %Equal.sym(U32, Scan.first(List.append(&2, U32, p, X)), Parse.literal.first(lit), ef) : {(a, Json.BAfter{Parse.literal.value(lit), U32.add(i, Parse.literal.size(lit)), stack}) == Json.value.b((a, _), n, i, stack) : Array<U32> & Json.Sb}
    Parse.literal.step(lit, a, n, i, stack, found))
  %same : {NumScan.R(cfg, 1n+F, g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Parse.literal.value(lit), _, stack}, d) : Maybe<&1, Json.Val>}
  Step.value.step(cfg, F, g, t, n, i, List.append(&2, U32, p, X), stack, d, Json.BAfter{Parse.literal.value(lit), U32.add(i, k), stack}, cur, ew,
    Equal.sym(Array<U32> & Json.Sb, (a, Json.BAfter{Parse.literal.value(lit), U32.add(i, k), stack}), Json.value.b((a, Scan.first(List.append(&2, U32, p, X))), n, i, stack), step))

def lit.scan(+cfg: NumScan.Config, +lit: Parse.Literal, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -stack: List<&1, Json.Open>, +d: U32,
  +cur: Scan.Cur(List.append(&2, U32, lit.bytes(lit), X), t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat}) ->
  {NumScan.R(cfg, 1n+F, g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Parse.literal.value(lit), j, stack}, d) : Maybe<&1, Json.Val>}:
  match lit:
    case Parse.NullWord{}:
      lit.at(cfg, Parse.NullWord{}, 4, X, F, g, t, n, i, j, stack, d, {==}, {==}, {==}, {==}, {==}, {==}, cur, ej)
    case Parse.TrueWord{}:
      lit.at(cfg, Parse.TrueWord{}, 4, X, F, g, t, n, i, j, stack, d, {==}, {==}, {==}, {==}, {==}, {==}, cur, ej)
    case Parse.FalseWord{}:
      lit.at(cfg, Parse.FalseWord{}, 5, X, F, g, t, n, i, j, stack, d, {==}, {==}, {==}, {==}, {==}, {==}, cur, ej)

def fit.of(+s: List<&2, U32>, +N: Nat, +limit: Nat, +h: MNat.le(Scan.len(s), N), +big: MNat.lt(Nat.add(N, 3n), limit)) -> MNat.lt(Nat.add(String.length(Model.byte.text(s)), 3n), limit):
  %Equal.sym(Nat, String.length(Model.byte.text(s)), Scan.len(s), Seg.text.len(s)) : MNat.lt(Nat.add(_, 3n), limit)
  MNat.lt_of_le_of_lt(Nat.add(Scan.len(s), 3n), Nat.add(N, 3n), limit, MNat.add_le_add_right(Scan.len(s), N, 3n, h), big)

def num.leaf(+cfg: NumScan.Config, +s: List<&2, U32>, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -stack: List<&1, Json.Open>, +d: U32,
  +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +big: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hng: MNat.le(U32.to_nat(n), g),
  +cur: Scan.Cur(List.append(&2, U32, s, X), t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat},
  +valid: Num.valid(s, 0), +octs: Model.octets(s), +end: Num.boundary(s, 0, X)) ->
  {NumScan.R(cfg, 1n+Nat.add(NumScan.steps(s, 0), F), g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Json.Num{Model.pack(s)}, j, stack}, d) : Maybe<&1, Json.Val>}:
  +N = U32.to_nat(n)
  +hs : MNat.le(Scan.len(s), N) = MNat.le_trans(Scan.len(s), Scan.len(List.append(&2, U32, s, X)), N, Seg.grow.pre(s, X), Seg.rem.le(List.append(&2, U32, s, X), t, n, i, cur))
  NumScan.number(cfg, s, X, t, n, g, i, j, F, limit, hu, octs, fit.of(s, N, limit, hs, big), stack, d, cur, ej, valid, end, MNat.le_trans(Scan.len(s), N, g, hs, hng))

def str.leaf(+cfg: NumScan.Config, +s: List<&2, U32>, +X: List<&2, U32>, +F: Nat, +g: Nat, +t: AT.Tree<U32>, +n: U32, +i: U32, +j: U32, -stack: List<&1, Json.Open>, +d: U32,
  +limit: Nat, +hu: MNat.le(limit, Lemmas.pow2(32n)), +big: MNat.lt(Nat.add(U32.to_nat(n), 3n), limit), +hng: MNat.le(U32.to_nat(n), g),
  +cur: Scan.Cur(Text.quoted(s, X), t, n, i), +ej: {Nat.add(Scan.len(X), U32.to_nat(j)) == U32.to_nat(n) : Nat}, pay: Model.Text.valid(s)) ->
  {NumScan.R(cfg, 1n+Nat.add(StrScan.ssteps(s, 0n), F), g, t, n, Json.BValue{i, stack}, d) == NumScan.R(cfg, F, g, t, n, Json.BAfter{Json.Str{Model.pack(s)}, j, stack}, d) : Maybe<&1, Json.Val>}:
  match pay:
    case Tuple{octs, u}:
      +N = U32.to_nat(n)
      +hs : MNat.le(Scan.len(s), N) = MNat.le_trans(Scan.len(s), Scan.len(Text.quoted(s, X)), N, Seg.len.quoted(s, X), Seg.rem.le(Text.quoted(s, X), t, n, i, cur))
      StrScan.string(cfg, s, u, octs, limit, hu, fit.of(s, N, limit, hs, big), X, t, n, g, hng, stack, d, F, i, j, ej, cur)
